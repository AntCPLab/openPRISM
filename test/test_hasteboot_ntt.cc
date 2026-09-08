#include <chrono>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>

#include <NTL/lzz_pXFactoring.h>

#include "piop/hasteboot_ntt.h"

using namespace NTL;
using hasteboot_ntt::Bp;
using hasteboot_ntt::Fp;

namespace {

struct Options {
    int log_n = 14;
    int repetitions = 5;
    long seed = 20260728;
};

Options parse_options(int argc, char **argv) {
    Options options;
    if (argc > 1) options.log_n = std::stoi(argv[1]);
    if (argc > 2) options.repetitions = std::stoi(argv[2]);
    if (argc > 3) options.seed = std::stol(argv[3]);
    // The fixed PRISM test modulus has 2-adicity 15, so a primitive 2N-th
    // root exists for N <= 2^14.
    if (argc > 4 || options.log_n < 2 || options.log_n > 14 ||
        options.repetitions < 1) {
        throw std::invalid_argument(
            "usage: test_hasteboot_ntt [log2(N)=14] [repetitions=5] [seed]");
    }
    return options;
}

double milliseconds(std::chrono::high_resolution_clock::duration duration) {
    return std::chrono::duration_cast<std::chrono::duration<double, std::milli>>(
               duration)
        .count();
}

size_t reverse_bits(size_t value, int log_n) {
    size_t result = 0;
    for (int bit = 0; bit < log_n; ++bit) {
        result = (result << 1U) | (value & 1U);
        value >>= 1U;
    }
    return result;
}

// Independently compute c(omega^(2Y+1)) with a radix-2 DFT and then arrange
// the evaluations in HasteBoots' bit-reversed output order.  This deliberately
// does not use init_fourier_table or its closed-form Fourier expression.
std::vector<Fp> direct_ntt_bit_reversed(
    const std::vector<Fp> &coefficients,
    const std::vector<Fp> &ntt_table,
    int log_n) {
    const size_t n = size_t{1} << log_n;
    if (coefficients.size() != n || ntt_table.size() != 2 * n) {
        throw std::invalid_argument("invalid direct NTT dimensions");
    }

    std::vector<Fp> natural_order(n);
    for (size_t index = 0; index < n; ++index) {
        natural_order[reverse_bits(index, log_n)] =
            coefficients[index] * ntt_table[index];
    }

    const Fp root = ntt_table[2];
    for (size_t length = 2; length <= n; length <<= 1U) {
        const size_t half = length / 2;
        const Fp step = power(root, static_cast<long>(n / length));
        for (size_t start = 0; start < n; start += length) {
            Fp twiddle(1);
            for (size_t offset = 0; offset < half; ++offset) {
                const Fp even = natural_order[start + offset];
                const Fp odd =
                    natural_order[start + offset + half] * twiddle;
                natural_order[start + offset] = even + odd;
                natural_order[start + offset + half] = even - odd;
                twiddle *= step;
            }
        }
    }

    std::vector<Fp> bit_reversed(n);
    for (size_t index = 0; index < n; ++index) {
        bit_reversed[reverse_bits(index, log_n)] = natural_order[index];
    }
    return bit_reversed;
}

} // namespace

int main(int argc, char **argv) {
    try {
        const Options options = parse_options(argc, argv);
        const size_t n = size_t{1} << options.log_n;
        constexpr long modulus = 281474976546817L;
        constexpr int extension_degree = 3;

        zz_p::init(modulus);
        zz_pX irreducible;
        BuildIrred(irreducible, extension_degree);
        zz_pE::init(irreducible);

        const Bp omega = hasteboot_ntt::find_primitive_2n_root(n);
        const auto ntt_table = hasteboot_ntt::make_ntt_table(omega, n);

        SetSeed(to_ZZ(options.seed + 1));
        std::vector<Fp> coefficients(n);
        std::vector<Fp> point_u(options.log_n);
        for (Fp &coefficient : coefficients) coefficient = random_zz_pE();
        for (Fp &coordinate : point_u) coordinate = random_zz_pE();

        hasteboot_ntt::Instance instance;
        instance.log_n = options.log_n;
        instance.coefficients = std::move(coefficients);
        instance.ntt_table = ntt_table;
        instance.point_u = std::move(point_u);

        const auto direct_ntt = direct_ntt_bit_reversed(
            instance.coefficients, instance.ntt_table, instance.log_n);
        instance.evaluation_at_u =
            hasteboot_ntt::multilinear_eval_little_endian(
                direct_ntt, instance.point_u);
        const bool direct_ntt_relation_valid =
            instance.evaluation_at_u ==
            hasteboot_ntt::consistent_evaluation_claim(instance);

        const auto dynamic_fourier_table = hasteboot_ntt::init_fourier_table(
            instance.point_u, instance.ntt_table);
        bool fourier_table_valid = true;
        for (size_t x = 0; x < n; ++x) {
            fourier_table_valid &=
                dynamic_fourier_table[x] ==
                hasteboot_ntt::naive_fourier_table_entry(
                    instance.point_u, instance.ntt_table, x);
        }

        const auto eq_table =
            hasteboot_ntt::compute_eq_table_little_endian(instance.point_u);
        bool eq_table_valid = true;
        for (size_t index = 0; index < n; ++index) {
            Fp expected(1);
            for (int bit = 0; bit < options.log_n; ++bit) {
                expected *= ((index >> bit) & 1U)
                                ? instance.point_u[bit]
                                : Fp(1) - instance.point_u[bit];
            }
            eq_table_valid &= eq_table[index] == expected;
        }

        const auto challenges =
            hasteboot_ntt::sample_challenges(options.log_n, options.seed + 2);

        double total_prover_ms = 0.0;
        double total_verifier_ms = 0.0;
        bool all_accepted = true;
        bool all_oracle_queries_valid = true;
        hasteboot_ntt::Proof last_proof;

        for (int repetition = 0; repetition < options.repetitions; ++repetition) {
            const auto prover_start = std::chrono::high_resolution_clock::now();
            auto proof = hasteboot_ntt::prove(instance, challenges);
            const auto prover_end = std::chrono::high_resolution_clock::now();

            const auto verifier_start = std::chrono::high_resolution_clock::now();
            const auto verification =
                hasteboot_ntt::verify(instance, challenges, proof);
            const auto verifier_end = std::chrono::high_resolution_clock::now();

            total_prover_ms += milliseconds(prover_end - prover_start);
            total_verifier_ms += milliseconds(verifier_end - verifier_start);
            all_accepted &= verification.accepted;

            // This check represents the oracle/PCS obligation returned by the PIOP.
            // It is deliberately outside the timed HasteBoots verifier interval.
            if (verification.accepted) {
                const Fp actual_coefficient_evaluation =
                    hasteboot_ntt::multilinear_eval_little_endian(
                        instance.coefficients,
                        hasteboot_ntt::reverse_point(
                            verification.coefficient_query_point));
                all_oracle_queries_valid &=
                    actual_coefficient_evaluation ==
                    verification.claimed_coefficient_evaluation;
            } else {
                all_oracle_queries_valid = false;
            }
            last_proof = std::move(proof);
        }

        auto invalid_instance = instance;
        invalid_instance.evaluation_at_u += Fp(1);
        const bool rejects_invalid_claim =
            !hasteboot_ntt::verify(invalid_instance, challenges, last_proof).accepted;

        auto tampered_outer_proof = last_proof;
        tampered_outer_proof.outer_sumcheck.round_messages[0][0] += Fp(1);
        const bool rejects_tampered_outer_message =
            !hasteboot_ntt::verify(instance, challenges, tampered_outer_proof)
                 .accepted;

        auto tampered_fourier_proof = last_proof;
        tampered_fourier_proof.fourier_proof
            .sumcheck_proofs[0].round_messages[0][0] += Fp(1);
        const bool rejects_tampered_fourier_message =
            !hasteboot_ntt::verify(instance, challenges, tampered_fourier_proof)
                 .accepted;

        auto tampered_reduced_claim = last_proof;
        tampered_reduced_claim.fourier_proof.reduced_claims.back() += Fp(1);
        const bool rejects_tampered_reduced_claim =
            !hasteboot_ntt::verify(instance, challenges, tampered_reduced_claim)
                 .accepted;

        const double proof_size_kib =
            last_proof.length(extension_degree) * sizeof(long) / 1024.0;

        std::cout << "HasteBoots NTT PIOP baseline\n"
                  << "  modulus: " << modulus << "\n"
                  << "  extension degree: " << extension_degree << "\n"
                  << "  N: " << n << " (log2 N = " << options.log_n << ")\n"
                  << "  repetitions: " << options.repetitions << "\n"
                  << std::fixed << std::setprecision(3)
                  << "  prover time: "
                  << total_prover_ms / options.repetitions << " ms\n"
                  << "  verifier time (PIOP only): "
                  << total_verifier_ms / options.repetitions << " ms\n"
                  << "  PIOP proof size: " << proof_size_kib << " KiB\n"
                  << "  direct NTT relation valid: "
                  << (direct_ntt_relation_valid ? "yes" : "no") << "\n"
                  << "  Fourier bookkeeping table valid: "
                  << (fourier_table_valid ? "yes" : "no") << "\n"
                  << "  linear EQ table valid: "
                  << (eq_table_valid ? "yes" : "no") << "\n"
                  << "  honest proof accepted: "
                  << (all_accepted ? "yes" : "no") << "\n"
                  << "  coefficient oracle query valid: "
                  << (all_oracle_queries_valid ? "yes" : "no") << "\n"
                  << "  invalid claim rejected: "
                  << (rejects_invalid_claim ? "yes" : "no") << "\n"
                  << "  tampered outer message rejected: "
                  << (rejects_tampered_outer_message ? "yes" : "no") << "\n"
                  << "  tampered Fourier message rejected: "
                  << (rejects_tampered_fourier_message ? "yes" : "no") << "\n"
                  << "  tampered reduced claim rejected: "
                  << (rejects_tampered_reduced_claim ? "yes" : "no") << "\n";

        return direct_ntt_relation_valid && fourier_table_valid &&
                       eq_table_valid && all_accepted &&
                       all_oracle_queries_valid && rejects_invalid_claim &&
                       rejects_tampered_outer_message &&
                       rejects_tampered_fourier_message &&
                       rejects_tampered_reduced_claim
                   ? EXIT_SUCCESS
                   : EXIT_FAILURE;
    } catch (const std::exception &error) {
        std::cerr << "test_hasteboot_ntt: " << error.what() << '\n';
        return EXIT_FAILURE;
    }
}
