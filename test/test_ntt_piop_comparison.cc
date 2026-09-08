#include <chrono>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <NTL/lzz_pXFactoring.h>

#include "piop/hasteboot_ntt.h"
#include "piop/non_zk_ntt.h"

using namespace NTL;

namespace {

using Clock = std::chrono::high_resolution_clock;
using Fp = NTL::zz_pE;

struct Options {
    int log_n = 14;
    int repetitions = 5;
    long seed = 20260730;
};

struct Metrics {
    double offline_ms = 0.0;
    double prover_ms = 0.0;
    double verifier_ms = 0.0;
    double proof_kib = 0.0;
    bool accepted = true;
};

Options parse_options(int argc, char **argv) {
    Options options;
    if (argc > 1) options.log_n = std::stoi(argv[1]);
    if (argc > 2) options.repetitions = std::stoi(argv[2]);
    if (argc > 3) options.seed = std::stol(argv[3]);
    if (argc > 4 || options.log_n < 2 || options.log_n > 16 ||
        options.repetitions < 1) {
        throw std::invalid_argument(
            "usage: test_ntt_piop_comparison "
            "[log2(N)=14] [repetitions=5] [seed], with log2(N) <= 16");
    }
    return options;
}

double milliseconds(Clock::duration duration) {
    return std::chrono::duration_cast<std::chrono::duration<double, std::milli>>(
               duration)
        .count();
}

size_t guaranteed_nonzero_basis_index(const std::vector<Fp> &point) {
    size_t index = 0;
    for (const Fp &coordinate : point) {
        index <<= 1U;
        if (coordinate != Fp(0)) index |= 1U;
    }
    return index;
}

void print_row(const std::string &name, const Metrics &metrics) {
    std::cout << std::left << std::setw(24) << name << std::right
              << std::setw(15) << metrics.offline_ms
              << std::setw(15) << metrics.prover_ms
              << std::setw(15) << metrics.verifier_ms
              << std::setw(15) << metrics.proof_kib
              << std::setw(11) << (metrics.accepted ? "yes" : "no") << '\n';
}

} // namespace

int main(int argc, char **argv) {
    try {
        const Options options = parse_options(argc, argv);
        const size_t n = size_t{1} << options.log_n;
        // This 48-bit prime has 2-adicity 17, so primitive 2N-th roots exist
        // for every benchmark dimension up to N=2^16.
        constexpr long modulus = 281474976317441L;
        constexpr int extension_degree = 3;

        zz_p::init(modulus);
        zz_pX irreducible;
        BuildIrred(irreducible, extension_degree);
        zz_pE::init(irreducible);

        // Root discovery and input/challenge sampling are common setup and are
        // excluded from both protocol measurements.
        const auto omega = ntt_piop_common::find_primitive_2n_root(n);
        const auto prism_challenges = ntt_piop_common::sample_public_challenges(
            options.log_n, n, options.seed + 1);

        const auto non_zk_offline_start = Clock::now();
        const auto non_zk_parameters = ntt_piop_common::make_public_parameters(
            options.log_n, omega, prism_challenges);
        const auto non_zk_offline_end = Clock::now();

        SetSeed(to_ZZ(options.seed + 2));
        std::vector<Fp> coefficients(n);
        for (Fp &coefficient : coefficients) coefficient = random_zz_pE();
        const auto prism_instance = ntt_piop_common::make_consistent_instance(
            coefficients, non_zk_parameters);

        // HasteBoots proves one multilinear evaluation of the NTT output. Its
        // point and challenges are sampled before timing, as public coins.
        const auto hasteboot_ntt_table =
            hasteboot_ntt::make_ntt_table(omega, n);
        SetSeed(to_ZZ(options.seed + 3));
        hasteboot_ntt::Instance hasteboot_instance;
        hasteboot_instance.log_n = options.log_n;
        hasteboot_instance.coefficients = coefficients;
        hasteboot_instance.ntt_table = hasteboot_ntt_table;
        hasteboot_instance.point_u.resize(options.log_n);
        for (Fp &coordinate : hasteboot_instance.point_u) {
            coordinate = random_zz_pE();
        }
        hasteboot_instance.evaluation_at_u =
            hasteboot_ntt::multilinear_eval_little_endian(
                prism_instance.evaluations_bit_reversed,
                hasteboot_instance.point_u);
        if (hasteboot_instance.evaluation_at_u !=
            hasteboot_ntt::consistent_evaluation_claim(hasteboot_instance)) {
            throw std::runtime_error(
                "HasteBoots Fourier relation disagrees with the direct NTT output");
        }
        const auto hasteboot_challenges = hasteboot_ntt::sample_challenges(
            options.log_n, options.seed + 4);

        Metrics non_zk;
        non_zk.offline_ms =
            milliseconds(non_zk_offline_end - non_zk_offline_start);
        non_zk_ntt::Proof last_non_zk_proof;
        for (int repetition = 0; repetition < options.repetitions;
             ++repetition) {
            const auto prover_start = Clock::now();
            auto output =
                non_zk_ntt::prove(prism_instance, non_zk_parameters);
            const auto prover_end = Clock::now();
            const auto verifier_start = Clock::now();
            const auto verification =
                non_zk_ntt::verify(output.proof, non_zk_parameters);
            const auto verifier_end = Clock::now();

            non_zk.prover_ms += milliseconds(prover_end - prover_start);
            non_zk.verifier_ms += milliseconds(verifier_end - verifier_start);
            non_zk.accepted &= non_zk_ntt::discharge_opening_obligations(
                prism_instance, output.oracles, verification,
                non_zk_parameters);
            last_non_zk_proof = std::move(output.proof);
        }
        non_zk.prover_ms /= options.repetitions;
        non_zk.verifier_ms /= options.repetitions;
        non_zk.proof_kib =
            last_non_zk_proof.base_field_elements(extension_degree) *
            sizeof(long) / 1024.0;

        Metrics hasteboot;
        hasteboot.offline_ms = 0.0;
        hasteboot_ntt::Proof last_hasteboot_proof;
        for (int repetition = 0; repetition < options.repetitions;
             ++repetition) {
            const auto prover_start = Clock::now();
            auto proof = hasteboot_ntt::prove(
                hasteboot_instance, hasteboot_challenges);
            const auto prover_end = Clock::now();
            const auto verifier_start = Clock::now();
            const auto verification = hasteboot_ntt::verify(
                hasteboot_instance, hasteboot_challenges, proof);
            const auto verifier_end = Clock::now();

            hasteboot.prover_ms += milliseconds(prover_end - prover_start);
            hasteboot.verifier_ms += milliseconds(verifier_end - verifier_start);
            hasteboot.accepted &= verification.accepted;
            if (verification.accepted) {
                const Fp opened_coefficient = multilinear_eval_fp(
                    coefficients, verification.coefficient_query_point);
                hasteboot.accepted &=
                    opened_coefficient ==
                    verification.claimed_coefficient_evaluation;
            }
            last_hasteboot_proof = std::move(proof);
        }
        hasteboot.prover_ms /= options.repetitions;
        hasteboot.verifier_ms /= options.repetitions;
        hasteboot.proof_kib =
            last_hasteboot_proof.length(extension_degree) * sizeof(long) /
            1024.0;

        // Guaranteed negative check for PRISM's committed NTT relation.
        auto invalid_instance = prism_instance;
        invalid_instance.coefficients[guaranteed_nonzero_basis_index(
            non_zk_parameters.sumcheck_point)] += Fp(1);
        auto invalid_non_zk_output =
            non_zk_ntt::prove(invalid_instance, non_zk_parameters);
        const auto invalid_non_zk_verification = non_zk_ntt::verify(
            invalid_non_zk_output.proof, non_zk_parameters);
        const bool non_zk_rejects_invalid =
            !non_zk_ntt::discharge_opening_obligations(
                invalid_instance, invalid_non_zk_output.oracles,
                invalid_non_zk_verification, non_zk_parameters);

        // HasteBoots' verifier directly rejects a changed public evaluation
        // claim, while its returned coefficient opening remains outside timing.
        auto invalid_hasteboot_instance = hasteboot_instance;
        invalid_hasteboot_instance.evaluation_at_u += Fp(1);
        const bool hasteboot_rejects_invalid =
            !hasteboot_ntt::verify(invalid_hasteboot_instance,
                                   hasteboot_challenges,
                                   last_hasteboot_proof)
                 .accepted;

        std::cout << "NTT PIOP comparison\n"
                  << "  modulus: " << modulus << "\n"
                  << "  extension degree: " << extension_degree << "\n"
                  << "  N: " << n << " (log2 N = " << options.log_n << ")\n"
                  << "  repetitions: " << options.repetitions << "\n\n"
                  << std::fixed << std::setprecision(3)
                  << std::left << std::setw(24) << "protocol" << std::right
                  << std::setw(15) << "offline(ms)"
                  << std::setw(15) << "prover(ms)"
                  << std::setw(15) << "verifier(ms)"
                  << std::setw(15) << "proof(KiB)"
                  << std::setw(11) << "accepted" << '\n';
        print_row("PRISM non-ZK", non_zk);
        print_row("HasteBoots non-ZK", hasteboot);

        std::cout << "\nNegative tests:\n"
                  << "  PRISM non-ZK rejects invalid relation: "
                  << (non_zk_rejects_invalid ? "yes" : "no") << "\n"
                  << "  HasteBoots rejects invalid claim: "
                  << (hasteboot_rejects_invalid ? "yes" : "no") << "\n"
                  << "\nTiming note: verifier time is PIOP-only; PCS/oracle "
                     "openings are checked outside the timed interval.\n";

        const bool success = non_zk.accepted && hasteboot.accepted &&
                             non_zk_rejects_invalid &&
                             hasteboot_rejects_invalid;
        return success ? EXIT_SUCCESS : EXIT_FAILURE;
    } catch (const std::exception &error) {
        std::cerr << "test_ntt_piop_comparison: " << error.what() << '\n';
        return EXIT_FAILURE;
    }
}
