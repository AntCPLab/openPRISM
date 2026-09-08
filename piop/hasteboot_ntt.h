#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

#include <NTL/ZZ.h>
#include <NTL/lzz_p.h>
#include <NTL/lzz_pE.h>

// A C++ implementation of the HasteBoots NTT PIOP (Section 3.2 and
// Appendix E of HasteBoots).  The implementation mirrors the Rust code in
// hasteboot-code/piop/src/ntt/{ntt_eval,fourier_eval}.rs:
//
//   1. an outer sumcheck proves
//          a~(u) = sum_x c~(x) F~^R(u, x);
//   2. a sequence of sumchecks delegates the verifier's evaluation of
//          F~^R(u, v)
//      to the prover.
//
// As in the Rust PIOP, verification returns an evaluation query c~(v) that
// must subsequently be discharged by the polynomial commitment scheme.  The
// PCS opening is deliberately not included here, so that this module measures
// the NTT PIOP verifier cost rather than a particular PCS instantiation.

namespace hasteboot_ntt {

using std::size_t;
using std::vector;
using Bp = NTL::zz_p;
using Fp = NTL::zz_pE;

struct Challenges {
    vector<Fp> outer;
    // delegation[i] is used for k = log_n - 1 - i and contains k challenges.
    vector<vector<Fp>> delegation;
};

struct Instance {
    int log_n = 0;
    vector<Fp> coefficients;
    // {1, omega, ..., omega^(2N-1)}, where omega is a primitive 2N-th root.
    vector<Fp> ntt_table;
    vector<Fp> point_u;
    Fp evaluation_at_u;
};

// HasteBoots' Rust sumcheck sends P(0), P(1), ..., P(d) for a degree-d
// round polynomial.  Keep this separate from PRISM's compressed SumcheckProof,
// which omits one evaluation and uses a leading-coefficient representation.
struct HBSumcheckProof {
    vector<vector<Fp>> round_messages;

    long length(int extension_degree) const {
        if (round_messages.empty()) return 0;
        return static_cast<long>(round_messages.size()) *
               static_cast<long>(round_messages[0].size()) *
               extension_degree;
    }
};

struct FourierDelegationProof {
    vector<HBSumcheckProof> sumcheck_proofs;
    // Claimed evaluations of the preceding bookkeeping table in each step.
    vector<Fp> reduced_claims;

    long length(int extension_degree) const {
        long result = static_cast<long>(reduced_claims.size()) * extension_degree;
        for (const auto &proof : sumcheck_proofs) {
            result += proof.length(extension_degree);
        }
        return result;
    }
};

struct Proof {
    HBSumcheckProof outer_sumcheck;
    Fp coefficient_eval_at_v;
    Fp fourier_eval_at_v;
    FourierDelegationProof fourier_proof;

    long length(int extension_degree) const {
        long result = 2L * extension_degree;
        result += outer_sumcheck.length(extension_degree);
        result += fourier_proof.length(extension_degree);
        return result;
    }
};

struct VerificationResult {
    bool accepted = false;
    vector<Fp> coefficient_query_point;
    Fp claimed_coefficient_evaluation;
};

struct FourierIntermediates {
    // f_tables[i] is A_F^R at the end of iteration i and has 2^(i+1) entries.
    vector<vector<Fp>> f_tables;
    // w_tables[i][x] = omega^((2N / 2^(i+1)) * x).
    vector<vector<Fp>> w_tables;
};

inline size_t checked_power_of_two(int log_value) {
    if (log_value < 0 || log_value >= static_cast<int>(8 * sizeof(size_t) - 1)) {
        throw std::invalid_argument("invalid power-of-two exponent");
    }
    return size_t{1} << log_value;
}

inline uint64_t mul_mod_u64(uint64_t a, uint64_t b, uint64_t modulus) {
    return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * b) % modulus);
}

inline uint64_t pow_mod_u64(uint64_t base, uint64_t exponent, uint64_t modulus) {
    uint64_t result = 1;
    while (exponent != 0) {
        if (exponent & 1U) {
            result = mul_mod_u64(result, base, modulus);
        }
        base = mul_mod_u64(base, base, modulus);
        exponent >>= 1U;
    }
    return result;
}

// Finds an element of exact order 2N.  Since 2N is a power of two, checking
// omega^N = -1 is sufficient once omega^(2N) = 1.
inline Bp find_primitive_2n_root(size_t n) {
    if (n == 0 || (n & (n - 1)) != 0) {
        throw std::invalid_argument("N must be a power of two");
    }

    const uint64_t modulus = static_cast<uint64_t>(Bp::modulus());
    const uint64_t order = 2ULL * static_cast<uint64_t>(n);
    if ((modulus - 1) % order != 0) {
        throw std::invalid_argument("2N does not divide the base-field order");
    }

    const uint64_t exponent = (modulus - 1) / order;
    for (uint64_t candidate = 2; candidate < 100000; ++candidate) {
        const uint64_t root = pow_mod_u64(candidate, exponent, modulus);
        if (pow_mod_u64(root, static_cast<uint64_t>(n), modulus) == modulus - 1 &&
            pow_mod_u64(root, order, modulus) == 1) {
            return NTL::conv<Bp>(static_cast<long>(root));
        }
    }
    throw std::runtime_error("failed to find a primitive 2N-th root");
}

inline vector<Fp> make_ntt_table(const Bp &omega, size_t n) {
    vector<Fp> table(2 * n);
    table[0] = Fp(1);
    const Fp omega_ext = NTL::conv<Fp>(omega);
    for (size_t i = 1; i < table.size(); ++i) {
        table[i] = table[i - 1] * omega_ext;
    }
    if (table[n] != -Fp(1) || table.back() * omega_ext != Fp(1)) {
        throw std::invalid_argument("omega is not a primitive 2N-th root");
    }
    return table;
}

inline Challenges sample_challenges(int log_n, long seed) {
    if (log_n < 1) {
        throw std::invalid_argument("log_n must be positive");
    }
    NTL::SetSeed(NTL::to_ZZ(seed));

    Challenges result;
    result.outer.resize(log_n);
    for (Fp &challenge : result.outer) {
        challenge = NTL::random_zz_pE();
    }

    result.delegation.reserve(log_n - 1);
    for (int k = log_n - 1; k >= 1; --k) {
        vector<Fp> round(k);
        for (Fp &challenge : round) {
            challenge = NTL::random_zz_pE();
        }
        result.delegation.push_back(std::move(round));
    }
    return result;
}

inline vector<Fp> reverse_point(const vector<Fp> &point) {
    return vector<Fp>(point.rbegin(), point.rend());
}

inline Fp multilinear_eval_little_endian(const vector<Fp> &evaluations,
                                         const vector<Fp> &point) {
    if (evaluations.size() !=
        checked_power_of_two(static_cast<int>(point.size()))) {
        throw std::invalid_argument("invalid little-endian MLE dimensions");
    }
    vector<Fp> state = evaluations;
    for (const Fp &coordinate : point) {
        const size_t next_size = state.size() / 2;
        for (size_t index = 0; index < next_size; ++index) {
            const Fp &left = state[2 * index];
            const Fp &right = state[2 * index + 1];
            state[index] = left + (right - left) * coordinate;
        }
        state.resize(next_size);
    }
    return state[0];
}

// HasteBoots stores Boolean evaluations in little-endian order: point[i]
// binds bit i of the table index.  PRISM's existing sumcheck folds the upper
// and lower halves and therefore emits its challenges in the reverse order.
inline vector<Fp> compute_eq_table_little_endian(const vector<Fp> &point) {
    const size_t length = checked_power_of_two(static_cast<int>(point.size()));
    vector<Fp> table(length, Fp(0));
    table[0] = Fp(1);

    // Extend the table by one little-endian coordinate at a time.  Each
    // existing entry contributes to the half with the new bit set to zero
    // and to the half with it set to one.  This is O(2^d), rather than
    // recomputing a d-factor product independently for every entry.
    size_t current_size = 1;
    for (const Fp &coordinate : point) {
        const Fp complement = Fp(1) - coordinate;
        for (size_t index = 0; index < current_size; ++index) {
            const Fp previous = table[index];
            table[index] = previous * complement;
            table[index + current_size] = previous * coordinate;
        }
        current_size <<= 1U;
    }
    return table;
}

inline Fp eq_eval_little_endian(const vector<Fp> &left,
                                const vector<Fp> &right) {
    if (left.size() != right.size()) {
        throw std::invalid_argument("equality-polynomial dimensions do not match");
    }
    Fp result(1);
    for (size_t i = 0; i < left.size(); ++i) {
        result *= left[i] * right[i] +
                  (Fp(1) - left[i]) * (Fp(1) - right[i]);
    }
    return result;
}

inline vector<Fp> init_fourier_table(const vector<Fp> &u,
                                     const vector<Fp> &ntt_table) {
    const int log_n = static_cast<int>(u.size());
    const size_t n = checked_power_of_two(log_n);
    if (ntt_table.size() != 2 * n) {
        throw std::invalid_argument("NTT table must contain 2N powers");
    }

    vector<Fp> evaluations(n, Fp(0));
    evaluations[0] = Fp(1);

    for (int i = 0; i < log_n; ++i) {
        const size_t previous_size = size_t{1} << i;
        const size_t current_size = previous_size << 1;
        for (size_t offset = current_size; offset-- > 0;) {
            const size_t root_index = ((size_t{1} << (log_n - i)) * offset) % (2 * n);
            Fp value = evaluations[offset % previous_size] *
                       (Fp(1) - u[i] + u[i] * ntt_table[root_index]);
            if (offset >= previous_size) {
                value *= ntt_table[previous_size];
            }
            evaluations[offset] = value;
        }
    }
    return evaluations;
}

inline Fp naive_fourier_table_entry(const vector<Fp> &u,
                                    const vector<Fp> &ntt_table,
                                    size_t x) {
    const int log_n = static_cast<int>(u.size());
    const size_t n = checked_power_of_two(log_n);
    if (x >= n || ntt_table.size() != 2 * n) {
        throw std::invalid_argument("invalid naive Fourier-table query");
    }

    Fp result(1);
    for (int i = 0; i < log_n; ++i) {
        const size_t root_index =
            ((size_t{1} << (log_n - i)) * x) % (2 * n);
        const size_t x_i = (x >> i) & 1U;
        result *= (Fp(1) - u[i] + u[i] * ntt_table[root_index]) *
                  ntt_table[(size_t{1} << i) * x_i];
    }
    return result;
}

inline FourierIntermediates init_fourier_intermediates(
    const vector<Fp> &u, const vector<Fp> &ntt_table) {
    const int log_n = static_cast<int>(u.size());
    const size_t n = checked_power_of_two(log_n);
    if (ntt_table.size() != 2 * n) {
        throw std::invalid_argument("NTT table must contain 2N powers");
    }

    vector<Fp> evaluations(n, Fp(0));
    evaluations[0] = Fp(1);

    FourierIntermediates result;
    result.f_tables.reserve(log_n);
    result.w_tables.reserve(log_n);

    for (int i = 0; i < log_n; ++i) {
        const size_t previous_size = size_t{1} << i;
        const size_t current_size = previous_size << 1;
        vector<Fp> w_table(current_size, Fp(0));

        for (size_t offset = current_size; offset-- > 0;) {
            const size_t root_index = ((size_t{1} << (log_n - i)) * offset) % (2 * n);
            Fp value = evaluations[offset % previous_size] *
                       (Fp(1) - u[i] + u[i] * ntt_table[root_index]);
            if (offset >= previous_size) {
                value *= ntt_table[previous_size];
            }
            evaluations[offset] = value;
            w_table[offset] = ntt_table[root_index];
        }

        result.f_tables.emplace_back(evaluations.begin(),
                                     evaluations.begin() + current_size);
        result.w_tables.push_back(std::move(w_table));
    }
    return result;
}

inline Fp eval_w_power_times_x(const vector<Fp> &ntt_table,
                               int x_dimension,
                               const vector<Fp> &point) {
    if (x_dimension != static_cast<int>(point.size())) {
        throw std::invalid_argument("incorrect point dimension for omega MLE");
    }
    const size_t table_size = ntt_table.size();
    if (table_size == 0 || (table_size & (table_size - 1)) != 0) {
        throw std::invalid_argument("NTT table size must be a power of two");
    }

    int log_m = 0;
    for (size_t value = table_size; value > 1; value >>= 1) {
        ++log_m;
    }

    Fp result(1);
    for (int i = 0; i < x_dimension; ++i) {
        const int log_exponent = (log_m - x_dimension + i) % log_m;
        result *= Fp(1) - point[i] + point[i] * ntt_table[size_t{1} << log_exponent];
    }
    return result;
}

// Extension-field product sumcheck using the exact message format and
// little-endian folding order of HasteBoots' Rust sumcheck crate.
inline HBSumcheckProof sumcheck_product_ext_prover(
    const vector<vector<Fp>> &polynomial_evaluations,
    const vector<Fp> &challenges) {
    const int degree = static_cast<int>(polynomial_evaluations.size());
    if (degree < 2) {
        throw std::invalid_argument("product sumcheck needs at least two factors");
    }
    const int log_length = static_cast<int>(challenges.size());
    const size_t length = checked_power_of_two(log_length);
    for (const auto &table : polynomial_evaluations) {
        if (table.size() != length) {
            throw std::invalid_argument("sumcheck table has incorrect length");
        }
    }

    vector<vector<Fp>> state = polynomial_evaluations;
    HBSumcheckProof proof;
    proof.round_messages.resize(log_length);

    size_t current_length = length;
    for (int round = 0; round < log_length; ++round) {
        const size_t next_size = current_length / 2;
        vector<Fp> differences(degree);
        proof.round_messages[round].assign(degree + 1, Fp(0));

        for (size_t index = 0; index < next_size; ++index) {
            for (int factor = 0; factor < degree; ++factor) {
                differences[factor] =
                    state[factor][2 * index + 1] - state[factor][2 * index];
            }

            for (int evaluation_point = 0;
                 evaluation_point <= degree; ++evaluation_point) {
                Fp product(1);
                for (int factor = 0; factor < degree; ++factor) {
                    product *= state[factor][2 * index] +
                               differences[factor] * evaluation_point;
                }
                proof.round_messages[round][evaluation_point] += product;
            }
        }

        for (int factor = 0; factor < degree; ++factor) {
            for (size_t index = 0; index < next_size; ++index) {
                const Fp &left = state[factor][2 * index];
                const Fp &right = state[factor][2 * index + 1];
                state[factor][index] =
                    left + (right - left) * challenges[round];
            }
            state[factor].resize(next_size);
        }
        current_length = next_size;
    }
    return proof;
}

// Specialized form of the degree-three SumCheck used in each Fourier
// delegation.  HasteBoots represents the round polynomial as the sum of two
// products (the b=0 and b=1 branches), rather than first factoring out their
// common terms.  Retaining those two branches makes the concrete prover work
// and the proof messages agree with the Rust implementation.
inline HBSumcheckProof sumcheck_fourier_delegation_prover(
    const vector<Fp> &eq_left,
    const vector<Fp> &eq_right,
    const vector<Fp> &f_previous,
    const vector<Fp> &w_left,
    const vector<Fp> &w_right,
    const Fp &u_k,
    const Fp &omega_to_2k,
    const vector<Fp> &challenges) {
    const size_t length = checked_power_of_two(
        static_cast<int>(challenges.size()));
    if (eq_left.size() != length || eq_right.size() != length ||
        f_previous.size() != length || w_left.size() != length ||
        w_right.size() != length) {
        throw std::invalid_argument(
            "Fourier-delegation SumCheck table has incorrect length");
    }

    vector<vector<Fp>> state = {
        eq_left, eq_right, f_previous, w_left, w_right};
    HBSumcheckProof proof;
    proof.round_messages.resize(challenges.size());

    size_t current_length = length;
    for (size_t round = 0; round < challenges.size(); ++round) {
        const size_t next_size = current_length / 2;
        proof.round_messages[round].assign(4, Fp(0));

        for (size_t index = 0; index < next_size; ++index) {
            Fp left_values[5];
            Fp differences[5];
            for (size_t table = 0; table < state.size(); ++table) {
                left_values[table] = state[table][2 * index];
                differences[table] =
                    state[table][2 * index + 1] - left_values[table];
            }

            for (int evaluation_point = 0; evaluation_point <= 3;
                 ++evaluation_point) {
                Fp values[5];
                for (size_t table = 0; table < state.size(); ++table) {
                    values[table] = left_values[table] +
                                    differences[table] * evaluation_point;
                }
                const Fp branch_left =
                    values[0] * values[2] *
                    (Fp(1) - u_k + u_k * values[3]);
                const Fp branch_right =
                    omega_to_2k * values[1] * values[2] *
                    (Fp(1) - u_k + u_k * values[4]);
                proof.round_messages[round][evaluation_point] +=
                    branch_left + branch_right;
            }
        }

        for (vector<Fp> &table : state) {
            for (size_t index = 0; index < next_size; ++index) {
                const Fp &left = table[2 * index];
                const Fp &right = table[2 * index + 1];
                table[index] =
                    left + (right - left) * challenges[round];
            }
            table.resize(next_size);
        }
        current_length = next_size;
    }
    return proof;
}

inline Fp interpolate_consecutive(const vector<Fp> &evaluations,
                                  const Fp &point) {
    Fp result(0);
    for (size_t i = 0; i < evaluations.size(); ++i) {
        Fp basis(1);
        for (size_t j = 0; j < evaluations.size(); ++j) {
            if (i == j) continue;
            basis *= (point - Fp(static_cast<long>(j))) /
                     Fp(static_cast<long>(i) - static_cast<long>(j));
        }
        result += evaluations[i] * basis;
    }
    return result;
}

inline Fp sumcheck_product_ext_verifier(const HBSumcheckProof &proof,
                                        const vector<Fp> &challenges,
                                        const Fp &claimed_sum,
                                        int expected_degree) {
    if (proof.round_messages.size() != challenges.size() ||
        proof.round_messages.empty()) {
        throw std::invalid_argument("invalid extension product-sumcheck proof");
    }
    const int message_size =
        static_cast<int>(proof.round_messages[0].size());
    if (expected_degree < 2 || message_size != expected_degree + 1) {
        throw std::invalid_argument("invalid product-sumcheck degree");
    }

    Fp current_sum = claimed_sum;
    for (size_t round = 0; round < challenges.size(); ++round) {
        const vector<Fp> &message = proof.round_messages[round];
        if (message.size() != static_cast<size_t>(message_size)) {
            throw std::invalid_argument("inconsistent product-sumcheck message");
        }
        if (message[0] + message[1] != current_sum) {
            throw std::invalid_argument("sumcheck round is inconsistent with its claim");
        }
        current_sum = interpolate_consecutive(message, challenges[round]);
    }
    return current_sum;
}

inline Fp dot_product(const vector<Fp> &left, const vector<Fp> &right) {
    if (left.size() != right.size()) {
        throw std::invalid_argument("dot-product dimensions do not match");
    }
    Fp result(0);
    for (size_t i = 0; i < left.size(); ++i) {
        result += left[i] * right[i];
    }
    return result;
}

inline Fp consistent_evaluation_claim(const Instance &instance) {
    return dot_product(instance.coefficients,
                       init_fourier_table(instance.point_u, instance.ntt_table));
}

inline void validate_instance(const Instance &instance,
                              const Challenges &challenges) {
    if (instance.log_n < 1) {
        throw std::invalid_argument("log_n must be positive");
    }
    const size_t n = checked_power_of_two(instance.log_n);
    if (instance.coefficients.size() != n || instance.ntt_table.size() != 2 * n ||
        instance.point_u.size() != static_cast<size_t>(instance.log_n)) {
        throw std::invalid_argument("invalid HasteBoots NTT instance dimensions");
    }
    if (challenges.outer.size() != static_cast<size_t>(instance.log_n) ||
        challenges.delegation.size() != static_cast<size_t>(instance.log_n - 1)) {
        throw std::invalid_argument("invalid HasteBoots challenge dimensions");
    }
    for (int k = instance.log_n - 1, i = 0; k >= 1; --k, ++i) {
        if (challenges.delegation[i].size() != static_cast<size_t>(k)) {
            throw std::invalid_argument("invalid delegation challenge dimension");
        }
    }
}

inline FourierDelegationProof prove_fourier_evaluation(
    const Instance &instance,
    const Challenges &challenges,
    const vector<Fp> &point_v) {
    FourierDelegationProof proof;
    if (instance.log_n == 1) {
        return proof;
    }

    const auto intermediates =
        init_fourier_intermediates(instance.point_u, instance.ntt_table);
    vector<Fp> requested_point = point_v;

    proof.sumcheck_proofs.reserve(instance.log_n - 1);
    proof.reduced_claims.reserve(instance.log_n - 1);

    for (int k = instance.log_n - 1, round_index = 0;
         k >= 1; --k, ++round_index) {
        const vector<Fp> &f_previous = intermediates.f_tables[k - 1];
        const vector<Fp> &w_current = intermediates.w_tables[k];
        const size_t half = size_t{1} << k;
        if (requested_point.size() != static_cast<size_t>(k + 1) ||
            f_previous.size() != half || w_current.size() != 2 * half) {
            throw std::runtime_error("invalid Fourier delegation state");
        }

        const vector<Fp> eq_full =
            compute_eq_table_little_endian(requested_point);
        vector<Fp> eq_left(eq_full.begin(), eq_full.begin() + half);
        vector<Fp> eq_right(eq_full.begin() + half, eq_full.end());
        vector<Fp> w_left(w_current.begin(), w_current.begin() + half);
        vector<Fp> w_right(w_current.begin() + half, w_current.end());
        const Fp u_k = instance.point_u[k];
        const Fp omega_to_2k = instance.ntt_table[size_t{1} << k];
        const vector<Fp> &round_challenges = challenges.delegation[round_index];
        proof.sumcheck_proofs.push_back(
            sumcheck_fourier_delegation_prover(
                eq_left, eq_right, f_previous, w_left, w_right,
                u_k, omega_to_2k, round_challenges));

        const Fp next_claim =
            multilinear_eval_little_endian(f_previous, round_challenges);
        proof.reduced_claims.push_back(next_claim);
        requested_point = round_challenges;
    }
    return proof;
}

inline Proof prove(const Instance &instance, const Challenges &challenges) {
    validate_instance(instance, challenges);

    const vector<Fp> fourier_table =
        init_fourier_table(instance.point_u, instance.ntt_table);
    Proof proof;
    proof.outer_sumcheck = sumcheck_product_ext_prover(
        {instance.coefficients, fourier_table}, challenges.outer);

    proof.coefficient_eval_at_v =
        multilinear_eval_little_endian(instance.coefficients, challenges.outer);
    proof.fourier_eval_at_v =
        multilinear_eval_little_endian(fourier_table, challenges.outer);
    proof.fourier_proof = prove_fourier_evaluation(
        instance, challenges, challenges.outer);
    return proof;
}

inline bool verify_fourier_evaluation(const Instance &instance,
                                      const Challenges &challenges,
                                      const vector<Fp> &initial_point_v,
                                      const Fp &initial_claim,
                                      const FourierDelegationProof &proof) {
    const size_t expected_rounds = static_cast<size_t>(instance.log_n - 1);
    if (proof.sumcheck_proofs.size() != expected_rounds ||
        proof.reduced_claims.size() != expected_rounds) {
        return false;
    }

    vector<Fp> requested_point = initial_point_v;
    Fp reduced_claim = initial_claim;

    for (int k = instance.log_n - 1, round_index = 0;
         k >= 1; --k, ++round_index) {
        if (requested_point.size() != static_cast<size_t>(k + 1)) {
            return false;
        }
        const vector<Fp> &round_challenges = challenges.delegation[round_index];
        const auto &round_proof = proof.sumcheck_proofs[round_index];
        if (round_proof.round_messages.size() != static_cast<size_t>(k)) {
            return false;
        }

        const Fp terminal_claim = sumcheck_product_ext_verifier(
            round_proof, round_challenges, reduced_claim, 3);
        const Fp next_claim = proof.reduced_claims[round_index];
        vector<Fp> r_left = round_challenges;
        vector<Fp> r_right = round_challenges;
        r_left.push_back(Fp(0));
        r_right.push_back(Fp(1));
        const Fp w_left = eval_w_power_times_x(
            instance.ntt_table, k + 1, r_left);
        const Fp w_right = eval_w_power_times_x(
            instance.ntt_table, k + 1, r_right);
        const Fp u_k = instance.point_u[k];
        const Fp expected_terminal =
            eq_eval_little_endian(requested_point, r_left) * next_claim *
                (Fp(1) - u_k + u_k * w_left) +
            eq_eval_little_endian(requested_point, r_right) * next_claim *
                (Fp(1) - u_k + u_k * w_right) *
                instance.ntt_table[size_t{1} << k];
        if (terminal_claim != expected_terminal) {
            return false;
        }

        requested_point = round_challenges;
        reduced_claim = next_claim;
    }

    if (requested_point.size() != 1) {
        return false;
    }
    const Fp r = requested_point[0];
    const size_t n = checked_power_of_two(instance.log_n);
    const Fp base_case =
        (Fp(1) - r) +
        r * (Fp(1) - instance.point_u[0] +
             instance.point_u[0] * instance.ntt_table[n]) *
            instance.ntt_table[1];
    return reduced_claim == base_case;
}

inline VerificationResult verify(const Instance &instance,
                                 const Challenges &challenges,
                                 const Proof &proof) {
    validate_instance(instance, challenges);

    VerificationResult result;
    if (proof.outer_sumcheck.round_messages.size() !=
        static_cast<size_t>(instance.log_n)) {
        return result;
    }

    Fp outer_terminal;
    try {
        outer_terminal = sumcheck_product_ext_verifier(
            proof.outer_sumcheck, challenges.outer, instance.evaluation_at_u, 2);
    } catch (const std::invalid_argument &) {
        return result;
    }
    if (outer_terminal !=
        proof.coefficient_eval_at_v * proof.fourier_eval_at_v) {
        return result;
    }

    try {
        if (!verify_fourier_evaluation(instance, challenges, challenges.outer,
                                       proof.fourier_eval_at_v,
                                       proof.fourier_proof)) {
            return result;
        }
    } catch (const std::invalid_argument &) {
        return result;
    }

    result.accepted = true;
    // Convert the little-endian HasteBoots point to PRISM's external MLE
    // convention before returning the PCS/oracle query.
    result.coefficient_query_point = reverse_point(challenges.outer);
    result.claimed_coefficient_evaluation = proof.coefficient_eval_at_v;
    return result;
}

} // namespace hasteboot_ntt
