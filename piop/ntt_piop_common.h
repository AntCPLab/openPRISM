#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include <NTL/ZZ.h>
#include <NTL/lzz_p.h>
#include <NTL/lzz_pE.h>

#include "sumcheck_for_quadratic_relation.h"

// Common public parameters and test-instance helpers for PRISM's non-ZK NTT
// PIOP. They are kept separate from the protocol implementation so the same
// NTT root, indexing convention, and input can be used in baseline tests.

namespace ntt_piop_common {

using std::size_t;
using std::vector;
using Bp = NTL::zz_p;
using Fp = NTL::zz_pE;

inline size_t checked_power_of_two(int log_value) {
    if (log_value < 0 ||
        log_value >= static_cast<int>(8 * sizeof(size_t) - 1)) {
        throw std::invalid_argument("invalid power-of-two exponent");
    }
    return size_t{1} << log_value;
}

inline size_t bit_reverse(size_t value, int log_n) {
    size_t result = 0;
    for (int i = 0; i < log_n; ++i) {
        result = (result << 1U) | (value & 1U);
        value >>= 1U;
    }
    return result;
}

inline uint64_t mul_mod_u64(uint64_t a, uint64_t b, uint64_t modulus) {
    return static_cast<uint64_t>(
        (static_cast<unsigned __int128>(a) * b) % modulus);
}

inline uint64_t pow_mod_u64(uint64_t base, uint64_t exponent,
                            uint64_t modulus) {
    uint64_t result = 1;
    while (exponent != 0) {
        if ((exponent & 1U) != 0) {
            result = mul_mod_u64(result, base, modulus);
        }
        base = mul_mod_u64(base, base, modulus);
        exponent >>= 1U;
    }
    return result;
}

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
        if (pow_mod_u64(root, static_cast<uint64_t>(n), modulus) ==
                modulus - 1 &&
            pow_mod_u64(root, order, modulus) == 1) {
            return NTL::conv<Bp>(static_cast<long>(root));
        }
    }
    throw std::runtime_error("failed to find a primitive 2N-th root");
}

struct PublicChallenges {
    Fp evaluation_challenge;
    vector<Fp> eq_point;
    vector<Fp> sumcheck_point;
};

struct PublicParameters {
    int log_n = 0;
    size_t n = 0;
    Bp omega;
    vector<Fp> ntt_points;
    vector<Fp> inverse_lagrange_bit_reversed;
    vector<Fp> omega_powers;
    Fp evaluation_challenge;
    vector<Fp> eq_point;
    vector<Fp> sumcheck_point;
    Fp eq_at_sumcheck_point;
    std::shared_ptr<EqPolyPrecomputation> eq_precomputation;
};

struct Instance {
    vector<Fp> coefficients;
    vector<Fp> evaluations_bit_reversed;
};

inline void require_vector_size(const vector<Fp> &values, size_t expected,
                                const char *name) {
    if (values.size() != expected) {
        throw std::invalid_argument(std::string(name) + " has the wrong size");
    }
}

inline PublicChallenges sample_public_challenges(int log_n, size_t n,
                                                 long challenge_seed) {
    if (log_n < 2 || n != checked_power_of_two(log_n)) {
        throw std::invalid_argument("invalid NTT challenge dimensions");
    }
    NTL::SetSeed(NTL::to_ZZ(challenge_seed));
    PublicChallenges result;
    do {
        result.evaluation_challenge = NTL::random_zz_pE();
    } while (result.evaluation_challenge == Fp(0) ||
             NTL::power(result.evaluation_challenge,
                        static_cast<long>(n)) == -Fp(1));
    result.eq_point.resize(log_n);
    result.sumcheck_point.resize(log_n);
    for (Fp &coordinate : result.eq_point) coordinate = NTL::random_zz_pE();
    for (Fp &coordinate : result.sumcheck_point) {
        coordinate = NTL::random_zz_pE();
    }
    return result;
}

inline PublicParameters make_public_parameters(
    int log_n, const Bp &omega, const PublicChallenges &challenges) {
    if (log_n < 2) {
        throw std::invalid_argument("log_n must be at least two");
    }

    PublicParameters result;
    result.log_n = log_n;
    result.n = checked_power_of_two(log_n);
    result.omega = omega;
    if (challenges.eq_point.size() != static_cast<size_t>(log_n) ||
        challenges.sumcheck_point.size() != static_cast<size_t>(log_n) ||
        challenges.evaluation_challenge == Fp(0) ||
        NTL::power(challenges.evaluation_challenge,
                   static_cast<long>(result.n)) == -Fp(1)) {
        throw std::invalid_argument("invalid public challenges");
    }

    const Fp omega_ext = NTL::conv<Fp>(omega);
    if (NTL::power(omega_ext, static_cast<long>(result.n)) != -Fp(1) ||
        NTL::power(omega_ext, static_cast<long>(2 * result.n)) != Fp(1)) {
        throw std::invalid_argument("omega is not a primitive 2N-th root");
    }

    result.ntt_points.resize(result.n);
    result.inverse_lagrange_bit_reversed.resize(result.n);
    const Fp omega_squared = omega_ext * omega_ext;
    Fp point = omega_ext;
    const Fp inverse_n = NTL::inv(NTL::conv<Fp>(static_cast<long>(result.n)));
    for (size_t j = 0; j < result.n; ++j) {
        result.ntt_points[j] = point;
        // For L(X)=X^N+1, 1/L'(x_j)=-x_j/N.
        result.inverse_lagrange_bit_reversed[bit_reverse(j, log_n)] =
            -point * inverse_n;
        point *= omega_squared;
    }

    result.omega_powers.resize(log_n + 1);
    result.omega_powers[0] = omega_ext;
    for (int i = 1; i <= log_n; ++i) {
        result.omega_powers[i] =
            result.omega_powers[i - 1] * result.omega_powers[i - 1];
    }

    result.evaluation_challenge = challenges.evaluation_challenge;
    result.eq_point = challenges.eq_point;
    result.sumcheck_point = challenges.sumcheck_point;
    result.eq_at_sumcheck_point =
        eq_eval_scalar(result.eq_point, result.sumcheck_point);
    result.eq_precomputation =
        std::make_shared<EqPolyPrecomputation>(log_n, result.eq_point);
    return result;
}

inline PublicParameters make_public_parameters(int log_n, const Bp &omega,
                                               long challenge_seed) {
    const size_t n = checked_power_of_two(log_n);
    return make_public_parameters(
        log_n, omega, sample_public_challenges(log_n, n, challenge_seed));
}

inline PublicParameters make_public_parameters(int log_n, long challenge_seed) {
    const size_t n = checked_power_of_two(log_n);
    return make_public_parameters(log_n, find_primitive_2n_root(n),
                                  challenge_seed);
}

// Iterative radix-2 DFT with the positive-exponent convention.
inline vector<Fp> dft(const vector<Fp> &input, const Fp &root) {
    const size_t n = input.size();
    if (n == 0 || (n & (n - 1)) != 0) {
        throw std::invalid_argument("DFT input length must be a power of two");
    }
    int log_n = 0;
    while ((size_t{1} << log_n) < n) ++log_n;
    vector<Fp> output(n);
    for (size_t i = 0; i < n; ++i) {
        output[bit_reverse(i, log_n)] = input[i];
    }
    for (size_t length = 2; length <= n; length <<= 1U) {
        const Fp step = NTL::power(root, static_cast<long>(n / length));
        const size_t half = length / 2;
        for (size_t start = 0; start < n; start += length) {
            Fp twiddle(1);
            for (size_t offset = 0; offset < half; ++offset) {
                const Fp even = output[start + offset];
                const Fp odd = output[start + offset + half] * twiddle;
                output[start + offset] = even + odd;
                output[start + offset + half] = even - odd;
                twiddle *= step;
            }
        }
    }
    return output;
}

inline Instance make_consistent_instance(const vector<Fp> &coefficients,
                                         const PublicParameters &parameters) {
    require_vector_size(coefficients, parameters.n, "coefficient table");
    const Fp omega = NTL::conv<Fp>(parameters.omega);
    vector<Fp> twisted_coefficients(parameters.n);
    Fp twist(1);
    for (size_t i = 0; i < parameters.n; ++i) {
        twisted_coefficients[i] = coefficients[i] * twist;
        twist *= omega;
    }
    const vector<Fp> natural_evaluations =
        dft(twisted_coefficients, omega * omega);

    Instance result;
    result.coefficients = coefficients;
    result.evaluations_bit_reversed.resize(parameters.n);
    for (size_t j = 0; j < parameters.n; ++j) {
        result.evaluations_bit_reversed[bit_reverse(j, parameters.log_n)] =
            natural_evaluations[j];
    }
    return result;
}

} // namespace ntt_piop_common
