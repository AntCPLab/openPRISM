#pragma once

#include <stdexcept>
#include <utility>
#include <vector>

#include "ntt_piop_common.h"

// Standalone non-ZK version of PRISM's SumCheck-based NTT PIOP.  The common
// NTT parameters and instance representation live in ntt_piop_common so that
// PRISM and baseline tests can use the same field and input conventions.

namespace non_zk_ntt {

using std::size_t;
using std::vector;
using Bp = ntt_piop_common::Bp;
using Fp = ntt_piop_common::Fp;
using PublicParameters = ntt_piop_common::PublicParameters;
using Instance = ntt_piop_common::Instance;

struct Proof {
    vector<ProverMsg> auxiliary_zero_check;
    SumcheckProof ntt_relation_sumcheck;

    long extension_field_elements() const {
        long result = 0;
        for (const auto &round : auxiliary_zero_check) {
            result += static_cast<long>(round.evals.size());
        }
        for (const auto &round : ntt_relation_sumcheck.round_messages) {
            result += static_cast<long>(round.size());
        }
        return result;
    }

    long base_field_elements(int extension_degree) const {
        return extension_field_elements() * extension_degree;
    }
};

// c2 is committed through the PCS in the complete protocol. It is retained
// here only to emulate the final opening check outside the verifier timer.
struct ProverOracles {
    vector<Fp> c2;
};

struct ProverOutput {
    Proof proof;
    ProverOracles oracles;
};

struct VerificationResult {
    Fp zero_check_claim;
    Fp relation_claim;
    Fp c1_at_sumcheck_point;
    Fp d_at_sumcheck_point;
    Fp vanishing_polynomial_at_challenge;
    vector<Fp> opening_point;
};

inline void validate_proof_shape(const Proof &proof, int log_n) {
    if (proof.auxiliary_zero_check.size() != static_cast<size_t>(log_n) ||
        proof.ntt_relation_sumcheck.round_messages.size() !=
            static_cast<size_t>(log_n)) {
        throw std::invalid_argument("proof has the wrong number of rounds");
    }
    for (const auto &round : proof.auxiliary_zero_check) {
        if (round.evals.size() != 3) {
            throw std::invalid_argument("malformed zero-check round");
        }
    }
    for (const auto &round : proof.ntt_relation_sumcheck.round_messages) {
        if (round.size() != 2) {
            throw std::invalid_argument("malformed relation-sumcheck round");
        }
    }
}

inline ProverOutput prove(const Instance &instance,
                          const PublicParameters &parameters) {
    ntt_piop_common::require_vector_size(instance.coefficients, parameters.n,
                                         "coefficient table");
    ntt_piop_common::require_vector_size(
        instance.evaluations_bit_reversed, parameters.n, "evaluation table");

    const Fp s = parameters.evaluation_challenge;
    vector<Fp> c1(parameters.n);
    c1[0] = Fp(1);
    for (size_t j = 1; j < parameters.n; ++j) c1[j] = c1[j - 1] * s;

    vector<Fp> d(parameters.n);
    for (size_t j = 0; j < parameters.n; ++j) {
        d[ntt_piop_common::bit_reverse(j, parameters.log_n)] =
            s - parameters.ntt_points[j];
    }

    const Fp vanishing = c1.back() * s + Fp(1);
    vector<Fp> c2(parameters.n);
    for (size_t j = 0; j < parameters.n; ++j) {
        c2[j] = vanishing / d[j] *
                parameters.inverse_lagrange_bit_reversed[j];
    }

    vector<QuadTermExt> auxiliary_products(1);
    auxiliary_products[0].coeff = 1;
    auxiliary_products[0].left_evals = c2;
    auxiliary_products[0].right_evals = d;
    vector<LinTermExtFp> auxiliary_linear_terms(1);
    auxiliary_linear_terms[0].coeff = -vanishing;
    auxiliary_linear_terms[0].evals =
        parameters.inverse_lagrange_bit_reversed;

    SumCheckProductWithEqExtProver zero_check_prover(
        parameters.eq_precomputation);
    ProverOutput result;
    result.proof.auxiliary_zero_check = zero_check_prover.prove(
        auxiliary_products, auxiliary_linear_terms,
        parameters.sumcheck_point, Fp(0));

    vector<vector<Fp>> left_polynomials = {c1, c2};
    vector<vector<Fp>> right_polynomials = {
        instance.coefficients, instance.evaluations_bit_reversed};
    vector<vector<Fp>> linear_polynomials;
    vector<long> product_coefficients = {1, -1};
    vector<long> linear_coefficients;
    result.proof.ntt_relation_sumcheck = sumcheck_quad_prover(
        left_polynomials, right_polynomials, product_coefficients,
        linear_polynomials, linear_coefficients, parameters.sumcheck_point,
        parameters.log_n, static_cast<long>(parameters.n));
    result.oracles.c2 = std::move(c2);
    return result;
}

inline VerificationResult verify(const Proof &proof,
                                 const PublicParameters &parameters) {
    validate_proof_shape(proof, parameters.log_n);

    SumCheckVerifier zero_check_verifier(parameters.log_n, Fp(0));
    for (int round = 0; round < parameters.log_n; ++round) {
        zero_check_verifier.process_round(
            proof.auxiliary_zero_check[round],
            parameters.sumcheck_point[round]);
    }

    VerificationResult result;
    result.zero_check_claim = zero_check_verifier.C;
    result.relation_claim = sumcheck_product_verifier(
        proof.ntt_relation_sumcheck, parameters.sumcheck_point, Fp(0));

    vector<Fp> s_powers(parameters.log_n + 1);
    s_powers[0] = parameters.evaluation_challenge;
    for (int i = 1; i <= parameters.log_n; ++i) {
        s_powers[i] = s_powers[i - 1] * s_powers[i - 1];
    }
    result.vanishing_polynomial_at_challenge =
        s_powers[parameters.log_n] + Fp(1);

    result.c1_at_sumcheck_point = Fp(1);
    for (int i = 0; i < parameters.log_n; ++i) {
        const Fp &coordinate = parameters.sumcheck_point[i];
        result.c1_at_sumcheck_point *=
            (Fp(1) - coordinate) +
            coordinate * s_powers[parameters.log_n - 1 - i];
    }

    Fp x_at_sumcheck_point(1);
    for (int i = 0; i < parameters.log_n; ++i) {
        const Fp &coordinate = parameters.sumcheck_point[i];
        x_at_sumcheck_point *=
            (Fp(1) - coordinate) +
            coordinate * parameters.omega_powers[i + 1];
    }
    x_at_sumcheck_point *= parameters.omega_powers[0];
    result.d_at_sumcheck_point =
        parameters.evaluation_challenge - x_at_sumcheck_point;
    result.opening_point = parameters.sumcheck_point;
    return result;
}

inline bool discharge_opening_obligations(
    const Instance &instance, const ProverOracles &oracles,
    const VerificationResult &verification,
    const PublicParameters &parameters) {
    ntt_piop_common::require_vector_size(instance.coefficients, parameters.n,
                                         "coefficient table");
    ntt_piop_common::require_vector_size(
        instance.evaluations_bit_reversed, parameters.n, "evaluation table");
    ntt_piop_common::require_vector_size(oracles.c2, parameters.n,
                                         "c2 oracle");

    const Fp coefficient_evaluation = multilinear_eval_fp(
        instance.coefficients, verification.opening_point);
    const Fp ntt_evaluation = multilinear_eval_fp(
        instance.evaluations_bit_reversed, verification.opening_point);
    const Fp c2_evaluation =
        multilinear_eval_fp(oracles.c2, verification.opening_point);
    const Fp inverse_lagrange_evaluation = multilinear_eval_fp(
        parameters.inverse_lagrange_bit_reversed,
        verification.opening_point);

    const Fp relation_at_point =
        verification.c1_at_sumcheck_point * coefficient_evaluation -
        c2_evaluation * ntt_evaluation;
    const bool relation_valid = relation_at_point == verification.relation_claim;

    const Fp auxiliary_at_point =
        parameters.eq_at_sumcheck_point *
        (verification.d_at_sumcheck_point * c2_evaluation -
         verification.vanishing_polynomial_at_challenge *
             inverse_lagrange_evaluation);
    const bool auxiliary_valid =
        auxiliary_at_point == verification.zero_check_claim;
    return relation_valid && auxiliary_valid;
}

} // namespace non_zk_ntt
