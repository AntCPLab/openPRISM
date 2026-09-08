#include <iostream>
#include <vector>
#include <cassert>
#include <stdexcept>
#include <memory>

#include <NTL/vec_vec_lzz_pE.h>
#include <NTL/lzz_pXFactoring.h>
#include <NTL/lzz_pX.h>

using namespace NTL;

/***************************************************************

          	Implementations of Algorithm 5 in [BDDT25]
            (https://eprint.iacr.org/2025/1117)

****************************************************************/

// Type aliases
using Bp = zz_p;   // Base field element
using Fp = zz_pE;  // Extension field element

// ================================================================
// Helper functions
// ================================================================
inline Fp to_fp(long x) { return conv<zz_pE>(x); }
inline Bp to_bp(long x) { return conv<zz_p>(x); }
inline bool is_zero_fp(const Fp& x) { return IsZero(x); }
inline Fp fp_one()  { return to_fp(1); }
inline Fp fp_zero() { return to_fp(0); }
inline Bp bp_one()  { return to_bp(1); }
inline Bp bp_zero() { return to_bp(0); }

// Embed base field element into extension field
inline Fp bp_to_fp(const Bp& x) {
    return conv<zz_pE>(x);
}

// Small-large multiplication: ZZ_p * ZZ_pE -> ZZ_pE
// Uses NTL's mul(ZZ_pE&, const ZZ_pE&, const ZZ_p&), which multiplies
// each coefficient of the polynomial representation by the scalar.
// Cost: O(k) base mults, vs O(k^1.58) for full extension multiplication.
inline Fp sl_mul(const Bp& small_val, const Fp& large_val) {
    Fp result;
    mul(result, large_val, small_val);
    return result;
}

// ================================================================
// eq polynomial: single variable eq(a, b) = a*b + (1-a)*(1-b)
// ================================================================
Fp eq_single(const Fp& a, const Fp& b) {
    return a * b + (fp_one() - a) * (fp_one() - b);
}

// ================================================================
// Procedure 2: compute eq(w, x) for all x in {0,1}^ell
// ================================================================
std::vector<Fp> compute_eq_table(const std::vector<Fp>& w) {
    int ell = (int)w.size();
    if (ell == 0) return {fp_one()};
    int N = 1 << ell;
    std::vector<Fp> v(N, fp_one());
    int s = 1;
    for (int i = 0; i < ell; i++) {
        for (int j = s - 1; j >= 0; j--) {
            v[2 * j + 1] = v[j] * w[i];
            v[2 * j]     = v[j] - v[2 * j + 1];
        }
        s *= 2;
    }
    return v;
}

// ================================================================
// Lagrange interpolation with infinity point (Lemma 2.2)
// evals[0] = s(infty), evals[1+j] = s(j) for j = 0, ..., D-1
// ================================================================
Fp lagrange_eval_Ud(const std::vector<Fp>& evals, const Fp& r) {
    int D = (int)evals.size() - 1;
    assert(D >= 1);

    Fp inf_term = evals[0];
    for (int j = 0; j < D; j++)
        inf_term *= (r - to_fp(j));

    Fp finite_sum = fp_zero();
    for (int j = 0; j < D; j++) {
        Fp lj = fp_one();
        for (int k = 0; k < D; k++) {
            if (k != j)
                lj *= (r - to_fp(k)) / (to_fp(j) - to_fp(k));
        }
        finite_sum += evals[1 + j] * lj;
    }
    return inf_term + finite_sum;
}

// ================================================================
// Evaluate multilinear polynomial at an arbitrary point
// ================================================================
Fp multilinear_eval(const std::vector<Fp>& evals, const std::vector<Fp>& point) {
    int ell = (int)point.size();
    assert((int)evals.size() == (1 << ell));
    std::vector<Fp> buf = evals;
    for (int i = 0; i < ell; i++) {
        int half = (int)buf.size() / 2;
        for (int j = 0; j < half; j++)
            buf[j] = buf[j] + (buf[half + j] - buf[j]) * point[i];
        buf.resize(half);
    }
    return buf[0];
}

// ================================================================
// Compute eq(w, r) as a scalar
// ================================================================
Fp eq_eval_scalar(const std::vector<Fp>& w, const std::vector<Fp>& r) {
    assert(w.size() == r.size());
    Fp result = fp_one();
    for (int i = 0; i < (int)w.size(); i++)
        result *= eq_single(w[i], r[i]);
    return result;
}

// ================================================================
// Compute claimed sum: C_0 = sum_x eq(w, x) * prod_k p_k(x)
// This is a standalone function, independent of the prover.
// ================================================================
Fp compute_claimed_sum(
    int ell, int d,
    const std::vector<Fp>& w,
    const std::vector<std::vector<Bp>>& base_evals)
{
    int N = 1 << ell;
    assert((int)w.size() == ell);
    assert((int)base_evals.size() == d);
    for (int k = 0; k < d; k++)
        assert((int)base_evals[k].size() == N);

    std::vector<Fp> eq_full = compute_eq_table(w);
    Fp C0 = fp_zero();
    for (int x = 0; x < N; x++) {
        Bp prod_base = bp_one();
        for (int k = 0; k < d; k++)
            prod_base *= base_evals[k][x];
        C0 += sl_mul(prod_base, eq_full[x]);
    }
    return C0;
}

// ================================================================
// Prover message
// ================================================================
struct ProverMsg {
    std::vector<Fp> evals; // size d+1: {s(infty), s(0), s(2), s(3), ..., s(d)}
};

// ================================================================
// EqPolyPrecomputation: shared eq-polynomial tables
//
// Depends only on w and ell, not on polynomial evaluations or d.
// Can be shared across multiple prover instances with the same w.
// ================================================================
class EqPolyPrecomputation {
public:
    int ell, half_ell, outer_ell;
    std::vector<Fp> w;

    std::vector<Fp> eq_outer;                // size 2^outer_ell
    std::vector<std::vector<Fp>> eq_inner;   // eq_inner[i]: size 2^(half_ell - i)
    std::vector<Fp> eq_phase2_init;          // size 2^(outer_ell - 1)

    EqPolyPrecomputation(int ell, const std::vector<Fp>& w_vec)
        : ell(ell), half_ell(ell / 2), outer_ell(ell - ell / 2), w(w_vec)
    {
        assert(ell >= 2);
        assert((int)w.size() == ell);
        build();
    }

private:
    void build() {
        // eq_outer: eq(w[half_ell..ell-1], ·), size 2^outer_ell
        std::vector<Fp> w_right(w.begin() + half_ell, w.end());
        eq_outer = compute_eq_table(w_right);

        // eq_inner[i]: eq(w[i..half_ell-1], ·), size 2^(half_ell - i)
        eq_inner.resize(half_ell + 1);
        for (int i = 1; i <= half_ell; i++) {
            std::vector<Fp> w_slice(w.begin() + i, w.begin() + half_ell);
            eq_inner[i] = compute_eq_table(w_slice);
        }

        // eq_phase2_init: eq(w[half_ell+1..ell-1], ·), size 2^(outer_ell - 1)
        if (outer_ell >= 1) {
            std::vector<Fp> w_remaining(w.begin() + half_ell + 1, w.end());
            eq_phase2_init = compute_eq_table(w_remaining);
        }
    }
};

// ================================================================
// SumCheckVerifier
// ================================================================
class SumCheckVerifier {
public:
    int ell, d;
    Fp C;

    SumCheckVerifier(int ell, int d, const Fp& claimed_sum)
        : ell(ell), d(d), C(claimed_sum) {}

    Fp process_round(const ProverMsg& msg, const Fp& r_i) {
        assert((int)msg.evals.size() == d + 1);
        Fp s_at_1 = C - msg.evals[1];

        std::vector<Fp> evals_Ud1(d + 2);
        evals_Ud1[0] = msg.evals[0];
        evals_Ud1[1] = msg.evals[1];
        evals_Ud1[2] = s_at_1;
        for (int j = 2; j <= d; j++)
            evals_Ud1[j + 1] = msg.evals[j];

        C = lagrange_eval_Ud(evals_Ud1, r_i);
        return C;
    }

    bool final_check(const Fp& g_at_r) const {
        return g_at_r == C;
    }
};

// ================================================================
// Algorithm 5: EqPolySC Prover
//
// Constructor takes only the shared precomputation.
// prove() takes d, base_evals, challenges, claimed_sum as inputs.
// final_evals() can be called after prove() to retrieve p_k(r).
//
// The prover is reusable: calling prove() resets internal state.
// ================================================================
class Algorithm5_Prover {
public:
    // --------------------------------------------------------
    // Constructor: only takes shared precomputation
    // --------------------------------------------------------
    Algorithm5_Prover(const std::shared_ptr<EqPolyPrecomputation>& precomp)
        : precomp_(precomp),
          ell_(precomp->ell),
          half_ell_(precomp->half_ell),
          outer_ell_(precomp->outer_ell)
    {}

    // --------------------------------------------------------
    // prove: run the sum-check protocol
    //
    // Inputs:
    //   d            - number of multilinear polynomial factors
    //   base_evals   - evaluations of p_1,...,p_d over {0,1}^ell (base field)
    //   challenges   - verifier challenges r_1,...,r_ell (extension field)
    //   claimed_sum  - the value C_0 claimed to equal sum_x g(x)
    //
    // Returns:
    //   vector of ProverMsg, one per round
    //
    // After prove(), call final_evals() to get p_k(r) values.
    // --------------------------------------------------------
        std::vector<ProverMsg> prove(
        int d,
        const std::vector<std::vector<Bp>>& base_evals,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum)
    {
        assert(d >= 2);
        assert((int)challenges.size() == ell_);
        assert((int)base_evals.size() == d);
        int N = 1 << ell_;
        for (int k = 0; k < d; k++)
            assert((int)base_evals[k].size() == N);

        // Reset internal state for this prove call
        d_ = d;
        cur_round_ = 1;
        eq_prefix_ = fp_one();
        round1_done_ = false;
        P_base_ = base_evals;
        P_ext_.clear();
        eq_table_.clear();

        // Run protocol
        std::vector<ProverMsg> msgs;
        msgs.reserve(ell_);
        Fp C_cur = claimed_sum;

        for (int i = 0; i < ell_; i++) {
            ProverMsg msg = compute_round_msg(C_cur);
            msgs.push_back(msg);

            // Derive next round target (same as verifier)
            C_cur = verifier_derive_next_C(msg, C_cur, challenges[i]);
            bind(challenges[i]);
        }

        return msgs;
    }

    // --------------------------------------------------------
    // final_evals: retrieve p_k(r) after prove() completes
    //
    // This is separated from prove() because it is used by the
    // verifier to check the final claim, not part of the prover's
    // core protocol messages.
    // --------------------------------------------------------
    std::vector<Fp> final_evals() const {
        assert(cur_round_ == ell_ + 1 && "final_evals() called before prove() completed");
        std::vector<Fp> result(d_);
        for (int k = 0; k < d_; k++) {
            assert((int)P_ext_[k].size() == 1);
            result[k] = P_ext_[k][0];
        }
        return result;
    }

    // --------------------------------------------------------
    // Static verification function
    // --------------------------------------------------------
    static bool verify(
        const std::shared_ptr<EqPolyPrecomputation>& precomp,
        int d,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum,
        const std::vector<ProverMsg>& round_msgs,
        const std::vector<Fp>& final_pk,
        const std::vector<std::vector<Bp>>& base_evals)
    {
        int ell = precomp->ell;
        if ((int)challenges.size() != ell) return false;
        if ((int)round_msgs.size() != ell) return false;
        if ((int)final_pk.size() != d) return false;
        if ((int)base_evals.size() != d) return false;

        // Run sum-check verifier rounds
        SumCheckVerifier verifier(ell, d, claimed_sum);
        for (int i = 0; i < ell; i++) {
            if ((int)round_msgs[i].evals.size() != d + 1) return false;
            verifier.process_round(round_msgs[i], challenges[i]);
        }

        // Final check: g(r) = eq(w, r) * prod_k p_k(r)
        Fp eq_at_r = eq_eval_scalar(precomp->w, challenges);
        Fp g_at_r = eq_at_r;
        for (int k = 0; k < d; k++)
            g_at_r *= final_pk[k];

        if (!verifier.final_check(g_at_r)) return false;

        // Independent check: evaluate p_k(r) from original base-field tables
        int N = 1 << ell;
        Fp g_independent = eq_at_r;
        for (int k = 0; k < d; k++) {
            std::vector<Fp> ext_evals(N);
            for (int x = 0; x < N; x++)
                ext_evals[x] = bp_to_fp(base_evals[k][x]);
            g_independent *= multilinear_eval(ext_evals, challenges);
        }

        return g_at_r == g_independent;
    }

private:
    // Shared precomputation (read-only during prove)
    std::shared_ptr<EqPolyPrecomputation> precomp_;

    // Dimensions (from precomputation)
    int ell_, half_ell_, outer_ell_;

    // Per-prove-call mutable state
    int d_;
    int cur_round_;
    Fp eq_prefix_;
    bool round1_done_;

    std::vector<std::vector<Bp>> P_base_;  // base field, used in round 1
    std::vector<std::vector<Fp>> P_ext_;   // extension field, used from round 2
    std::vector<Fp> eq_table_;             // phase 2 eq table

    // --------------------------------------------------------
    // Size helpers
    // --------------------------------------------------------
    int half() const { return 1 << (ell_ - cur_round_); }
    int inner_size() const { return 1 << (half_ell_ - cur_round_); }
    int outer_size() const { return 1 << outer_ell_; }

    // --------------------------------------------------------
    // Compute t_i evaluations on {infty, 0, 2, ..., d-1}
    //
    // Round 1 (small-value optimization):
    //   polynomial products use ss (base * base)
    //   weighting by eq_inner uses sl (base * extension)
    //   weighting by eq_outer uses ll (extension * extension)
    //
    // Rounds 2+:
    //   all multiplications are ll (extension * extension)
    // --------------------------------------------------------
    std::vector<Fp> compute_t_evals() const {
        std::vector<Fp> t_hat(d_, fp_zero());
        int h = half();

        if (cur_round_ <= half_ell_) {
            // ===== Phase 1: nested summation =====
            int in_sz = inner_size();
            int out_sz = outer_size();

            const std::vector<Fp>* eq_in_ptr = nullptr;
            if (cur_round_ < half_ell_)
                eq_in_ptr = &precomp_->eq_inner[cur_round_];

            if (!round1_done_) {
                // ---- Round 1: small-value optimization ----
                for (int xR = 0; xR < out_sz; xR++) {
                    std::vector<Fp> inner(d_, fp_zero());
                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        std::vector<Bp> low(d_), delta(d_);
                        for (int k = 0; k < d_; k++) {
                            low[k]   = P_base_[k][idx];
                            delta[k] = P_base_[k][h + idx] - low[k];
                        }

                        Fp eq_w = (eq_in_ptr != nullptr) ? (*eq_in_ptr)[xL] : fp_one();

                        // u = infty: prod of deltas (ss), then * eq_w (sl)
                        {
                            Bp prod = bp_one();
                            for (int k = 0; k < d_; k++) prod *= delta[k];
                            inner[0] += sl_mul(prod, eq_w);
                        }

                        // u = 0: prod of lows (ss), then * eq_w (sl)
                        {
                            Bp prod = bp_one();
                            for (int k = 0; k < d_; k++) prod *= low[k];
                            inner[1] += sl_mul(prod, eq_w);
                        }

                        // u = 2, ..., d-1: (ss), then * eq_w (sl)
                        for (int u = 2; u < d_; u++) {
                            Bp fu = to_bp(u);
                            Bp prod = bp_one();
                            for (int k = 0; k < d_; k++)
                                prod *= (delta[k] * fu + low[k]);
                            inner[u] += sl_mul(prod, eq_w);
                        }
                    }
                    // Multiply by eq_outer: ll
                    Fp eq_w_out = precomp_->eq_outer[xR];
                    for (int u = 0; u < d_; u++)
                        t_hat[u] += eq_w_out * inner[u];
                }
            } else {
                // ---- Rounds 2..half_ell: extension field ----
                for (int xR = 0; xR < out_sz; xR++) {
                    std::vector<Fp> inner(d_, fp_zero());
                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        std::vector<Fp> low(d_), delta(d_);
                        for (int k = 0; k < d_; k++) {
                            low[k]   = P_ext_[k][idx];
                            delta[k] = P_ext_[k][h + idx] - low[k];
                        }

                        Fp eq_w = (eq_in_ptr != nullptr) ? (*eq_in_ptr)[xL] : fp_one();

                        {
                            Fp prod = fp_one();
                            for (int k = 0; k < d_; k++) prod *= delta[k];
                            inner[0] += eq_w * prod;
                        }

                        {
                            Fp prod = fp_one();
                            for (int k = 0; k < d_; k++) prod *= low[k];
                            inner[1] += eq_w * prod;
                        }

                        for (int u = 2; u < d_; u++) {
                            Fp fu = to_fp(u);
                            Fp prod = fp_one();
                            for (int k = 0; k < d_; k++)
                                prod *= (delta[k] * fu + low[k]);
                            inner[u] += eq_w * prod;
                        }
                    }
                    Fp eq_w_out = precomp_->eq_outer[xR];
                    for (int u = 0; u < d_; u++)
                        t_hat[u] += eq_w_out * inner[u];
                }
            }
        } else {
            // ===== Phase 2: standard with eq_table =====
            int eq_sz = (int)eq_table_.size();
            assert(eq_sz == h);

            for (int x = 0; x < h; x++) {
                std::vector<Fp> low(d_), delta(d_);
                for (int k = 0; k < d_; k++) {
                    low[k]   = P_ext_[k][x];
                    delta[k] = P_ext_[k][h + x] - low[k];
                }
                Fp eq_w = eq_table_[x];

                {
                    Fp prod = fp_one();
                    for (int k = 0; k < d_; k++) prod *= delta[k];
                    t_hat[0] += eq_w * prod;
                }

                {
                    Fp prod = fp_one();
                    for (int k = 0; k < d_; k++) prod *= low[k];
                    t_hat[1] += eq_w * prod;
                }

                for (int u = 2; u < d_; u++) {
                    Fp fu = to_fp(u);
                    Fp prod = fp_one();
                    for (int k = 0; k < d_; k++)
                        prod *= (delta[k] * fu + low[k]);
                    t_hat[u] += eq_w * prod;
                }
            }
        }
        return t_hat;
    }

    // --------------------------------------------------------
    // Procedure 8: recover s_i(X) from t_i evaluations
    // --------------------------------------------------------
    ProverMsg procedure_8(const std::vector<Fp>& t_hat, const Fp& C_prev) const {
        Fp wi = precomp_->w[cur_round_ - 1];
        Fp l0 = eq_prefix_ * (fp_one() - wi);
        Fp l1 = eq_prefix_ * wi;
        Fp l_inf = l1 - l0;

        assert(!is_zero_fp(l1) && "l_i(1) = 0, degenerate case");
        Fp t_at_1 = (C_prev - l0 * t_hat[1]) / l1;

        // t_i on U_d = {infty, 0, 1, 2, ..., d-1}
        std::vector<Fp> t_Ud(d_ + 1);
        t_Ud[0] = t_hat[0];
        t_Ud[1] = t_hat[1];
        t_Ud[2] = t_at_1;
        for (int j = 2; j < d_; j++)
            t_Ud[j + 1] = t_hat[j];

        // s_i on U_hat_{d+1} = {infty, 0, 2, 3, ..., d}
        ProverMsg msg;
        msg.evals.resize(d_ + 1);

        msg.evals[0] = l_inf * t_hat[0];
        msg.evals[1] = l0 * t_hat[1];

        for (int j = 2; j < d_; j++) {
            Fp lj = eq_prefix_ * eq_single(wi, to_fp(j));
            msg.evals[j] = lj * t_hat[j];
        }

        Fp t_at_d = lagrange_eval_Ud(t_Ud, to_fp(d_));
        Fp ld = eq_prefix_ * eq_single(wi, to_fp(d_));
        msg.evals[d_] = ld * t_at_d;

        return msg;
    }

    // --------------------------------------------------------
    // Compute round message
    // --------------------------------------------------------
    ProverMsg compute_round_msg(const Fp& C_prev) {
        std::vector<Fp> t_hat = compute_t_evals();
        return procedure_8(t_hat, C_prev);
    }

    // --------------------------------------------------------
    // Derive next round target (same computation as verifier)
    // --------------------------------------------------------
    static Fp verifier_derive_next_C(const ProverMsg& msg, const Fp& C_cur, const Fp& r) {
        int dp1 = (int)msg.evals.size();
        int d = dp1 - 1;
        std::vector<Fp> evals_Ud1(d + 2);
        evals_Ud1[0] = msg.evals[0];
        evals_Ud1[1] = msg.evals[1];
        evals_Ud1[2] = C_cur - msg.evals[1];
        for (int j = 2; j <= d; j++)
            evals_Ud1[j + 1] = msg.evals[j];
        return lagrange_eval_Ud(evals_Ud1, r);
    }

        // --------------------------------------------------------
    // Bind challenge: update polynomial tables and eq state
    //
    // Round 1: base field -> extension field (sl multiplications)
    // Rounds 2+: extension field (ll multiplications)
    // --------------------------------------------------------
    void bind(const Fp& r) {
        int h = half();
        eq_prefix_ *= eq_single(precomp_->w[cur_round_ - 1], r);

        if (!round1_done_) {
            // Round 1 bind: P_base_ -> P_ext_ (sl multiplications)
            P_ext_.resize(d_);
            for (int k = 0; k < d_; k++) {
                P_ext_[k].resize(h);
                for (int x = 0; x < h; x++) {
                    Bp delta = P_base_[k][h + x] - P_base_[k][x];
                    P_ext_[k][x] = sl_mul(delta, r) + bp_to_fp(P_base_[k][x]);
                }
            }
            // Free base-field storage
            P_base_.clear();
            P_base_.shrink_to_fit();
            round1_done_ = true;

        } else {
            // Rounds 2+ bind: extension field (ll multiplications)
            for (int k = 0; k < d_; k++) {
                for (int x = 0; x < h; x++) {
                    Fp delta = P_ext_[k][h + x] - P_ext_[k][x];
                    P_ext_[k][x] = delta * r + P_ext_[k][x];
                }
                P_ext_[k].resize(h);
            }
        }

        // Phase transition: when leaving phase 1, initialize eq_table_
        // After round half_ell, the next round (half_ell + 1) enters phase 2.
        // eq_table_ = eq(w[half_ell+1..ell-1], ·), size 2^(outer_ell - 1)
        if (cur_round_ == half_ell_ && half_ell_ >= 1) {
            eq_table_ = precomp_->eq_phase2_init;
        }

        // Phase 2 subsequent rounds: fold eq_table_ by removing one dimension.
        // Current eq_table_ represents eq(w[cur_round..ell-1], ·).
        // Next round needs eq(w[cur_round+1..ell-1], ·).
        // By construction of compute_eq_table:
        //   eq_table_[j]        = (1 - w[cur_round]) * eq(w_rest, x')
        //   eq_table_[half + j] =      w[cur_round]  * eq(w_rest, x')
        // So eq(w_rest, x') = eq_table_[j] + eq_table_[half + j].
        if (cur_round_ > half_ell_ && (int)eq_table_.size() > 1) {
            int eq_half = (int)eq_table_.size() / 2;
            for (int j = 0; j < eq_half; j++)
                eq_table_[j] = eq_table_[j] + eq_table_[eq_half + j];
            eq_table_.resize(eq_half);
        }

        cur_round_++;
    }
};

// ================================================================
// Test harness
// ================================================================
void run_test(int ell, int d, long seed) {
    int N = 1 << ell;
    int half_ell = ell / 2;
    int outer_ell = ell - half_ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " Algorithm 5 (EqPolySC) Test" << std::endl;
    std::cout << " ell=" << ell << ", d=" << d
              << ", N=2^" << ell << "=" << N
              << ", seed=" << seed
              << (ell % 2 == 1 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << " half_ell=" << half_ell
              << ", outer_ell=" << outer_ell << std::endl;
    std::cout << " Base prime p = " << zz_p::modulus()
              << ", ext degree k = " << zz_pE::degree() << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    // 1. Random eq challenge w (extension field)
    std::vector<Fp> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

    // 2. Random polynomial evaluations (base field, simulating small values)
    std::vector<std::vector<Bp>> base_evals(d, std::vector<Bp>(N));
    for (int k = 0; k < d; k++)
        for (int x = 0; x < N; x++)
            base_evals[k][x] = to_bp(RandomBnd(100));

    // 3. Build shared precomputation once
    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);

    // 4. Compute claimed sum externally
    Fp C0 = compute_claimed_sum(ell, d, w, base_evals);
    std::cout << "  Claimed sum C_0 = " << C0 << std::endl;

    // 5. Random round challenges (extension field)
    std::vector<Fp> challenges(ell);
    for (int i = 0; i < ell; i++) challenges[i] = random_zz_pE();

    // 6. Prove: returns round messages only
    Algorithm5_Prover prover(precomp);
    std::vector<ProverMsg> round_msgs = prover.prove(d, base_evals, challenges, C0);

    // 7. Get final evaluations separately (for verifier)
    std::vector<Fp> final_pk = prover.final_evals();

    // 8. Verify
    bool pass = Algorithm5_Prover::verify(
        precomp, d, challenges, C0, round_msgs, final_pk, base_evals);

    // 9. Debug: per-round consistency check
    SumCheckVerifier debug_verifier(ell, d, C0);
    for (int i = 0; i < ell; i++) {
        Fp s_at_1 = debug_verifier.C - round_msgs[i].evals[1];
        std::cout << "  Round " << (i + 1)
                  << (i + 1 <= half_ell ? " [phase1]" : " [phase2]")
                  << (i == 0 ? " [small-val]" : "")
                  << ": s(0)+s(1)==C ? "
                  << ((round_msgs[i].evals[1] + s_at_1) == debug_verifier.C
                      ? "YES" : "NO")
                  << std::endl;
        debug_verifier.process_round(round_msgs[i], challenges[i]);
    }

    Fp eq_at_r = eq_eval_scalar(w, challenges);
    Fp g_at_r = eq_at_r;
    for (int k = 0; k < d; k++)
        g_at_r *= final_pk[k];
    std::cout << "  final check = "
              << (debug_verifier.final_check(g_at_r) ? "YES" : "NO") << std::endl;
    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED") << std::endl;
    std::cout << std::endl;
}

// ================================================================
// Test: shared precomputation + prover reuse across multiple inputs
// ================================================================
void run_shared_precomp_test(int ell, int d, int num_instances, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " Shared Precomputation + Prover Reuse Test" << std::endl;
    std::cout << " ell=" << ell << ", d=" << d
              << ", instances=" << num_instances
              << ", seed=" << seed
              << (ell % 2 == 1 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    // Shared eq challenge
    std::vector<Fp> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

    // Build precomputation once, create prover once
    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
    Algorithm5_Prover prover(precomp);

    std::cout << "  Precomputation and prover built once" << std::endl;

    bool all_pass = true;
    for (int inst = 0; inst < num_instances; inst++) {
        // Different polynomial evaluations per instance
        std::vector<std::vector<Bp>> base_evals(d, std::vector<Bp>(N));
        for (int k = 0; k < d; k++)
            for (int x = 0; x < N; x++)
                base_evals[k][x] = to_bp(RandomBnd(100));

        // Compute claimed sum externally
        Fp C0 = compute_claimed_sum(ell, d, w, base_evals);

        // Different round challenges per instance
        std::vector<Fp> challenges(ell);
        for (int i = 0; i < ell; i++) challenges[i] = random_zz_pE();

        // Prove (reusing the same prover object)
        std::vector<ProverMsg> round_msgs =
            prover.prove(d, base_evals, challenges, C0);
        std::vector<Fp> final_pk = prover.final_evals();

        // Verify
        bool pass = Algorithm5_Prover::verify(
            precomp, d, challenges, C0, round_msgs, final_pk, base_evals);

        std::cout << "  Instance " << (inst + 1) << ": "
                  << (pass ? "PASSED" : "FAILED") << std::endl;
        all_pass = all_pass && pass;
    }

    std::cout << "  ==> All instances: "
              << (all_pass ? "PASSED" : "FAILED") << std::endl << std::endl;
}

void test_algorithm5() {
    // Setup base field
    long p = 998244353;
    zz_p::init(p);

    // Setup extension field F_{p^2}
    int ext_degree = 2;
    zz_pX irred;
    BuildIrred(irred, ext_degree);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_degree << "}, "
              << "p = " << zz_p::modulus() << ", "
              << "|F| = p^" << ext_degree << std::endl;
    std::cout << "Irreducible polynomial: " << irred << std::endl;
    std::cout << std::endl;

    // Even ell tests
    run_test(2, 2, 1);
    run_test(2, 3, 77);
    run_test(4, 2, 42);
    run_test(8, 2, 123);
    run_test(4, 3, 42);
    run_test(10, 2, 7);
    run_test(6, 3, 99);

    // Odd ell tests
    run_test(3, 2, 10);
    run_test(5, 2, 20);
    run_test(7, 2, 30);
    run_test(9, 2, 40);
    run_test(3, 3, 50);
    run_test(5, 3, 60);
    run_test(7, 3, 70);

    // Shared precomputation + reuse tests (even and odd ell)
    run_shared_precomp_test(6, 2, 5, 200);
    run_shared_precomp_test(7, 3, 3, 300);
    run_shared_precomp_test(8, 2, 4, 400);
    run_shared_precomp_test(5, 2, 6, 500);

}
