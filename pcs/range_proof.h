#pragma once

#include "emp-tool/emp-tool.h"
#include <chrono>
#include <numeric>
#include <NTL/vec_vec_ZZ_pE.h>
#include <NTL/ZZ_pXFactoring.h>
#include <NTL/ZZ_pEX.h>


using namespace std;
using namespace emp;
using namespace NTL;

// ======================== Batch Inversion (Montgomery trick) ========================
// Given a vector of ZZ_p elements, compute all inverses using only 1 field inversion
// and 3*(n-1) field multiplications.  Much faster than n individual inv() calls.
//
// batch_inv_ZZp: out-of-place version, result written to `out`.
// batch_inv_ZZp_inplace: in-place version, overwrites `vals`.
//
// Precondition: all input elements must be non-zero.

inline void batch_inv_ZZp(const ZZ_p* vals, ZZ_p* out, size_t n) {
    if (n == 0) return;
    if (n == 1) { out[0] = inv(vals[0]); return; }

    // Step 1: compute prefix products
    // prefix[i] = vals[0] * vals[1] * ... * vals[i]
    out[0] = vals[0];
    for (size_t i = 1; i < n; ++i) {
        mul(out[i], out[i - 1], vals[i]);
    }

    // Step 2: invert the total product (single inversion)
    ZZ_p inv_acc = inv(out[n - 1]);

    // Step 3: sweep backwards to recover individual inverses
    for (size_t i = n - 1; i >= 1; --i) {
        // out[i] = inv(vals[i]) = inv_acc * prefix[i-1]
        mul(out[i], inv_acc, out[i - 1]);
        // update inv_acc = inv_acc * vals[i] = inv(vals[0]*...*vals[i-1])
        mul(inv_acc, inv_acc, vals[i]);
    }
    out[0] = inv_acc;
}

inline void batch_inv_ZZp(const std::vector<ZZ_p>& vals, std::vector<ZZ_p>& out) {
    out.resize(vals.size());
    batch_inv_ZZp(vals.data(), out.data(), vals.size());
}

inline void batch_inv_ZZp_inplace(std::vector<ZZ_p>& vals) {
    std::vector<ZZ_p> result;
    batch_inv_ZZp(vals, result);
    vals = std::move(result);
}

// ======================== In-place multilinear eval ========================
// Folds the evaluation table in-place (caller must guarantee buffer is writable
// and will not be needed afterwards).
ZZ_p multilinear_eval_ZZp_inplace(ZZ_p* evals, size_t length,
                                   const std::vector<ZZ_p>& pt) {
    long ell = pt.size();
    assert(length == (1UL << ell));

    for (int i = 0; i < ell; i++) {
        long h = length / 2;
        for (long j = 0; j < h; j++) {
            evals[j] = evals[j] + (evals[h + j] - evals[j]) * pt[i];
        }
        length = h;
    }
    return evals[0];
}

struct VolePoolZZp {
    vector<ZZ_p> U; // prover mask in ZZ_p
    vector<ZZ_p> T; // prover tag
    vector<ZZ_p> K; // verifier key
    ZZ_p Delta;
    size_t ptrP=0, ptrV=0;
};


VolePoolZZp random_vole_ZZp(long length, ZZ_p& Delta_){
    VolePoolZZp res;
    res.Delta = Delta_;
    res.U.resize(length);
    res.T.resize(length);
    res.K.resize(length);

    for(int i = 0; i < length; ++i){
        res.U[i] = random_ZZ_p();
        res.K[i] = random_ZZ_p();
        res.T[i] = res.K[i] - res.Delta * res.U[i];
    }
    return res;
}


// -------------------------- Sumcheck for quadratic relations --------------------------

// Interpolate degree-2 poly t from {t(inf), t(0), t(1)} at u=2:
//   t(2) = 2*t(inf) - t(0) + 2*t(1)
struct TLagrangeCacheZZp {
    ZZ_p c_inf, c_0, c_1; // coefficients for t(inf), t(0), t(1)
    TLagrangeCacheZZp() {
        // L_inf(2) = (2-0)(2-1) = 2
        // L_0(2) = (2-1)/(0-1) = -1
        // L_1(2) = (2-0)/(1-0) = 2
        c_inf = ZZ_p(2);
        c_0   = ZZ_p(-1);
        c_1   = ZZ_p(2);
    }
    ZZ_p eval_at_2(const ZZ_p& t_inf, const ZZ_p& t_0, const ZZ_p& t_1) const {
        return c_inf * t_inf + c_0 * t_0 + c_1 * t_1;
    }
};

// Interpolate degree-3 poly s from {s(inf), s(0), s(1), s(2)} at r:
//   s(r) = s(inf)*r*(r-1)*(r-2)
//        + s(0) * (r-1)*(r-2) * inv_denom[0]
//        + s(1) * r*(r-2)     * inv_denom[1]
//        + s(2) * r*(r-1)     * inv_denom[2]
struct SLagrangeCacheZZp {
    ZZ_p inv_d0, inv_d1, inv_d2;
    SLagrangeCacheZZp() {
        // denom_0 = (0-1)(0-2) = 2   -> inv = 1/2
        // denom_1 = (1-0)(1-2) = -1  -> inv = -1
        // denom_2 = (2-0)(2-1) = 2   -> inv = 1/2
        inv_d0 = ZZ_p(1) / ZZ_p(2);
        inv_d1 = ZZ_p(-1);
        inv_d2 = ZZ_p(1) / ZZ_p(2);
    }
    ZZ_p eval(const ZZ_p& s_inf, const ZZ_p& s0, const ZZ_p& s1, const ZZ_p& s2,
            const ZZ_p& r) const {
        ZZ_p r_1 = r - ZZ_p(1);
        ZZ_p r_2 = r - ZZ_p(2);
        ZZ_p result = s_inf * r * r_1 * r_2;
        result += s0 * (r_1 * r_2 * inv_d0);
        result += s1 * (r * r_2 * inv_d1);
        result += s2 * (r * r_1 * inv_d2);
        return result;
    }
};

inline ZZ_p eq_single(const ZZ_p& a, const ZZ_p& b) {
    ZZ_p ab = a * b;
    return ab + ab - a - b + ZZ_p(1);
}

std::vector<ZZ_p> compute_eq_table_ZZp(const std::vector<ZZ_p>& w) {
    int ell = (int)w.size();
    if (ell == 0) return {ZZ_p(1)};
    int N = 1 << ell;
    std::vector<ZZ_p> v(N, ZZ_p(1));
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

class EqPolyPrecomputationZZp {
public:
    int ell, half_ell, outer_ell;
    std::vector<ZZ_p> w;
    std::vector<ZZ_p> eq_outer;
    std::vector<std::vector<ZZ_p>> eq_inner;
    std::vector<ZZ_p> eq_phase2_init;

    EqPolyPrecomputationZZp(int ell_, const std::vector<ZZ_p>& wv)
        : ell(ell_), half_ell(ell_ / 2), outer_ell(ell_ - ell_ / 2), w(wv)
    {
        assert(ell >= 2 && (int)wv.size() == ell);
        eq_outer = compute_eq_table_ZZp({w.begin() + half_ell, w.end()});
        eq_inner.resize(half_ell + 1);
        for (int i = 1; i <= half_ell; i++)
            eq_inner[i] = compute_eq_table_ZZp({w.begin() + i,
                                            w.begin() + half_ell});
        if (outer_ell >= 1)
            eq_phase2_init = compute_eq_table_ZZp({w.begin() + half_ell + 1,
                                               w.end()});
    }
};

struct ProverMsgZZp {
    std::vector<ZZ_p> evals; // size = INNER_DEG + 1 = 3

    long bytes(){
        long res = 0;
        res += evals.size() * NTL::NumBytes(ZZ_p::modulus());
        return res;
    }
};

struct QuadTermZZp {
    long coeff;
    std::vector<ZZ_p> left_evals;
    std::vector<ZZ_p> right_evals;
};

struct LinTermZZp {
    long coeff;
    std::vector<ZZ_p> evals;
};

class SumCheckProductWithEqZZpProver {
public:
    static constexpr int INNER_DEG = 2;

    SumCheckProductWithEqZZpProver(
        const std::shared_ptr<EqPolyPrecomputationZZp>& precomp)
        : precomp_(precomp),
          ell_(precomp->ell),
          half_ell_(precomp->half_ell),
          outer_ell_(precomp->outer_ell)
    {}

    std::vector<ProverMsgZZp> prove(
        const std::vector<QuadTermZZp>& quad_terms,
        const std::vector<LinTermZZp>& lin_terms,
        const std::vector<ZZ_p>& challenges,
        const ZZ_p& claimed_sum)
    {
        assert((int)challenges.size() == ell_);
        int N = 1 << ell_;

        // Reset state
        n_quad_ = (int)quad_terms.size();
        n_lin_  = (int)lin_terms.size();
        cur_round_ = 1;
        eq_prefix_ = ZZ_p(1);
        round1_done_ = false;
        eq_table_.clear();

        quad_terms_ptr_ = &quad_terms;
        lin_terms_ptr_  = &lin_terms;

        // Precompute field-converted coefficients (tiny cost)
        quad_coeffs_zzp_.resize(n_quad_);
        if_skip_quad.resize(n_quad_);
        for (int j = 0; j < n_quad_; j++) {
            quad_coeffs_zzp_[j] = ZZ_p(quad_terms[j].coeff);
            if(quad_terms[j].coeff == 1) if_skip_quad[j] = true;
        }
        lin_coeffs_zzp_.resize(n_lin_);
        if_skip_lin_and_add.resize(n_lin_);
        if_skip_lin_and_sub.resize(n_lin_);
        for (int j = 0; j < n_lin_; j++) {
            lin_coeffs_zzp_[j] = ZZ_p(lin_terms[j].coeff);
            if(lin_terms[j].coeff == 1) if_skip_lin_and_add[j] = true;
            if(lin_terms[j].coeff == -1) if_skip_lin_and_sub[j] = true;
        }

        // Clear extension arrays
        quad_L_ext_.clear();
        quad_R_ext_.clear();
        lin_ext_.clear();

        // Run protocol
        std::vector<ProverMsgZZp> msgs;
        msgs.reserve(ell_);
        ZZ_p C_cur = claimed_sum;

        for (int i = 0; i < ell_; i++) {
            ProverMsgZZp msg = compute_round_msg(C_cur);
            msgs.push_back(std::move(msg));
            C_cur = derive_next_C(msgs.back(), C_cur, challenges[i]);
            bind(challenges[i]);
        }

        quad_terms_ptr_ = nullptr;
        lin_terms_ptr_  = nullptr;
        return msgs;
    }

private:
    std::shared_ptr<EqPolyPrecomputationZZp> precomp_;
    int ell_, half_ell_, outer_ell_;

    // Per-prove state
    int n_quad_, n_lin_;
    int cur_round_;
    ZZ_p eq_prefix_;
    bool round1_done_;

    // Zero-copy: pointers to external data (round 1 only)
    const std::vector<QuadTermZZp>* quad_terms_ptr_ = nullptr;
    const std::vector<LinTermZZp>*  lin_terms_ptr_  = nullptr;

    // Precomputed coefficients in both field representations
    std::vector<ZZ_p> quad_coeffs_zzp_;
    std::vector<ZZ_p> lin_coeffs_zzp_;
    std::vector<bool> if_skip_quad;
    std::vector<bool> if_skip_lin_and_add;
    std::vector<bool> if_skip_lin_and_sub;

    // Extension-field polynomial tables (round 2+)
    std::vector<std::vector<ZZ_p>> quad_L_ext_, quad_R_ext_;
    std::vector<std::vector<ZZ_p>> lin_ext_;

    // Phase 2 eq table
    std::vector<ZZ_p> eq_table_;

    // Lagrange caches (constructed once, reused every round)
    TLagrangeCacheZZp t_lag_;
    SLagrangeCacheZZp s_lag_;

    // Precomputed constants
    ZZ_p ZZp_one_  = ZZ_p(1);
    ZZ_p ZZp_two_  = ZZ_p(2);
    ZZ_p ZZp_three_ = ZZ_p(3);

    // --------------------------------------------------------
    // Size helpers
    // --------------------------------------------------------
    long half() const { return 1L << (ell_ - cur_round_); }
    long inner_size() const { return 1L << (half_ell_ - cur_round_); }
    long outer_size() const { return 1L << outer_ell_; }

    // --------------------------------------------------------
    // Compute t_i on U_hat_2 = {infty, 0}
    // --------------------------------------------------------
    std::vector<ZZ_p> compute_t_evals() const {
        ZZ_p t_inf, t_0;
        long h = half();
        ZZ_p tmp_fp;

        if (cur_round_ <= half_ell_) {
            long in_sz  = inner_size();
            long out_sz = outer_size();

            const std::vector<ZZ_p>* eq_in_ptr = nullptr;
            if (cur_round_ < half_ell_)
                eq_in_ptr = &precomp_->eq_inner[cur_round_];

            if (!round1_done_) {
                // ---- Round 1: ss + sl (zero-copy from external data) ----
                const auto& qt = *quad_terms_ptr_;
                const auto& lt = *lin_terms_ptr_;

                for (int xR = 0; xR < out_sz; xR++) {
                    ZZ_p inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        ZZ_p eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : ZZp_one_;

                        ZZ_p sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            ZZ_p lowL = qt[j].left_evals[idx];
                            ZZ_p lowR = qt[j].right_evals[idx];
                            ZZ_p dL   = qt[j].left_evals[h + idx] - lowL;
                            ZZ_p dR   = qt[j].right_evals[h + idx] - lowR;
                            //sum_inf += quad_coeffs_bp_[j] * dL * dR;
                            mul(tmp_fp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                            add(sum_inf, sum_inf, tmp_fp);
                            //sum_0   += quad_coeffs_bp_[j] * lowL * lowR;
                            mul(tmp_fp, lowR, lowL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                            add(sum_0, sum_0, tmp_fp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            // sum_0 += lin_coeffs_bp_[j] * lt[j].evals[idx]
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lt[j].evals[idx]);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lt[j].evals[idx]);
                            else sum_0 += lin_coeffs_zzp_[j] * lt[j].evals[idx];
                        }

                        inner_inf += sum_inf * eq_w;
                        inner_0   += sum_0   * eq_w;
                    }

                    const ZZ_p& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }

            } else {
                // ---- Rounds 2..half_ell: extension field (ll) ----
                for (int xR = 0; xR < out_sz; xR++) {
                    ZZ_p inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        ZZ_p eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : ZZp_one_;

                        ZZ_p sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            const ZZ_p& lowL = quad_L_ext_[j][idx];
                            const ZZ_p& lowR = quad_R_ext_[j][idx];
                            ZZ_p dL = quad_L_ext_[j][h + idx] - lowL;
                            ZZ_p dR = quad_R_ext_[j][h + idx] - lowR;
                            //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                            mul(tmp_fp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                            add(sum_inf, sum_inf, tmp_fp);
                            //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                            mul(tmp_fp, lowL, lowR);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                            add(sum_0, sum_0, tmp_fp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][idx]);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][idx]);
                            else sum_0 += lin_coeffs_zzp_[j] * lin_ext_[j][idx];
                        }

                        inner_inf += eq_w * sum_inf;
                        inner_0   += eq_w * sum_0;
                    }

                    const ZZ_p& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }
            }

        } else {
            // ===== Phase 2: standard with eq_table =====
            assert((int)eq_table_.size() == h);

            for (int x = 0; x < h; x++) {
                const ZZ_p& eq_w = eq_table_[x];

                ZZ_p sum_inf, sum_0;

                for (int j = 0; j < n_quad_; j++) {
                    const ZZ_p& lowL = quad_L_ext_[j][x];
                    const ZZ_p& lowR = quad_R_ext_[j][x];
                    ZZ_p dL = quad_L_ext_[j][h + x] - lowL;
                    ZZ_p dR = quad_R_ext_[j][h + x] - lowR;
                    //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                    mul(tmp_fp, dR, dL);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                    add(sum_inf, sum_inf, tmp_fp);
                    //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                    mul(tmp_fp, lowL, lowR);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_zzp_[j]);
                    add(sum_0, sum_0, tmp_fp);
                }

                for (int j = 0; j < n_lin_; j++) {
                    //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
                    if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][x]);
                    else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][x]);
                    else sum_0 += lin_coeffs_zzp_[j] * lin_ext_[j][x];
                }

                t_inf += eq_w * sum_inf;
                t_0   += eq_w * sum_0;
            }
        }

        return {t_inf, t_0};
    }

    // --------------------------------------------------------
    // Procedure 8 (hardcoded for INNER_DEG = 2)
    // --------------------------------------------------------
    ProverMsgZZp procedure_8(const std::vector<ZZ_p>& t_hat,
                          const ZZ_p& C_prev) const {
        const ZZ_p& wi = precomp_->w[cur_round_ - 1];
        ZZ_p l0   = eq_prefix_ * (ZZp_one_ - wi);
        ZZ_p l1   = eq_prefix_ * wi;
        ZZ_p l_inf = l1 - l0;

        assert(!IsZero(l1));

        // t_i(1) from: l0*t(0) + l1*t(1) = C_prev
        ZZ_p t_at_1 = (C_prev - l0 * t_hat[1]) / l1;

        // t_i(2) via cached Lagrange interpolation
        ZZ_p t_at_2 = t_lag_.eval_at_2(t_hat[0], t_hat[1], t_at_1);

        // eq_single(wi, 2) = 2*wi*(2) + (1-wi)*(1-2) ... actually:
        // eq(wi, 2) = wi*2 + (1-wi)*(1-2) = 2*wi + (1-wi)*(-1) = 3*wi - 1
        ZZ_p l2 = eq_prefix_ * (ZZp_three_ * wi - ZZp_one_);

        ProverMsgZZp msg;
        msg.evals.resize(3);
        msg.evals[0] = l_inf * t_hat[0];   // s(infty)
        msg.evals[1] = l0 * t_hat[1];      // s(0)
        msg.evals[2] = l2 * t_at_2;        // s(2)
        return msg;
    }

    // --------------------------------------------------------
    // Compute round message
    // --------------------------------------------------------
    ProverMsgZZp compute_round_msg(const ZZ_p& C_prev) {
        std::vector<ZZ_p> t_hat = compute_t_evals();
        return procedure_8(t_hat, C_prev);
    }

    // --------------------------------------------------------
    // Derive next C (uses cached Lagrange interpolation)
    // --------------------------------------------------------
    ZZ_p derive_next_C(const ProverMsgZZp& msg,
                     const ZZ_p& C_cur, const ZZ_p& r) const {
        ZZ_p s1 = C_cur - msg.evals[1];
        return s_lag_.eval(msg.evals[0], msg.evals[1], s1,
                           msg.evals[2], r);
    }

    // --------------------------------------------------------
    // Bind challenge
    // --------------------------------------------------------
    void bind(const ZZ_p& r) {
        int h = half();
        eq_prefix_ *= eq_single(precomp_->w[cur_round_ - 1], r);

        if (!round1_done_) {
            // Round 1 bind: read external base data, produce ext arrays
            const auto& qt = *quad_terms_ptr_;
            const auto& lt = *lin_terms_ptr_;

            quad_L_ext_.resize(n_quad_);
            quad_R_ext_.resize(n_quad_);
            for (int j = 0; j < n_quad_; j++) {
                quad_L_ext_[j].resize(h);
                quad_R_ext_[j].resize(h);
                for (int x = 0; x < h; x++) {
                    ZZ_p dL = qt[j].left_evals[h + x] - qt[j].left_evals[x];
                    quad_L_ext_[j][x] = dL * r + qt[j].left_evals[x];

                    ZZ_p dR = qt[j].right_evals[h + x] - qt[j].right_evals[x];
                    quad_R_ext_[j][x] = dR * r + qt[j].right_evals[x];
                }
            }

            lin_ext_.resize(n_lin_);
            for (int j = 0; j < n_lin_; j++) {
                lin_ext_[j].resize(h);
                for (int x = 0; x < h; x++) {
                    ZZ_p dO = lt[j].evals[h + x] - lt[j].evals[x];
                    lin_ext_[j][x] = dO * r + lt[j].evals[x];
                }
            }

            quad_terms_ptr_ = nullptr;
            lin_terms_ptr_  = nullptr;
            round1_done_ = true;

            } else {
            // Rounds 2+: in-place update (ll mults)
            for (int j = 0; j < n_quad_; j++) {
                for (int x = 0; x < h; x++) {
                    quad_L_ext_[j][x] +=
                        (quad_L_ext_[j][h + x] - quad_L_ext_[j][x]) * r;
                    quad_R_ext_[j][x] +=
                        (quad_R_ext_[j][h + x] - quad_R_ext_[j][x]) * r;
                }
                quad_L_ext_[j].resize(h);
                quad_R_ext_[j].resize(h);
            }

            for (int j = 0; j < n_lin_; j++) {
                for (int x = 0; x < h; x++) {
                    lin_ext_[j][x] +=
                        (lin_ext_[j][h + x] - lin_ext_[j][x]) * r;
                }
                lin_ext_[j].resize(h);
            }
        }

        // Phase transition
        if (cur_round_ == half_ell_ && half_ell_ >= 1) {
            eq_table_ = precomp_->eq_phase2_init;
        }

        // Phase 2: fold eq_table
        if (cur_round_ > half_ell_ && (int)eq_table_.size() > 1) {
            int eq_h = (int)eq_table_.size() / 2;
            for (int j = 0; j < eq_h; j++)
                eq_table_[j] += eq_table_[eq_h + j];
            eq_table_.resize(eq_h);
        }

        cur_round_++;
    }
};

class SumCheckVerifierZZp {
public:
    static constexpr int INNER_DEG = 2;
    int ell;
    ZZ_p C;

    SumCheckVerifierZZp(int ell_, const ZZ_p& claimed)
        : ell(ell_), C(claimed) {}

    ZZ_p process_round(const ProverMsgZZp& msg, const ZZ_p& r_i) {
        assert((int)msg.evals.size() == INNER_DEG + 1);
        ZZ_p s_at_1 = C - msg.evals[1];
        C = s_lag_.eval(msg.evals[0], msg.evals[1], s_at_1,
                        msg.evals[2], r_i);
        return C;
    }

    bool final_check(const ZZ_p& g_at_r) const {
        return g_at_r == C;
    }

private:
    SLagrangeCacheZZp s_lag_;
};


ZZ_p compute_claimed_sum(
    int ell,
    const std::vector<ZZ_p>& w,
    const std::vector<QuadTermZZp>& qt,
    const std::vector<LinTermZZp>& lt)
{
    int N = 1 << ell;
    assert((int)w.size() == ell);
    std::vector<ZZ_p> eq_full = compute_eq_table_ZZp(w);
    ZZ_p C0 = ZZ_p(0);
    for (int x = 0; x < N; x++) {
        ZZ_p h_val = ZZ_p(0);
        for (int j = 0; j < (int)qt.size(); j++)
            h_val += ZZ_p(qt[j].coeff)
                   * qt[j].left_evals[x] * qt[j].right_evals[x];
        for (int j = 0; j < (int)lt.size(); j++)
            h_val += ZZ_p(lt[j].coeff) * lt[j].evals[x];
        C0 += h_val * eq_full[x];
    }
    return C0;
}

ZZ_p eq_eval_scalar(const std::vector<ZZ_p>& w, const std::vector<ZZ_p>& r) {
    assert(w.size() == r.size());
    ZZ_p result = ZZ_p(1);
    for (int i = 0; i < (int)w.size(); i++)
        result *= eq_single(w[i], r[i]);
    return result;
}

ZZ_p multilinear_eval_ZZp(const std::vector<ZZ_p>& evals,
                        const std::vector<ZZ_p>& pt) {
    long ell = pt.size();
    assert(evals.size() == (1L << ell));
    std::vector<ZZ_p> buf = evals;

    for (int i = 0; i < ell; i++) {
        long h = buf.size() / 2;
        for (int j = 0; j < h; j++) {
            buf[j] = buf[j] + (buf[h + j] - buf[j]) * pt[i];
        }
        buf.resize(h);
    }
    return buf[0];
}

ZZ_p multilinear_eval_ZZp(ZZ_p* evals,
                       const vector<ZZ_p>& pt) {
    long ell = pt.size();
    auto length = 1 << ell;
    
    std::vector<ZZ_p> buf(length);
    for(size_t i = 0; i < length; ++i){
        buf[i] = evals[i];
    }

    for (int i = 0; i < ell; i++) {
        int h = (int)buf.size() / 2;
        for (int j = 0; j < h; j++) {
            buf[j] = buf[j] + (buf[h + j] - buf[j]) * pt[i];
        }
        buf.resize(h);
    }
    return buf[0];
}



void run_test_ZZp(int ell, int n_quad, int n_lin, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", n_quad=" << n_quad << ", n_lin=" << n_lin
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    std::vector<ZZ_p> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_ZZ_p();

    std::vector<QuadTermZZp> qt(n_quad);
    for (int j = 0; j < n_quad; j++) {
        qt[j].coeff = RandomBnd(10) - 5;
        qt[j].left_evals.resize(N);
        qt[j].right_evals.resize(N);
        for (int x = 0; x < N; x++) {
            qt[j].left_evals[x]  = ZZ_p(RandomBnd(100));
            qt[j].right_evals[x] = ZZ_p(RandomBnd(100));
        }
    }

    std::vector<LinTermZZp> lt(n_lin);
    for (int j = 0; j < n_lin; j++) {
        lt[j].coeff = RandomBnd(10) - 5;
        lt[j].evals.resize(N);
        for (int x = 0; x < N; x++)
            lt[j].evals[x] = ZZ_p(RandomBnd(100));
    }

    auto precomp = std::make_shared<EqPolyPrecomputationZZp>(ell, w);
    ZZ_p C0 = compute_claimed_sum(ell, w, qt, lt);
    std::cout << "  C_0 = " << C0 << std::endl;

    std::vector<ZZ_p> challenges(ell);
    for (int i = 0; i < ell; i++) challenges[i] = random_ZZ_p();

    SumCheckProductWithEqZZpProver prover(precomp);
    auto round_msgs = prover.prove(qt, lt, challenges, C0);
    
    // Per-round debug
    SumCheckVerifierZZp dbg(ell, C0);
    for (int i = 0; i < ell; i++) {
        ZZ_p s1 = dbg.C - round_msgs[i].evals[1];
        std::cout << "  Round " << (i + 1)
                  << (i + 1 <= ell / 2 ? " [ph1]" : " [ph2]")
                  << (i == 0 ? " [sv]" : "")
                  << ": s(0)+s(1)==C ? "
                  << ((round_msgs[i].evals[1] + s1) == dbg.C ? "Y" : "N")
                  << std::endl;
        dbg.process_round(round_msgs[i], challenges[i]);
    }

    ZZ_p eq_r = eq_eval_scalar(w, challenges);
    ZZ_p h_r = ZZ_p(0);
    for (int j = 0; j < n_quad; j++){
        h_r += ZZ_p(qt[j].coeff) * multilinear_eval_ZZp(qt[j].left_evals, challenges) * multilinear_eval_ZZp(qt[j].right_evals, challenges);
    }
    for (int j = 0; j < n_lin; j++){
        h_r += ZZ_p(lt[j].coeff) * multilinear_eval_ZZp(lt[j].evals, challenges);
    }
        

    std::cout << "  final = "
              << (dbg.final_check(eq_r * h_r) ? "Y" : "N") << std::endl;
}



void test_mult_ZZp() {
    
    ZZ p = NTL::RandomPrime_ZZ(150);

    ZZ_p::init(p);

    std::cout << "Field: F_p, p = "
              << ZZ_p::modulus() << std::endl;

    // Even ell
    run_test_ZZp(2, 2, 1, 1);
    run_test_ZZp(4, 2, 2, 42);
    run_test_ZZp(6, 3, 2, 99);
    run_test_ZZp(8, 2, 1, 123);
    run_test_ZZp(10, 1, 1, 7);

    // Odd ell
    run_test_ZZp(3, 2, 1, 10);
    run_test_ZZp(5, 2, 2, 20);
    run_test_ZZp(7, 3, 1, 30);
    run_test_ZZp(9, 1, 2, 40);
}

// -------------------------- Sumcheck (without eq) --------------------------

vector<vec_ZZ_p> sumcheck_product_prover(vector<vector<ZZ_p>>& poly_evaluations, ZZ_p H, vector<ZZ_p>& challenge, const long log_length){
	long length = 1L << log_length;

	int d = poly_evaluations.size();
	assert(d == 2);

	// prover's action
	vector<vec_ZZ_p> proofs(log_length);
	vec_ZZ_p right_minus_left;
	right_minus_left.SetLength(d);
	vector<vector<ZZ_p>> last_round = poly_evaluations;
	long half_size = length;
	for(int i = 0; i < log_length; ++i){
		half_size = half_size >> 1;

		auto& proofs_cur = proofs[i];
		proofs_cur.SetLength(d);

		for(long j = 0; j < half_size; ++j){
			long left_val = j;
			long right_val = j + half_size; 

			// eval at 0
			ZZ_p tmp;
			mul(tmp, last_round[0][left_val], last_round[1][left_val]);
			add(proofs_cur[0], proofs_cur[0], tmp);

			// eval at infinity
			for(int k = 0; k < d; ++k){
				sub(right_minus_left[k], last_round[k][right_val], last_round[k][left_val]);
			}
			mul(tmp, right_minus_left[0], right_minus_left[1]);
			add(proofs_cur[1], proofs_cur[1], tmp); // stores at 1
		}

		// update last_round
		for(int k = 0; k < d; ++k){
			ZZ_p tmp;
			for(long j = 0; j < half_size; ++j){
				long left_val = j;
				long right_val = j + half_size; 
				sub(right_minus_left[k], last_round[k][right_val], last_round[k][left_val]);

				mul(tmp, right_minus_left[k], challenge[i]);
				add(last_round[k][j], tmp, last_round[k][left_val]);
			}
		}
	}
	return proofs;
}


ZZ_p sumcheck_product_verifier(vector<vec_ZZ_p>& proofs, ZZ_p H, vector<ZZ_p>& challenge, const long log_length){
	int d = proofs[0].length();
	assert(d == 2);

	ZZ_p eval_at_1, lag_all, tmp, new_sum = H;
	for(int i = 0; i < log_length; ++i){
		sub(eval_at_1, new_sum, proofs[i][0]);
		
        mul(lag_all, challenge[i], challenge[i] - 1);
        mul(new_sum, lag_all, proofs[i][1]); // add eval_at_infinity

        // add eval_at_0
        mul(tmp, 1 - challenge[i], proofs[i][0]);
        add(new_sum, new_sum, tmp);
        // add eval_at_1
        mul(tmp, challenge[i], eval_at_1);
        add(new_sum, new_sum, tmp);
		
	}
	return new_sum;
}


// -------------------------- Rational Sumcheck --------------------------

// proving \sum_x p_eval(x)/q_eval(x) = H
struct RSum_Proof_ZZp{
	vector<ProverMsgZZp> proofs0;
	vector<vec_ZZ_p> proofs1;

	long byte_size(){
		long res = 0;

		for(int i = 0; i < proofs0.size(); ++i){
			res += proofs0[i].bytes();
		}

		for(int i = 0; i < proofs1.size(); ++i){
			res += proofs1[i].length() * NTL::NumBytes(ZZ_p::modulus());
		}
	}
};

RSum_Proof_ZZp rational_sumcheck_prover(vector<ZZ_p>& p_eval, vector<ZZ_p>& q_eval, vector<ZZ_p>& q_inv_eval, vector<ZZ_p>& challenge, SumCheckProductWithEqZZpProver& eq_prover, const ZZ_p H, const int log_length){
	long length = 1L << log_length;
    RSum_Proof_ZZp res;
	// check q_inv_eval is computed correctly
	// by performing \sum_x eq(r', x)*(q_eval(x)*q_inv_eval(x) - 1) = 0
    vector<QuadTermZZp> qt(1);
    qt[0].coeff = 1;
    qt[0].left_evals = q_eval;        // copy, since q_eval may be reused
    qt[0].right_evals = q_inv_eval;   // copy, since q_inv_eval is also used below
    vector<LinTermZZp> lt;
	res.proofs0 = eq_prover.prove(qt, lt, challenge, ZZ_p(1));

	// check \sum_x p_eval(x) * q_inv_eval(x) = H
    vector<vector<ZZ_p>> poly_eq = {p_eval, q_inv_eval};
	res.proofs1 = sumcheck_product_prover(poly_eq, H, challenge, log_length);

	return res;
}

vec_ZZ_p rational_sumcheck_verifier(RSum_Proof_ZZp& proof, const ZZ_p H, vector<ZZ_p>& challenge, const int log_length){
	long length = 1L << log_length;
	vec_ZZ_p res;
	res.SetLength(2);

	SumCheckVerifierZZp verifier(log_length, ZZ_p(1));
    for (int i = 0; i < log_length; i++) {
        verifier.process_round(proof.proofs0[i], challenge[i]);
    }
	res[0] = verifier.C;

	res[1] = sumcheck_product_verifier(proof.proofs1, H, challenge, log_length);
	return res;
}


void run_test_RSUM(int ell, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<ZZ_p> poly0(N), poly1(N), inv_poly1(N);
    ZZ_p claimed_sum(0);

    for (int x = 0; x < N; x++) {
        poly0[x] = random_ZZ_p();
        poly1[x] = random_ZZ_p();
        inv_poly1[x] = inv(poly1[x]);
        claimed_sum += poly0[x]  * inv_poly1[x];
    }

    vector<ZZ_p> challenges(ell), eq_challenge(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_ZZ_p();
        eq_challenge[i] = random_ZZ_p();
    }

    auto precomp = std::make_shared<EqPolyPrecomputationZZp>(ell, eq_challenge);
    SumCheckProductWithEqZZpProver prover(precomp);

    auto proof = rational_sumcheck_prover(poly0, poly1, inv_poly1, challenges, prover, claimed_sum, ell);

    auto vproof = rational_sumcheck_verifier(proof, claimed_sum, challenges, ell);

    ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenges);
    ZZ_p final_evals0 = eq_r * multilinear_eval_ZZp(poly1, challenges) * multilinear_eval_ZZp(inv_poly1, challenges);
    ZZ_p final_evals1 = multilinear_eval_ZZp(poly0, challenges) * multilinear_eval_ZZp(inv_poly1, challenges);

    bool pass = (final_evals0 == vproof[0] and final_evals1 == vproof[1]);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

void test_sumcheck_RSUM_ZZ_p() {
    ZZ p = NTL::RandomPrime_ZZ(150);

    ZZ_p::init(p);

    std::cout << "Field: F_p, p = "
              << ZZ_p::modulus() << std::endl;

    // Even ell
    run_test_RSUM(2, 1);
    run_test_RSUM(4, 42);
    run_test_RSUM(6, 99);
    run_test_RSUM(8, 123);
    run_test_RSUM(10, 7);

    // Odd ell
    run_test_RSUM(3, 10);
    run_test_RSUM(5, 20);
    run_test_RSUM(7, 30);
    run_test_RSUM(9, 40);
}


// -------------------------- ZK Sumcheck for quadratic relations --------------------------
struct ZKSumcheckProofZZp {
    vector<vec_ZZ_p> masked_round_messages;  // round_messages[i][u] = s_i(u)
    ZZ_p tag_of_eval; 

    long bytes(){
        long res = 0;
        res = masked_round_messages.size() * masked_round_messages[0].length() * NTL::NumBytes(ZZ_p::modulus());
        return res;
    }
};

ZKSumcheckProofZZp zksumcheck_product_prover(vector<vector<ZZ_p>>& poly_evaluations, ZZ_p H, ZZ_p tag_H, vector<ZZ_p>& challenge, VolePoolZZp& volepool, const long log_length){
	
    ZKSumcheckProofZZp out;
    out.masked_round_messages.resize(log_length);

    auto round_messages = sumcheck_product_prover(poly_evaluations, H, challenge, log_length);
    vector<vec_ZZ_p> tag_round_messages(log_length);
    assert(volepool.ptrP + 2 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].SetLength(2);
        out.masked_round_messages[i][0] = round_messages[i][0] - volepool.U[volepool.ptrP + 2 * i];
        out.masked_round_messages[i][1] = round_messages[i][1] - volepool.U[volepool.ptrP + 2 * i + 1];
        tag_round_messages[i].SetLength(2);
        tag_round_messages[i][0] = volepool.T[volepool.ptrP + 2 * i];
        tag_round_messages[i][1] = volepool.T[volepool.ptrP + 2 * i + 1];
    }
    volepool.ptrP += 2 * log_length;

     // use sumcheck_verifier to compute the tag_of_eval
    out.tag_of_eval = sumcheck_product_verifier(tag_round_messages, tag_H, challenge, log_length);

    return out;
}

ZZ_p zksumcheck_product_verifier(const ZKSumcheckProofZZp& proof, ZZ_p key_H, vector<ZZ_p>& challenge, VolePoolZZp& volepool){
    int log_length = (int)proof.masked_round_messages.size();

    //update masked_round_messages to obtain the key_round_messages
    ZZ_p tmp;
    vector<vec_ZZ_p> key_round_messages(log_length);
    assert(volepool.ptrV + 2 * log_length <= volepool.K.size());
    for(int i = 0; i < log_length; ++i){
        key_round_messages[i].SetLength(2);
        mul(tmp, proof.masked_round_messages[i][0], volepool.Delta);
        add(key_round_messages[i][0], tmp, volepool.K[volepool.ptrV + 2 * i]);
        
        mul(tmp, proof.masked_round_messages[i][1], volepool.Delta);
        add(key_round_messages[i][1], tmp, volepool.K[volepool.ptrV + 2 * i + 1]);
    }

    volepool.ptrV += 2 * log_length;
    return sumcheck_product_verifier(key_round_messages, key_H, challenge, log_length);
}

ZKSumcheckProofZZp zksumcheck_with_eq_prover(vector<QuadTermZZp>& qt, vector<LinTermZZp>& lt, vector<ZZ_p>& challenge, SumCheckProductWithEqZZpProver& prover,
                                          ZZ_p claimed_sum, ZZ_p tag_claimed_sum, VolePoolZZp& volepool, const long log_length, const long length){

    ZKSumcheckProofZZp out;
    out.masked_round_messages.resize(log_length);
    
    auto round_msgs = prover.prove(qt, lt, challenge, claimed_sum);
    vector<ProverMsgZZp> tag_round_msgs;
    tag_round_msgs.resize(log_length);
    assert(volepool.ptrP + 3 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].SetLength(3);
        tag_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            out.masked_round_messages[i][j] = round_msgs[i].evals[j] - volepool.U[volepool.ptrP + 3 * i + j];
            tag_round_msgs[i].evals[j] = volepool.T[volepool.ptrP + 3 * i + j];
        }
    }
    volepool.ptrP += 3 * log_length;

    // use sumcheck_verifier to compute the tag_of_eval
    SumCheckVerifierZZp updater(log_length, tag_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        updater.process_round(tag_round_msgs[i], challenge[i]);
    }
    out.tag_of_eval = updater.C;

    return out;
}

ZZ_p zksumcheck_with_eq_verifier(const ZKSumcheckProofZZp& proof, ZZ_p key_claimed_sum, VolePoolZZp& volepool, vector<ZZ_p>& challenge){
    int log_length = (int)proof.masked_round_messages.size();

    vector<ProverMsgZZp> key_round_msgs;
    key_round_msgs.resize(log_length);
    assert(volepool.ptrV + 3 * log_length <= volepool.K.size());
    ZZ_p tmp;
    for(int i = 0; i < log_length; ++i){
        key_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            mul(tmp, proof.masked_round_messages[i][j], volepool.Delta);
            add(key_round_msgs[i].evals[j], tmp, volepool.K[volepool.ptrV + 3 * i + j]);
        }
    }
    volepool.ptrV += 3 * log_length;

    SumCheckVerifierZZp verifier(log_length, key_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        verifier.process_round(key_round_msgs[i], challenge[i]);
    }
    return verifier.C;
}

// -------------------------- ZK Rational Sumcheck --------------------------
struct ZKRationalSumcheckProofZZp{
	ZKSumcheckProofZZp proofs0, proofs1;

    long bytes(){
        long res = 0;
        res += proofs0.bytes();
        res += proofs1.bytes();

        return res;
    }
};

ZKRationalSumcheckProofZZp zkrational_sumcheck_prover(vector<ZZ_p>& p_eval, vector<ZZ_p>& q_eval, vector<ZZ_p>& q_inv_eval, vector<ZZ_p>& challenge, 
                                                    SumCheckProductWithEqZZpProver& eq_prover, ZZ_p H, ZZ_p tag_H, VolePoolZZp& volepool,
                                                    const long log_length, const long length){
    ZKRationalSumcheckProofZZp out;
    // check q_inv_eval is computed correctly
	// by performing \sum_x eq(r', x)*(q_eval(x)*q_inv_eval(x) - 1) = 0
    vector<QuadTermZZp> qt(1);
    qt[0].coeff = 1;
    qt[0].left_evals = q_eval;        // copy, since q_eval may be reused
    qt[0].right_evals = q_inv_eval;   // copy, since q_inv_eval is also used below
    vector<LinTermZZp> lt;
	out.proofs0 = zksumcheck_with_eq_prover(qt, lt, challenge, eq_prover, ZZ_p(1), ZZ_p(0), volepool, log_length, length);

    // check \sum_x p_eval(x) * q_inv_eval(x) = H
    vector<vector<ZZ_p>> polys = {p_eval, q_inv_eval};
	out.proofs1 = zksumcheck_product_prover(polys, H, tag_H, challenge, volepool, log_length);
    
    return out;
}

vector<ZZ_p> zkrational_sumcheck_verifier(ZKRationalSumcheckProofZZp& proof, vector<ZZ_p>& challenge, ZZ_p key_H, 
                                        VolePoolZZp& volepool){
    vector<ZZ_p> out(2);

    out[0] = zksumcheck_with_eq_verifier(proof.proofs0, volepool.Delta, volepool, challenge);
    out[1] = zksumcheck_product_verifier(proof.proofs1, key_H, challenge, volepool);

    return out;
}


void run_test_zk_RSUM(int ell, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<ZZ_p> poly0(N), poly1(N), inv_poly1(N);
    ZZ_p C0(0);

    for (int x = 0; x < N; x++) {
        poly0[x] = random_ZZ_p();
        poly1[x] = random_ZZ_p();
        inv_poly1[x] = inv(poly1[x]);
        C0 += poly0[x]  * inv_poly1[x];
    }

    vector<ZZ_p> challenges(ell), eq_challenge(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_ZZ_p();
        eq_challenge[i] = random_ZZ_p();
    }

    auto precomp = std::make_shared<EqPolyPrecomputationZZp>(ell, eq_challenge);
    SumCheckProductWithEqZZpProver prover(precomp);

    ZZ_p Delta = random_ZZ_p();
    VolePoolZZp volepool = random_vole_ZZp(5 * ell, Delta);
    ZZ_p key_C0 = random_ZZ_p();
    ZZ_p tag_C0 = key_C0 - Delta * C0;

    auto proof = zkrational_sumcheck_prover(poly0, poly1, inv_poly1, challenges, prover, C0, tag_C0, volepool, ell, N);

    auto vproof = zkrational_sumcheck_verifier(proof, challenges, key_C0, volepool);

    ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenges);
    ZZ_p final_evals0 = eq_r * multilinear_eval_ZZp(poly1, challenges) * multilinear_eval_ZZp(inv_poly1, challenges);
    ZZ_p final_evals1 = multilinear_eval_ZZp(poly0, challenges) * multilinear_eval_ZZp(inv_poly1, challenges);

    bool pass = ((final_evals0 * Delta + proof.proofs0.tag_of_eval == vproof[0]) and (final_evals1 * Delta + proof.proofs1.tag_of_eval == vproof[1]));

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

void test_sumcheck_zk_RSUM_ZZ_p() {
    ZZ p = NTL::RandomPrime_ZZ(150);

    ZZ_p::init(p);

    std::cout << "Field: F_p, p = "
              << ZZ_p::modulus() << std::endl;

    // Even ell
    run_test_zk_RSUM(2, 1);
    run_test_zk_RSUM(4, 42);
    run_test_zk_RSUM(6, 99);
    run_test_zk_RSUM(8, 123);
    run_test_zk_RSUM(10, 7);

    // Odd ell
    run_test_zk_RSUM(3, 10);
    run_test_zk_RSUM(5, 20);
    run_test_zk_RSUM(7, 30);
    run_test_zk_RSUM(9, 40);
}