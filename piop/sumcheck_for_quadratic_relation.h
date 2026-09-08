#include "basic_sumcheck.h"

// ================================================================
// Helpers
// ================================================================
inline Fp to_fp(long x) { return conv<zz_pE>(x); }
inline Bp to_bp(long x) { return conv<zz_p>(x); }
inline Fp bp_to_fp(const Bp& x) { return conv<zz_pE>(x); }

inline Fp sl_mul(const Bp& s, const Fp& l) {
    Fp r;
    mul(r, l, s);
    return r;
}

// eq(a,b) = 2ab - a - b + 1 (saves 2 multiplications vs naive)
inline Fp eq_single(const Fp& a, const Fp& b) {
    Fp ab = a * b;
    return ab + ab - a - b + to_fp(1);
}

// ================================================================
// compute_eq_table: eq(w, x) for all x in {0,1}^ell
// ================================================================
std::vector<Fp> compute_eq_table(const std::vector<Fp>& w) {
    int ell = (int)w.size();
    if (ell == 0) return {to_fp(1)};
    int N = 1 << ell;
    std::vector<Fp> v(N, to_fp(1));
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

Fp eq_eval_scalar(const std::vector<Fp>& w, const std::vector<Fp>& r) {
    assert(w.size() == r.size());
    Fp result = to_fp(1);
    for (int i = 0; i < (int)w.size(); i++)
        result *= eq_single(w[i], r[i]);
    return result;
}

// ================================================================
// MLE evaluation from base-field table
// ================================================================
Fp multilinear_eval_bp(const std::vector<Bp>& evals,
                       const std::vector<Fp>& pt) {
    int ell = (int)pt.size();
    assert((int)evals.size() == (1 << ell));
    std::vector<Fp> buf(evals.size());
    for (int i = 0; i < (int)evals.size(); i++)
        buf[i] = bp_to_fp(evals[i]);
    for (int i = 0; i < ell; i++) {
        int h = (int)buf.size() / 2;
        for (int j = 0; j < h; j++)
            buf[j] += (buf[h + j] - buf[j]) * pt[i];
        buf.resize(h);
    }
    return buf[0];
}

// ================================================================
// Data structures
// ================================================================
struct ProverMsg {
    std::vector<Fp> evals; // size = INNER_DEG + 1 = 3

    long length(int deg){
        long res = 0;
        res += evals.size() * deg;
        return res;
    }
};

struct QuadTerm {
    long coeff;
    std::vector<Bp> left_evals;
    std::vector<Bp> right_evals;
};

struct LinTerm {
    long coeff;
    std::vector<Bp> evals;
};

struct FinalEvals {
    std::vector<std::pair<Fp, Fp>> quad_evals;
    std::vector<Fp> lin_evals;
};

// ================================================================
// EqPolyPrecomputation
// ================================================================
class EqPolyPrecomputation {
public:
    int ell, half_ell, outer_ell;
    std::vector<Fp> w;
    std::vector<Fp> eq_outer;
    std::vector<std::vector<Fp>> eq_inner;
    std::vector<Fp> eq_phase2_init;

    EqPolyPrecomputation(int ell_, const std::vector<Fp>& wv)
        : ell(ell_), half_ell(ell_ / 2), outer_ell(ell_ - ell_ / 2), w(wv)
    {
        assert(ell >= 2 && (int)wv.size() == ell);
        eq_outer = compute_eq_table({w.begin() + half_ell, w.end()});
        eq_inner.resize(half_ell + 1);
        for (int i = 1; i <= half_ell; i++)
            eq_inner[i] = compute_eq_table({w.begin() + i,
                                            w.begin() + half_ell});
        if (outer_ell >= 1)
            eq_phase2_init = compute_eq_table({w.begin() + half_ell + 1,
                                               w.end()});
    }
};

// ================================================================
// Lagrange caches for INNER_DEG = 2 (all precomputed constants)
//
// t_i has degree 2, evaluated on U_2 = {infty, 0, 1} (3 points).
// s_i has degree 3, evaluated on U_3 = {infty, 0, 1, 2} (4 points).
// ================================================================

// Interpolate degree-2 poly t from {t(inf), t(0), t(1)} at u=2:
//   t(2) = 2*t(inf) - t(0) + 2*t(1)
struct TLagrangeCache {
    Fp c_inf, c_0, c_1; // coefficients for t(inf), t(0), t(1)
    TLagrangeCache() {
        // L_inf(2) = (2-0)(2-1) = 2
        // L_0(2) = (2-1)/(0-1) = -1
        // L_1(2) = (2-0)/(1-0) = 2
        c_inf = to_fp(2);
        c_0   = to_fp(-1);
        c_1   = to_fp(2);
    }
    Fp eval_at_2(const Fp& t_inf, const Fp& t_0, const Fp& t_1) const {
        return c_inf * t_inf + c_0 * t_0 + c_1 * t_1;
    }
};

// Interpolate degree-3 poly s from {s(inf), s(0), s(1), s(2)} at r:
//   s(r) = s(inf)*r*(r-1)*(r-2)
//        + s(0) * (r-1)*(r-2) * inv_denom[0]
//        + s(1) * r*(r-2)     * inv_denom[1]
//        + s(2) * r*(r-1)     * inv_denom[2]
struct SLagrangeCache {
    Fp inv_d0, inv_d1, inv_d2;
    SLagrangeCache() {
        // denom_0 = (0-1)(0-2) = 2   -> inv = 1/2
        // denom_1 = (1-0)(1-2) = -1  -> inv = -1
        // denom_2 = (2-0)(2-1) = 2   -> inv = 1/2
        inv_d0 = to_fp(1) / to_fp(2);
        inv_d1 = to_fp(-1);
        inv_d2 = to_fp(1) / to_fp(2);
    }
    Fp eval(const Fp& s_inf, const Fp& s0, const Fp& s1, const Fp& s2,
            const Fp& r) const {
        Fp r_1 = r - to_fp(1);
        Fp r_2 = r - to_fp(2);
        Fp result = s_inf * r * r_1 * r_2;
        result += s0 * (r_1 * r_2 * inv_d0);
        result += s1 * (r * r_2 * inv_d1);
        result += s2 * (r * r_1 * inv_d2);
        return result;
    }
};

// ================================================================
// SumCheckVerifier
// ================================================================
class SumCheckVerifier {
public:
    static constexpr int INNER_DEG = 2;
    int ell;
    Fp C;

    SumCheckVerifier(int ell_, const Fp& claimed)
        : ell(ell_), C(claimed) {}

    Fp process_round(const ProverMsg& msg, const Fp& r_i) {
        assert((int)msg.evals.size() == INNER_DEG + 1);
        Fp s_at_1 = C - msg.evals[1];
        C = s_lag_.eval(msg.evals[0], msg.evals[1], s_at_1,
                        msg.evals[2], r_i);
        return C;
    }

    bool final_check(const Fp& g_at_r) const {
        return g_at_r == C;
    }

private:
    SLagrangeCache s_lag_;
};

// ================================================================
// Compute claimed sum externally
// ================================================================
Fp compute_claimed_sum(
    int ell,
    const std::vector<Fp>& w,
    const std::vector<QuadTerm>& qt,
    const std::vector<LinTerm>& lt)
{
    int N = 1 << ell;
    assert((int)w.size() == ell);
    std::vector<Fp> eq_full = compute_eq_table(w);
    Fp C0 = to_fp(0);
    for (int x = 0; x < N; x++) {
        Bp h_val = to_bp(0);
        for (int j = 0; j < (int)qt.size(); j++)
            h_val += to_bp(qt[j].coeff)
                   * qt[j].left_evals[x] * qt[j].right_evals[x];
        for (int j = 0; j < (int)lt.size(); j++)
            h_val += to_bp(lt[j].coeff) * lt[j].evals[x];
        C0 += sl_mul(h_val, eq_full[x]);
    }
    return C0;
}

// ================================================================
// SumCheckProductWithEqProver
// ================================================================
class SumCheckProductWithEqProver {
public:
    static constexpr int INNER_DEG = 2;

    SumCheckProductWithEqProver(
        const std::shared_ptr<EqPolyPrecomputation>& precomp)
        : precomp_(precomp),
          ell_(precomp->ell),
          half_ell_(precomp->half_ell),
          outer_ell_(precomp->outer_ell)
    {}

    // --------------------------------------------------------
    // prove: zero-copy for base-field arrays in round 1
    // --------------------------------------------------------
    std::vector<ProverMsg> prove(
        const std::vector<QuadTerm>& quad_terms,
        const std::vector<LinTerm>& lin_terms,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum)
    {
        assert((int)challenges.size() == ell_);
        int N = 1 << ell_;

        // Reset state
        n_quad_ = (int)quad_terms.size();
        n_lin_  = (int)lin_terms.size();
        cur_round_ = 1;
        eq_prefix_ = to_fp(1);
        round1_done_ = false;
        eq_table_.clear();

        // Zero-copy: store pointers to external base-field data
        quad_terms_ptr_ = &quad_terms;
        lin_terms_ptr_  = &lin_terms;

        // Precompute field-converted coefficients (tiny cost)
        quad_coeffs_bp_.resize(n_quad_);
        quad_coeffs_fp_.resize(n_quad_);
        if_skip_quad.resize(n_quad_);
        for (int j = 0; j < n_quad_; j++) {
            quad_coeffs_bp_[j] = to_bp(quad_terms[j].coeff);
            quad_coeffs_fp_[j] = to_fp(quad_terms[j].coeff);
            if(quad_terms[j].coeff == 1) if_skip_quad[j] = true;
        }
        lin_coeffs_bp_.resize(n_lin_);
        lin_coeffs_fp_.resize(n_lin_);
        if_skip_lin_and_add.resize(n_lin_);
        if_skip_lin_and_sub.resize(n_lin_);
        for (int j = 0; j < n_lin_; j++) {
            lin_coeffs_bp_[j] = to_bp(lin_terms[j].coeff);
            lin_coeffs_fp_[j] = to_fp(lin_terms[j].coeff);
            if(lin_terms[j].coeff == 1) if_skip_lin_and_add[j] = true;
            if(lin_terms[j].coeff == -1) if_skip_lin_and_sub[j] = true;
        }

        // Clear extension arrays
        quad_L_ext_.clear();
        quad_R_ext_.clear();
        lin_ext_.clear();

        // Run protocol
        std::vector<ProverMsg> msgs;
        msgs.reserve(ell_);
        Fp C_cur = claimed_sum;

        for (int i = 0; i < ell_; i++) {
            ProverMsg msg = compute_round_msg(C_cur);
            msgs.push_back(std::move(msg));
            C_cur = derive_next_C(msgs.back(), C_cur, challenges[i]);
            bind(challenges[i]);
        }

        quad_terms_ptr_ = nullptr;
        lin_terms_ptr_  = nullptr;
        return msgs;
    }

    // --------------------------------------------------------
    // final_evals
    // --------------------------------------------------------
    FinalEvals final_evals() const {
        assert(cur_round_ == ell_ + 1);
        FinalEvals result;
        result.quad_evals.resize(n_quad_);
        for (int j = 0; j < n_quad_; j++) {
            assert((int)quad_L_ext_[j].size() == 1);
            result.quad_evals[j] = {quad_L_ext_[j][0], quad_R_ext_[j][0]};
        }
        result.lin_evals.resize(n_lin_);
        for (int j = 0; j < n_lin_; j++) {
            assert((int)lin_ext_[j].size() == 1);
            result.lin_evals[j] = lin_ext_[j][0];
        }
        return result;
    }

    // --------------------------------------------------------
    // Static verification
    // --------------------------------------------------------
        static bool verify(
        const std::shared_ptr<EqPolyPrecomputation>& precomp,
        const std::vector<QuadTerm>& qt,
        const std::vector<LinTerm>& lt,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum,
        const std::vector<ProverMsg>& round_msgs,
        const FinalEvals& fpk)
    {
        int ell = precomp->ell;
        int nq = (int)qt.size(), nl = (int)lt.size();

        if ((int)challenges.size() != ell) return false;
        if ((int)round_msgs.size() != ell) return false;
        if ((int)fpk.quad_evals.size() != nq) return false;
        if ((int)fpk.lin_evals.size() != nl) return false;

        SumCheckVerifier verifier(ell, claimed_sum);
        for (int i = 0; i < ell; i++) {
            if ((int)round_msgs[i].evals.size() != INNER_DEG + 1)
                return false;
            verifier.process_round(round_msgs[i], challenges[i]);
        }

        Fp eq_at_r = eq_eval_scalar(precomp->w, challenges);
        Fp h_at_r = to_fp(0);
        for (int j = 0; j < nq; j++)
            h_at_r += to_fp(qt[j].coeff)
                    * fpk.quad_evals[j].first
                    * fpk.quad_evals[j].second;
        for (int j = 0; j < nl; j++)
            h_at_r += to_fp(lt[j].coeff) * fpk.lin_evals[j];
        Fp g_at_r = eq_at_r * h_at_r;

        if (!verifier.final_check(g_at_r)) return false;

        // Independent check
        Fp h_ind = to_fp(0);
        for (int j = 0; j < nq; j++) {
            Fp lj = multilinear_eval_bp(qt[j].left_evals, challenges);
            Fp rj = multilinear_eval_bp(qt[j].right_evals, challenges);
            h_ind += to_fp(qt[j].coeff) * lj * rj;
        }
        for (int j = 0; j < nl; j++) {
            Fp oj = multilinear_eval_bp(lt[j].evals, challenges);
            h_ind += to_fp(lt[j].coeff) * oj;
        }
        return g_at_r == eq_at_r * h_ind;
    }

private:
    std::shared_ptr<EqPolyPrecomputation> precomp_;
    int ell_, half_ell_, outer_ell_;

    // Per-prove state
    int n_quad_, n_lin_;
    int cur_round_;
    Fp eq_prefix_;
    bool round1_done_;

    // Zero-copy: pointers to external base-field data (round 1 only)
    const std::vector<QuadTerm>* quad_terms_ptr_ = nullptr;
    const std::vector<LinTerm>*  lin_terms_ptr_  = nullptr;

    // Precomputed coefficients in both field representations
    std::vector<Bp> quad_coeffs_bp_;
    std::vector<Fp> quad_coeffs_fp_;
    std::vector<Bp> lin_coeffs_bp_;
    std::vector<Fp> lin_coeffs_fp_;
    std::vector<bool> if_skip_quad;
    std::vector<bool> if_skip_lin_and_add;
    std::vector<bool> if_skip_lin_and_sub;

    // Extension-field polynomial tables (round 2+)
    std::vector<std::vector<Fp>> quad_L_ext_, quad_R_ext_;
    std::vector<std::vector<Fp>> lin_ext_;

    // Phase 2 eq table
    std::vector<Fp> eq_table_;

    // Lagrange caches (constructed once, reused every round)
    TLagrangeCache t_lag_;
    SLagrangeCache s_lag_;

    // Precomputed constants
    Fp fp_one_  = to_fp(1);
    Fp fp_two_  = to_fp(2);
    Fp fp_three_ = to_fp(3);

    // --------------------------------------------------------
    // Size helpers
    // --------------------------------------------------------
    long half() const { return 1L << (ell_ - cur_round_); }
    long inner_size() const { return 1L << (half_ell_ - cur_round_); }
    long outer_size() const { return 1L << outer_ell_; }

    // --------------------------------------------------------
    // Compute t_i on U_hat_2 = {infty, 0}
    // --------------------------------------------------------
    std::vector<Fp> compute_t_evals() const {
        Fp t_inf, t_0;
        long h = half();
        Bp tmp_bp;
        Fp tmp_fp;

        if (cur_round_ <= half_ell_) {
            long in_sz  = inner_size();
            long out_sz = outer_size();

            const std::vector<Fp>* eq_in_ptr = nullptr;
            if (cur_round_ < half_ell_)
                eq_in_ptr = &precomp_->eq_inner[cur_round_];

            if (!round1_done_) {
                // ---- Round 1: ss + sl (zero-copy from external data) ----
                const auto& qt = *quad_terms_ptr_;
                const auto& lt = *lin_terms_ptr_;

                for (int xR = 0; xR < out_sz; xR++) {
                    Fp inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        Fp eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : fp_one_;

                        Bp sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            Bp lowL = qt[j].left_evals[idx];
                            Bp lowR = qt[j].right_evals[idx];
                            Bp dL   = qt[j].left_evals[h + idx] - lowL;
                            Bp dR   = qt[j].right_evals[h + idx] - lowR;
                            //sum_inf += quad_coeffs_bp_[j] * dL * dR;
                            mul(tmp_bp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_bp, tmp_bp, quad_coeffs_bp_[j]);
                            add(sum_inf, sum_inf, tmp_bp);
                            //sum_0   += quad_coeffs_bp_[j] * lowL * lowR;
                            mul(tmp_bp, lowR, lowL);
                            if(!if_skip_quad[j]) mul(tmp_bp, tmp_bp, quad_coeffs_bp_[j]);
                            add(sum_0, sum_0, tmp_bp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            // sum_0 += lin_coeffs_bp_[j] * lt[j].evals[idx]
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lt[j].evals[idx]);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lt[j].evals[idx]);
                            else sum_0 += lin_coeffs_bp_[j] * lt[j].evals[idx];
                        }

                        inner_inf += sl_mul(sum_inf, eq_w);
                        inner_0   += sl_mul(sum_0,   eq_w);
                    }

                    const Fp& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }

            } else {
                // ---- Rounds 2..half_ell: extension field (ll) ----
                for (int xR = 0; xR < out_sz; xR++) {
                    Fp inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        Fp eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : fp_one_;

                        Fp sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            const Fp& lowL = quad_L_ext_[j][idx];
                            const Fp& lowR = quad_R_ext_[j][idx];
                            Fp dL = quad_L_ext_[j][h + idx] - lowL;
                            Fp dR = quad_R_ext_[j][h + idx] - lowR;
                            //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                            mul(tmp_fp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_inf, sum_inf, tmp_fp);
                            //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                            mul(tmp_fp, lowL, lowR);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_0, sum_0, tmp_fp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][idx]);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][idx]);
                            else sum_0 += lin_coeffs_bp_[j] * lin_ext_[j][idx];
                        }

                        inner_inf += eq_w * sum_inf;
                        inner_0   += eq_w * sum_0;
                    }

                    const Fp& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }
            }

        } else {
            // ===== Phase 2: standard with eq_table =====
            assert((int)eq_table_.size() == h);

            for (int x = 0; x < h; x++) {
                const Fp& eq_w = eq_table_[x];

                Fp sum_inf, sum_0;

                for (int j = 0; j < n_quad_; j++) {
                    const Fp& lowL = quad_L_ext_[j][x];
                    const Fp& lowR = quad_R_ext_[j][x];
                    Fp dL = quad_L_ext_[j][h + x] - lowL;
                    Fp dR = quad_R_ext_[j][h + x] - lowR;
                    //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                    mul(tmp_fp, dR, dL);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                    add(sum_inf, sum_inf, tmp_fp);
                    //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                    mul(tmp_fp, lowL, lowR);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                    add(sum_0, sum_0, tmp_fp);
                }

                for (int j = 0; j < n_lin_; j++) {
                    //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
                    if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][x]);
                    else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][x]);
                    else sum_0 += lin_coeffs_bp_[j] * lin_ext_[j][x];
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
    ProverMsg procedure_8(const std::vector<Fp>& t_hat,
                          const Fp& C_prev) const {
        const Fp& wi = precomp_->w[cur_round_ - 1];
        Fp l0   = eq_prefix_ * (fp_one_ - wi);
        Fp l1   = eq_prefix_ * wi;
        Fp l_inf = l1 - l0;

        assert(!IsZero(l1));

        // t_i(1) from: l0*t(0) + l1*t(1) = C_prev
        Fp t_at_1 = (C_prev - l0 * t_hat[1]) / l1;

        // t_i(2) via cached Lagrange interpolation
        Fp t_at_2 = t_lag_.eval_at_2(t_hat[0], t_hat[1], t_at_1);

        // eq_single(wi, 2) = 2*wi*(2) + (1-wi)*(1-2) ... actually:
        // eq(wi, 2) = wi*2 + (1-wi)*(1-2) = 2*wi + (1-wi)*(-1) = 3*wi - 1
        Fp l2 = eq_prefix_ * (fp_three_ * wi - fp_one_);

        ProverMsg msg;
        msg.evals.resize(3);
        msg.evals[0] = l_inf * t_hat[0];   // s(infty)
        msg.evals[1] = l0 * t_hat[1];      // s(0)
        msg.evals[2] = l2 * t_at_2;        // s(2)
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
    // Derive next C (uses cached Lagrange interpolation)
    // --------------------------------------------------------
    Fp derive_next_C(const ProverMsg& msg,
                     const Fp& C_cur, const Fp& r) const {
        Fp s1 = C_cur - msg.evals[1];
        return s_lag_.eval(msg.evals[0], msg.evals[1], s1,
                           msg.evals[2], r);
    }

    // --------------------------------------------------------
    // Bind challenge
    // --------------------------------------------------------
    void bind(const Fp& r) {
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
                    Bp dL = qt[j].left_evals[h + x] - qt[j].left_evals[x];
                    quad_L_ext_[j][x] =
                        sl_mul(dL, r) + bp_to_fp(qt[j].left_evals[x]);

                    Bp dR = qt[j].right_evals[h + x] - qt[j].right_evals[x];
                    quad_R_ext_[j][x] =
                        sl_mul(dR, r) + bp_to_fp(qt[j].right_evals[x]);
                }
            }

            lin_ext_.resize(n_lin_);
            for (int j = 0; j < n_lin_; j++) {
                lin_ext_[j].resize(h);
                for (int x = 0; x < h; x++) {
                    Bp dO = lt[j].evals[h + x] - lt[j].evals[x];
                    lin_ext_[j][x] =
                        sl_mul(dO, r) + bp_to_fp(lt[j].evals[x]);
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

// ================================================================
// Test harness
// ================================================================
void run_test(int ell, int n_quad, int n_lin, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", n_quad=" << n_quad << ", n_lin=" << n_lin
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    std::vector<Fp> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

    std::vector<QuadTerm> qt(n_quad);
    for (int j = 0; j < n_quad; j++) {
        qt[j].coeff = RandomBnd(10) - 5;
        qt[j].left_evals.resize(N);
        qt[j].right_evals.resize(N);
        for (int x = 0; x < N; x++) {
            qt[j].left_evals[x]  = to_bp(RandomBnd(100));
            qt[j].right_evals[x] = to_bp(RandomBnd(100));
        }
    }

    std::vector<LinTerm> lt(n_lin);
    for (int j = 0; j < n_lin; j++) {
        lt[j].coeff = RandomBnd(10) - 5;
        lt[j].evals.resize(N);
        for (int x = 0; x < N; x++)
            lt[j].evals[x] = to_bp(RandomBnd(100));
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
    Fp C0 = compute_claimed_sum(ell, w, qt, lt);
    std::cout << "  C_0 = " << C0 << std::endl;

    std::vector<Fp> challenges(ell);
    for (int i = 0; i < ell; i++) challenges[i] = random_zz_pE();

    SumCheckProductWithEqProver prover(precomp);
    auto round_msgs = prover.prove(qt, lt, challenges, C0);
    FinalEvals fpk = prover.final_evals();

    bool pass = SumCheckProductWithEqProver::verify(
        precomp, qt, lt, challenges, C0, round_msgs, fpk);

    // Per-round debug
    SumCheckVerifier dbg(ell, C0);
    for (int i = 0; i < ell; i++) {
        Fp s1 = dbg.C - round_msgs[i].evals[1];
        std::cout << "  Round " << (i + 1)
                  << (i + 1 <= ell / 2 ? " [ph1]" : " [ph2]")
                  << (i == 0 ? " [sv]" : "")
                  << ": s(0)+s(1)==C ? "
                  << ((round_msgs[i].evals[1] + s1) == dbg.C ? "Y" : "N")
                  << std::endl;
        dbg.process_round(round_msgs[i], challenges[i]);
    }

    Fp eq_r = eq_eval_scalar(w, challenges);
    Fp h_r = to_fp(0);
    for (int j = 0; j < n_quad; j++)
        h_r += to_fp(qt[j].coeff)
             * fpk.quad_evals[j].first * fpk.quad_evals[j].second;
    for (int j = 0; j < n_lin; j++)
        h_r += to_fp(lt[j].coeff) * fpk.lin_evals[j];

    std::cout << "  final = "
              << (dbg.final_check(eq_r * h_r) ? "Y" : "N") << std::endl;
    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

void run_shared_test(int ell, int n_quad, int n_lin,
                     int n_inst, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " Shared Precomp Test: ell=" << ell
              << ", n_quad=" << n_quad << ", n_lin=" << n_lin
              << ", inst=" << n_inst << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    std::vector<Fp> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
    SumCheckProductWithEqProver prover(precomp);

    bool all_pass = true;
    for (int inst = 0; inst < n_inst; inst++) {
        std::vector<QuadTerm> qt(n_quad);
        for (int j = 0; j < n_quad; j++) {
            qt[j].coeff = RandomBnd(10) - 5;
            qt[j].left_evals.resize(N);
            qt[j].right_evals.resize(N);
            for (int x = 0; x < N; x++) {
                qt[j].left_evals[x]  = to_bp(RandomBnd(100));
                qt[j].right_evals[x] = to_bp(RandomBnd(100));
            }
        }

        std::vector<LinTerm> lt(n_lin);
        for (int j = 0; j < n_lin; j++) {
            lt[j].coeff = RandomBnd(10) - 5;
            lt[j].evals.resize(N);
            for (int x = 0; x < N; x++)
                lt[j].evals[x] = to_bp(RandomBnd(100));
        }

        Fp C0 = compute_claimed_sum(ell, w, qt, lt);

        std::vector<Fp> chal(ell);
        for (int i = 0; i < ell; i++) chal[i] = random_zz_pE();

        auto msgs = prover.prove(qt, lt, chal, C0);
        FinalEvals fpk = prover.final_evals();

        bool pass = SumCheckProductWithEqProver::verify(
            precomp, qt, lt, chal, C0, msgs, fpk);

        std::cout << "  Instance " << (inst + 1) << ": "
                  << (pass ? "PASSED" : "FAILED") << std::endl;
        all_pass = all_pass && pass;
    }

    std::cout << "  ==> " << (all_pass ? "ALL PASSED" : "SOME FAILED")
              << std::endl << std::endl;
}

void run_edge_tests() {
    std::cout << "==========================================" << std::endl;
    std::cout << " Edge Cases" << std::endl;
    std::cout << "==========================================" << std::endl;

    run_test(4, 3, 0, 1000);  // quad only
    run_test(4, 0, 3, 1001);  // linear only
    run_test(4, 1, 0, 1002);  // single quad
    run_test(4, 0, 1, 1003);  // single linear
    run_test(2, 1, 1, 1004);  // minimal ell=2

    // Zero coefficient
    {
        int ell = 4, N = 1 << ell;
        SetSeed(to_ZZ(2000));
        std::vector<Fp> w(ell);
        for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

        std::vector<QuadTerm> qt(2);
        qt[0].coeff = 0; qt[1].coeff = 3;
        for (int j = 0; j < 2; j++) {
            qt[j].left_evals.resize(N);
            qt[j].right_evals.resize(N);
            for (int x = 0; x < N; x++) {
                qt[j].left_evals[x]  = to_bp(RandomBnd(50));
                qt[j].right_evals[x] = to_bp(RandomBnd(50));
            }
        }

        std::vector<LinTerm> lt(1);
        lt[0].coeff = -2;
        lt[0].evals.resize(N);
        for (int x = 0; x < N; x++)
            lt[0].evals[x] = to_bp(RandomBnd(50));

        auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
        Fp C0 = compute_claimed_sum(ell, w, qt, lt);
        std::vector<Fp> chal(ell);
        for (int i = 0; i < ell; i++) chal[i] = random_zz_pE();

        SumCheckProductWithEqProver prover(precomp);
        auto msgs = prover.prove(qt, lt, chal, C0);
        auto fpk = prover.final_evals();
        bool pass = SumCheckProductWithEqProver::verify(
            precomp, qt, lt, chal, C0, msgs, fpk);
        std::cout << "  Zero coeff: "
                  << (pass ? "PASSED" : "FAILED") << std::endl;
    }

    // Negative coefficients
    {
        int ell = 5, N = 1 << ell;
        SetSeed(to_ZZ(3000));
        std::vector<Fp> w(ell);
        for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

        std::vector<QuadTerm> qt(2);
        qt[0].coeff = -7; qt[1].coeff = 4;
        for (int j = 0; j < 2; j++) {
            qt[j].left_evals.resize(N);
            qt[j].right_evals.resize(N);
            for (int x = 0; x < N; x++) {
                qt[j].left_evals[x]  = to_bp(RandomBnd(50));
                qt[j].right_evals[x] = to_bp(RandomBnd(50));
            }
        }

        std::vector<LinTerm> lt(2);
        lt[0].coeff = -3; lt[1].coeff = 5;
        for (int j = 0; j < 2; j++) {
            lt[j].evals.resize(N);
            for (int x = 0; x < N; x++)
                lt[j].evals[x] = to_bp(RandomBnd(50));
        }

        auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
        Fp C0 = compute_claimed_sum(ell, w, qt, lt);
        std::vector<Fp> chal(ell);
        for (int i = 0; i < ell; i++) chal[i] = random_zz_pE();

        SumCheckProductWithEqProver prover(precomp);
        auto msgs = prover.prove(qt, lt, chal, C0);
        auto fpk = prover.final_evals();
        bool pass = SumCheckProductWithEqProver::verify(
            precomp, qt, lt, chal, C0, msgs, fpk);
        std::cout << "  Neg coeff: "
                  << (pass ? "PASSED" : "FAILED") << std::endl;
    }

    std::cout << std::endl;
}

void test_mult() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test(2, 2, 1, 1);
    run_test(4, 2, 2, 42);
    run_test(6, 3, 2, 99);
    run_test(8, 2, 1, 123);
    run_test(10, 1, 1, 7);

    // Odd ell
    run_test(3, 2, 1, 10);
    run_test(5, 2, 2, 20);
    run_test(7, 3, 1, 30);
    run_test(9, 1, 2, 40);

    // Shared precomp
    run_shared_test(6, 2, 1, 5, 200);
    run_shared_test(7, 3, 2, 3, 300);

    // Edge cases
    run_edge_tests();
}


/***************************************************************

          			When inputs are Fp

****************************************************************/

struct QuadTermExt {
    long coeff;
    std::vector<Fp> left_evals;
    std::vector<Fp> right_evals;
};

struct LinTermExt {
    long coeff;
    std::vector<Fp> evals;
};


struct LinTermExtFp {
    Fp coeff;
    std::vector<Fp> evals;
};

class SumCheckProductWithEqExtProver {
public:
    static constexpr int INNER_DEG = 2;

    SumCheckProductWithEqExtProver(
        const std::shared_ptr<EqPolyPrecomputation>& precomp)
        : precomp_(precomp),
          ell_(precomp->ell),
          half_ell_(precomp->half_ell),
          outer_ell_(precomp->outer_ell)
    {}

    // --------------------------------------------------------
    // prove: zero-copy for base-field arrays in round 1
    // --------------------------------------------------------
    std::vector<ProverMsg> prove(
        const std::vector<QuadTermExt>& quad_terms,
        const std::vector<LinTermExt>& lin_terms,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum)
    {
        assert((int)challenges.size() == ell_);
        int N = 1 << ell_;

        // Reset state
        n_quad_ = (int)quad_terms.size();
        n_lin_  = (int)lin_terms.size();
        cur_round_ = 1;
        eq_prefix_ = to_fp(1);
        round1_done_ = false;
        eq_table_.clear();

        // Zero-copy: store pointers to external base-field data
        quad_terms_ptr_ = &quad_terms;
        lin_terms_ptr_  = &lin_terms;

        // Precompute field-converted coefficients (tiny cost)
        quad_coeffs_fp_.resize(n_quad_);
        if_skip_quad.resize(n_quad_);
        for (int j = 0; j < n_quad_; j++) {
            quad_coeffs_fp_[j] = to_fp(quad_terms[j].coeff);
            if(quad_terms[j].coeff == 1) if_skip_quad[j] = true;
        }
        
        lin_coeffs_fp_.resize(n_lin_);
        if_skip_lin_and_add.resize(n_lin_);
        if_skip_lin_and_sub.resize(n_lin_);
        for (int j = 0; j < n_lin_; j++) {
            lin_coeffs_fp_[j] = to_fp(lin_terms[j].coeff);
            if(lin_terms[j].coeff == 1) if_skip_lin_and_add[j] = true;
            if(lin_terms[j].coeff == -1) if_skip_lin_and_sub[j] = true;
        }

        // Clear extension arrays
        quad_L_ext_.clear();
        quad_R_ext_.clear();
        lin_ext_.clear();

        // Run protocol
        std::vector<ProverMsg> msgs;
        msgs.reserve(ell_);
        Fp C_cur = claimed_sum;

        for (int i = 0; i < ell_; i++) {
            ProverMsg msg = compute_round_msg(C_cur);
            msgs.push_back(std::move(msg));
            C_cur = derive_next_C(msgs.back(), C_cur, challenges[i]);
            bind(challenges[i]);
        }

        quad_terms_ptr_ = nullptr;
        lin_terms_ptr_  = nullptr;
        return msgs;
    }

    // --------------------------------------------------------
    // prove overload: accepts LinTermExtFp (Fp-typed coeff)
    // --------------------------------------------------------
    std::vector<ProverMsg> prove(
        const std::vector<QuadTermExt>& quad_terms,
        const std::vector<LinTermExtFp>& lin_terms_fp,
        const std::vector<Fp>& challenges,
        const Fp& claimed_sum)
    {
        assert((int)challenges.size() == ell_);
        int N = 1 << ell_;

        // Reset state
        n_quad_ = (int)quad_terms.size();
        n_lin_  = (int)lin_terms_fp.size();
        cur_round_ = 1;
        eq_prefix_ = to_fp(1);
        round1_done_ = false;
        eq_table_.clear();
        use_lin_fp_ = true;

        // Zero-copy: store pointers to external data
        quad_terms_ptr_ = &quad_terms;
        lin_terms_ptr_  = nullptr;
        lin_terms_fp_ptr_ = &lin_terms_fp;

        // Precompute field-converted coefficients (tiny cost)
        quad_coeffs_fp_.resize(n_quad_);
        if_skip_quad.resize(n_quad_);
        for (int j = 0; j < n_quad_; j++) {
            quad_coeffs_fp_[j] = to_fp(quad_terms[j].coeff);
            if(quad_terms[j].coeff == 1) if_skip_quad[j] = true;
        }
        
        lin_coeffs_fp_.resize(n_lin_);
        if_skip_lin_and_add.resize(n_lin_);
        if_skip_lin_and_sub.resize(n_lin_);
        for (int j = 0; j < n_lin_; j++) {
            lin_coeffs_fp_[j] = lin_terms_fp[j].coeff;  // direct Fp assignment
            if_skip_lin_and_add[j] = false;  // no integer optimization for Fp coeff
            if_skip_lin_and_sub[j] = false;
        }

        // Clear extension arrays
        quad_L_ext_.clear();
        quad_R_ext_.clear();
        lin_ext_.clear();

        // Run protocol
        std::vector<ProverMsg> msgs;
        msgs.reserve(ell_);
        Fp C_cur = claimed_sum;

        for (int i = 0; i < ell_; i++) {
            ProverMsg msg = compute_round_msg(C_cur);
            msgs.push_back(std::move(msg));
            C_cur = derive_next_C(msgs.back(), C_cur, challenges[i]);
            bind(challenges[i]);
        }

        quad_terms_ptr_ = nullptr;
        lin_terms_fp_ptr_ = nullptr;
        use_lin_fp_ = false;
        return msgs;
    }

private:
    std::shared_ptr<EqPolyPrecomputation> precomp_;
    int ell_, half_ell_, outer_ell_;

    // Per-prove state
    int n_quad_, n_lin_;
    int cur_round_;
    Fp eq_prefix_;
    bool round1_done_;

    // Zero-copy: pointers to external data (round 1 only)
    const std::vector<QuadTermExt>* quad_terms_ptr_ = nullptr;
    const std::vector<LinTermExt>*  lin_terms_ptr_  = nullptr;
    const std::vector<LinTermExtFp>* lin_terms_fp_ptr_ = nullptr;
    bool use_lin_fp_ = false;  // true when using LinTermExtFp overload

    // Precomputed coefficients in both field representations
    //std::vector<Bp> quad_coeffs_bp_;
    std::vector<Fp> quad_coeffs_fp_;
    //std::vector<Bp> lin_coeffs_bp_;
    std::vector<Fp> lin_coeffs_fp_;
    std::vector<bool> if_skip_quad;
    std::vector<bool> if_skip_lin_and_add;
    std::vector<bool> if_skip_lin_and_sub;

    // Extension-field polynomial tables (round 2+)
    std::vector<std::vector<Fp>> quad_L_ext_, quad_R_ext_;
    std::vector<std::vector<Fp>> lin_ext_;

    // Phase 2 eq table
    std::vector<Fp> eq_table_;

    // Lagrange caches (constructed once, reused every round)
    TLagrangeCache t_lag_;
    SLagrangeCache s_lag_;

    // Precomputed constants
    Fp fp_one_  = to_fp(1);
    Fp fp_two_  = to_fp(2);
    Fp fp_three_ = to_fp(3);

    // --------------------------------------------------------
    // Size helpers
    // --------------------------------------------------------
    long half() const { return 1L << (ell_ - cur_round_); }
    long inner_size() const { return 1L << (half_ell_ - cur_round_); }
    long outer_size() const { return 1L << outer_ell_; }

    // --------------------------------------------------------
    // Compute t_i on U_hat_2 = {infty, 0}
    // --------------------------------------------------------
    std::vector<Fp> compute_t_evals() const {
        Fp t_inf, t_0;
        long h = half();
        Fp tmp_fp;

        if (cur_round_ <= half_ell_) {
            long in_sz  = inner_size();
            long out_sz = outer_size();

            const std::vector<Fp>* eq_in_ptr = nullptr;
            if (cur_round_ < half_ell_)
                eq_in_ptr = &precomp_->eq_inner[cur_round_];

            if (!round1_done_) {
                // ---- Round 1: ss + sl (zero-copy from external data) ----
                const auto& qt = *quad_terms_ptr_;

                for (int xR = 0; xR < out_sz; xR++) {
                    Fp inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        Fp eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : fp_one_;

                        Fp sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            Fp lowL = qt[j].left_evals[idx];
                            Fp lowR = qt[j].right_evals[idx];
                            Fp dL   = qt[j].left_evals[h + idx] - lowL;
                            Fp dR   = qt[j].right_evals[h + idx] - lowR;
                            //sum_inf += quad_coeffs_bp_[j] * dL * dR;
                            mul(tmp_fp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_inf, sum_inf, tmp_fp);
                            //sum_0   += quad_coeffs_bp_[j] * lowL * lowR;
                            mul(tmp_fp, lowR, lowL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_0, sum_0, tmp_fp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            // Read evals from the correct source
                            const Fp& lin_eval_j = use_lin_fp_
                                ? (*lin_terms_fp_ptr_)[j].evals[idx]
                                : (*lin_terms_ptr_)[j].evals[idx];
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_eval_j);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_eval_j);
                            else sum_0 += lin_coeffs_fp_[j] * lin_eval_j;
                        }

                        inner_inf += sum_inf * eq_w;
                        inner_0   += sum_0   * eq_w;
                    }

                    const Fp& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }

            } else {
                // ---- Rounds 2..half_ell: extension field (ll) ----
                for (int xR = 0; xR < out_sz; xR++) {
                    Fp inner_inf, inner_0;

                    for (int xL = 0; xL < in_sz; xL++) {
                        int idx = xL * out_sz + xR;

                        Fp eq_w = (eq_in_ptr != nullptr)
                                  ? (*eq_in_ptr)[xL] : fp_one_;

                        Fp sum_inf, sum_0;

                        for (int j = 0; j < n_quad_; j++) {
                            const Fp& lowL = quad_L_ext_[j][idx];
                            const Fp& lowR = quad_R_ext_[j][idx];
                            Fp dL = quad_L_ext_[j][h + idx] - lowL;
                            Fp dR = quad_R_ext_[j][h + idx] - lowR;
                            //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                            mul(tmp_fp, dR, dL);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_inf, sum_inf, tmp_fp);
                            //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                            mul(tmp_fp, lowL, lowR);
                            if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                            add(sum_0, sum_0, tmp_fp);
                        }

                        for (int j = 0; j < n_lin_; j++) {
                            //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
                            if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][idx]);
                            else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][idx]);
                            else sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
                        }

                        inner_inf += eq_w * sum_inf;
                        inner_0   += eq_w * sum_0;
                    }

                    const Fp& eq_out = precomp_->eq_outer[xR];
                    t_inf += eq_out * inner_inf;
                    t_0   += eq_out * inner_0;
                }
            }

        } else {
            // ===== Phase 2: standard with eq_table =====
            assert((int)eq_table_.size() == h);

            for (int x = 0; x < h; x++) {
                const Fp& eq_w = eq_table_[x];

                Fp sum_inf, sum_0;

                for (int j = 0; j < n_quad_; j++) {
                    const Fp& lowL = quad_L_ext_[j][x];
                    const Fp& lowR = quad_R_ext_[j][x];
                    Fp dL = quad_L_ext_[j][h + x] - lowL;
                    Fp dR = quad_R_ext_[j][h + x] - lowR;
                    //sum_inf += quad_coeffs_fp_[j] * dL * dR;
                    mul(tmp_fp, dR, dL);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                    add(sum_inf, sum_inf, tmp_fp);
                    //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
                    mul(tmp_fp, lowL, lowR);
                    if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
                    add(sum_0, sum_0, tmp_fp);
                }

                for (int j = 0; j < n_lin_; j++) {
                    //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
                    if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][x]);
                    else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][x]);
                    else sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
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
    ProverMsg procedure_8(const std::vector<Fp>& t_hat,
                          const Fp& C_prev) const {
        const Fp& wi = precomp_->w[cur_round_ - 1];
        Fp l0   = eq_prefix_ * (fp_one_ - wi);
        Fp l1   = eq_prefix_ * wi;
        Fp l_inf = l1 - l0;

        assert(!IsZero(l1));

        // t_i(1) from: l0*t(0) + l1*t(1) = C_prev
        Fp t_at_1 = (C_prev - l0 * t_hat[1]) / l1;

        // t_i(2) via cached Lagrange interpolation
        Fp t_at_2 = t_lag_.eval_at_2(t_hat[0], t_hat[1], t_at_1);

        // eq_single(wi, 2) = 2*wi*(2) + (1-wi)*(1-2) ... actually:
        // eq(wi, 2) = wi*2 + (1-wi)*(1-2) = 2*wi + (1-wi)*(-1) = 3*wi - 1
        Fp l2 = eq_prefix_ * (fp_three_ * wi - fp_one_);

        ProverMsg msg;
        msg.evals.resize(3);
        msg.evals[0] = l_inf * t_hat[0];   // s(infty)
        msg.evals[1] = l0 * t_hat[1];      // s(0)
        msg.evals[2] = l2 * t_at_2;        // s(2)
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
    // Derive next C (uses cached Lagrange interpolation)
    // --------------------------------------------------------
    Fp derive_next_C(const ProverMsg& msg,
                     const Fp& C_cur, const Fp& r) const {
        Fp s1 = C_cur - msg.evals[1];
        return s_lag_.eval(msg.evals[0], msg.evals[1], s1,
                           msg.evals[2], r);
    }

    // --------------------------------------------------------
    // Bind challenge
    // --------------------------------------------------------
    void bind(const Fp& r) {
        int h = half();
        eq_prefix_ *= eq_single(precomp_->w[cur_round_ - 1], r);

        if (!round1_done_) {
            // Round 1 bind: read external base data, produce ext arrays
            const auto& qt = *quad_terms_ptr_;

            quad_L_ext_.resize(n_quad_);
            quad_R_ext_.resize(n_quad_);
            for (int j = 0; j < n_quad_; j++) {
                quad_L_ext_[j].resize(h);
                quad_R_ext_[j].resize(h);
                for (int x = 0; x < h; x++) {
                    Fp dL = qt[j].left_evals[h + x] - qt[j].left_evals[x];
                    quad_L_ext_[j][x] = dL * r + qt[j].left_evals[x];

                    Fp dR = qt[j].right_evals[h + x] - qt[j].right_evals[x];
                    quad_R_ext_[j][x] = dR * r + qt[j].right_evals[x];
                }
            }

            lin_ext_.resize(n_lin_);
            for (int j = 0; j < n_lin_; j++) {
                lin_ext_[j].resize(h);
                for (int x = 0; x < h; x++) {
                    // Read evals from the correct source
                    const Fp& lo = use_lin_fp_
                        ? (*lin_terms_fp_ptr_)[j].evals[x]
                        : (*lin_terms_ptr_)[j].evals[x];
                    const Fp& hi = use_lin_fp_
                        ? (*lin_terms_fp_ptr_)[j].evals[h + x]
                        : (*lin_terms_ptr_)[j].evals[h + x];
                    Fp dO = hi - lo;
                    lin_ext_[j][x] = dO * r + lo;
                }
            }

            quad_terms_ptr_ = nullptr;
            lin_terms_ptr_  = nullptr;
            lin_terms_fp_ptr_ = nullptr;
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


// class SumCheckProductWithEqExtProver {
// public:
//     static constexpr int INNER_DEG = 2;

//     SumCheckProductWithEqExtProver(
//         const std::shared_ptr<EqPolyPrecomputation>& precomp)
//         : precomp_(precomp),
//           ell_(precomp->ell),
//           half_ell_(precomp->half_ell),
//           outer_ell_(precomp->outer_ell)
//     {}

//     // --------------------------------------------------------
//     // prove: zero-copy for base-field arrays in round 1
//     // --------------------------------------------------------
//     std::vector<ProverMsg> prove(
//         const std::vector<QuadTermExt>& quad_terms,
//         const std::vector<LinTermExt>& lin_terms,
//         const std::vector<Fp>& challenges,
//         const Fp& claimed_sum)
//     {
//         assert((int)challenges.size() == ell_);
//         int N = 1 << ell_;

//         // Reset state
//         n_quad_ = (int)quad_terms.size();
//         n_lin_  = (int)lin_terms.size();
//         cur_round_ = 1;
//         eq_prefix_ = to_fp(1);
//         round1_done_ = false;
//         eq_table_.clear();

//         // Zero-copy: store pointers to external base-field data
//         quad_terms_ptr_ = &quad_terms;
//         lin_terms_ptr_  = &lin_terms;

//         // Precompute field-converted coefficients (tiny cost)
//         quad_coeffs_fp_.resize(n_quad_);
//         if_skip_quad.resize(n_quad_);
//         for (int j = 0; j < n_quad_; j++) {
//             quad_coeffs_fp_[j] = to_fp(quad_terms[j].coeff);
//             if(quad_terms[j].coeff == 1) if_skip_quad[j] = true;
//         }
        
//         lin_coeffs_fp_.resize(n_lin_);
//         if_skip_lin_and_add.resize(n_lin_);
//         if_skip_lin_and_sub.resize(n_lin_);
//         for (int j = 0; j < n_lin_; j++) {
//             lin_coeffs_fp_[j] = to_fp(lin_terms[j].coeff);
//             if(lin_terms[j].coeff == 1) if_skip_lin_and_add[j] = true;
//             if(lin_terms[j].coeff == -1) if_skip_lin_and_sub[j] = true;
//         }

//         // Clear extension arrays
//         quad_L_ext_.clear();
//         quad_R_ext_.clear();
//         lin_ext_.clear();

//         // Run protocol
//         std::vector<ProverMsg> msgs;
//         msgs.reserve(ell_);
//         Fp C_cur = claimed_sum;

//         for (int i = 0; i < ell_; i++) {
//             ProverMsg msg = compute_round_msg(C_cur);
//             msgs.push_back(std::move(msg));
//             C_cur = derive_next_C(msgs.back(), C_cur, challenges[i]);
//             bind(challenges[i]);
//         }

//         quad_terms_ptr_ = nullptr;
//         lin_terms_ptr_  = nullptr;
//         return msgs;
//     }

// private:
//     std::shared_ptr<EqPolyPrecomputation> precomp_;
//     int ell_, half_ell_, outer_ell_;

//     // Per-prove state
//     int n_quad_, n_lin_;
//     int cur_round_;
//     Fp eq_prefix_;
//     bool round1_done_;

//     // Zero-copy: pointers to external data (round 1 only)
//     const std::vector<QuadTermExt>* quad_terms_ptr_ = nullptr;
//     const std::vector<LinTermExt>*  lin_terms_ptr_  = nullptr;

//     // Precomputed coefficients in both field representations
//     //std::vector<Bp> quad_coeffs_bp_;
//     std::vector<Fp> quad_coeffs_fp_;
//     //std::vector<Bp> lin_coeffs_bp_;
//     std::vector<Fp> lin_coeffs_fp_;
//     std::vector<bool> if_skip_quad;
//     std::vector<bool> if_skip_lin_and_add;
//     std::vector<bool> if_skip_lin_and_sub;

//     // Extension-field polynomial tables (round 2+)
//     std::vector<std::vector<Fp>> quad_L_ext_, quad_R_ext_;
//     std::vector<std::vector<Fp>> lin_ext_;

//     // Phase 2 eq table
//     std::vector<Fp> eq_table_;

//     // Lagrange caches (constructed once, reused every round)
//     TLagrangeCache t_lag_;
//     SLagrangeCache s_lag_;

//     // Precomputed constants
//     Fp fp_one_  = to_fp(1);
//     Fp fp_two_  = to_fp(2);
//     Fp fp_three_ = to_fp(3);

//     // --------------------------------------------------------
//     // Size helpers
//     // --------------------------------------------------------
//     long half() const { return 1L << (ell_ - cur_round_); }
//     long inner_size() const { return 1L << (half_ell_ - cur_round_); }
//     long outer_size() const { return 1L << outer_ell_; }

//     // --------------------------------------------------------
//     // Compute t_i on U_hat_2 = {infty, 0}
//     // --------------------------------------------------------
//     std::vector<Fp> compute_t_evals() const {
//         Fp t_inf, t_0;
//         long h = half();
//         Fp tmp_fp;

//         if (cur_round_ <= half_ell_) {
//             long in_sz  = inner_size();
//             long out_sz = outer_size();

//             const std::vector<Fp>* eq_in_ptr = nullptr;
//             if (cur_round_ < half_ell_)
//                 eq_in_ptr = &precomp_->eq_inner[cur_round_];

//             if (!round1_done_) {
//                 // ---- Round 1: ss + sl (zero-copy from external data) ----
//                 const auto& qt = *quad_terms_ptr_;
//                 const auto& lt = *lin_terms_ptr_;

//                 for (int xR = 0; xR < out_sz; xR++) {
//                     Fp inner_inf, inner_0;

//                     for (int xL = 0; xL < in_sz; xL++) {
//                         int idx = xL * out_sz + xR;

//                         Fp eq_w = (eq_in_ptr != nullptr)
//                                   ? (*eq_in_ptr)[xL] : fp_one_;

//                         Fp sum_inf, sum_0;

//                         for (int j = 0; j < n_quad_; j++) {
//                             Fp lowL = qt[j].left_evals[idx];
//                             Fp lowR = qt[j].right_evals[idx];
//                             Fp dL   = qt[j].left_evals[h + idx] - lowL;
//                             Fp dR   = qt[j].right_evals[h + idx] - lowR;
//                             //sum_inf += quad_coeffs_bp_[j] * dL * dR;
//                             mul(tmp_fp, dR, dL);
//                             if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                             add(sum_inf, sum_inf, tmp_fp);
//                             //sum_0   += quad_coeffs_bp_[j] * lowL * lowR;
//                             mul(tmp_fp, lowR, lowL);
//                             if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                             add(sum_0, sum_0, tmp_fp);
//                         }

//                         for (int j = 0; j < n_lin_; j++) {
//                             // sum_0 += lin_coeffs_bp_[j] * lt[j].evals[idx]
//                             if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lt[j].evals[idx]);
//                             else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lt[j].evals[idx]);
//                             else sum_0 += lin_coeffs_fp_[j] * lt[j].evals[idx];
//                         }

//                         inner_inf += sum_inf * eq_w;
//                         inner_0   += sum_0   * eq_w;
//                     }

//                     const Fp& eq_out = precomp_->eq_outer[xR];
//                     t_inf += eq_out * inner_inf;
//                     t_0   += eq_out * inner_0;
//                 }

//             } else {
//                 // ---- Rounds 2..half_ell: extension field (ll) ----
//                 for (int xR = 0; xR < out_sz; xR++) {
//                     Fp inner_inf, inner_0;

//                     for (int xL = 0; xL < in_sz; xL++) {
//                         int idx = xL * out_sz + xR;

//                         Fp eq_w = (eq_in_ptr != nullptr)
//                                   ? (*eq_in_ptr)[xL] : fp_one_;

//                         Fp sum_inf, sum_0;

//                         for (int j = 0; j < n_quad_; j++) {
//                             const Fp& lowL = quad_L_ext_[j][idx];
//                             const Fp& lowR = quad_R_ext_[j][idx];
//                             Fp dL = quad_L_ext_[j][h + idx] - lowL;
//                             Fp dR = quad_R_ext_[j][h + idx] - lowR;
//                             //sum_inf += quad_coeffs_fp_[j] * dL * dR;
//                             mul(tmp_fp, dR, dL);
//                             if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                             add(sum_inf, sum_inf, tmp_fp);
//                             //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
//                             mul(tmp_fp, lowL, lowR);
//                             if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                             add(sum_0, sum_0, tmp_fp);
//                         }

//                         for (int j = 0; j < n_lin_; j++) {
//                             //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
//                             if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][idx]);
//                             else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][idx]);
//                             else sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][idx];
//                         }

//                         inner_inf += eq_w * sum_inf;
//                         inner_0   += eq_w * sum_0;
//                     }

//                     const Fp& eq_out = precomp_->eq_outer[xR];
//                     t_inf += eq_out * inner_inf;
//                     t_0   += eq_out * inner_0;
//                 }
//             }

//         } else {
//             // ===== Phase 2: standard with eq_table =====
//             assert((int)eq_table_.size() == h);

//             for (int x = 0; x < h; x++) {
//                 const Fp& eq_w = eq_table_[x];

//                 Fp sum_inf, sum_0;

//                 for (int j = 0; j < n_quad_; j++) {
//                     const Fp& lowL = quad_L_ext_[j][x];
//                     const Fp& lowR = quad_R_ext_[j][x];
//                     Fp dL = quad_L_ext_[j][h + x] - lowL;
//                     Fp dR = quad_R_ext_[j][h + x] - lowR;
//                     //sum_inf += quad_coeffs_fp_[j] * dL * dR;
//                     mul(tmp_fp, dR, dL);
//                     if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                     add(sum_inf, sum_inf, tmp_fp);
//                     //sum_0   += quad_coeffs_fp_[j] * lowL * lowR;
//                     mul(tmp_fp, lowL, lowR);
//                     if(!if_skip_quad[j]) mul(tmp_fp, tmp_fp, quad_coeffs_fp_[j]);
//                     add(sum_0, sum_0, tmp_fp);
//                 }

//                 for (int j = 0; j < n_lin_; j++) {
//                     //sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
//                     if(if_skip_lin_and_sub[j]) sub(sum_0, sum_0, lin_ext_[j][x]);
//                     else if (if_skip_lin_and_add[j]) add(sum_0, sum_0, lin_ext_[j][x]);
//                     else sum_0 += lin_coeffs_fp_[j] * lin_ext_[j][x];
//                 }

//                 t_inf += eq_w * sum_inf;
//                 t_0   += eq_w * sum_0;
//             }
//         }

//         return {t_inf, t_0};
//     }

//     // --------------------------------------------------------
//     // Procedure 8 (hardcoded for INNER_DEG = 2)
//     // --------------------------------------------------------
//     ProverMsg procedure_8(const std::vector<Fp>& t_hat,
//                           const Fp& C_prev) const {
//         const Fp& wi = precomp_->w[cur_round_ - 1];
//         Fp l0   = eq_prefix_ * (fp_one_ - wi);
//         Fp l1   = eq_prefix_ * wi;
//         Fp l_inf = l1 - l0;

//         assert(!IsZero(l1));

//         // t_i(1) from: l0*t(0) + l1*t(1) = C_prev
//         Fp t_at_1 = (C_prev - l0 * t_hat[1]) / l1;

//         // t_i(2) via cached Lagrange interpolation
//         Fp t_at_2 = t_lag_.eval_at_2(t_hat[0], t_hat[1], t_at_1);

//         // eq_single(wi, 2) = 2*wi*(2) + (1-wi)*(1-2) ... actually:
//         // eq(wi, 2) = wi*2 + (1-wi)*(1-2) = 2*wi + (1-wi)*(-1) = 3*wi - 1
//         Fp l2 = eq_prefix_ * (fp_three_ * wi - fp_one_);

//         ProverMsg msg;
//         msg.evals.resize(3);
//         msg.evals[0] = l_inf * t_hat[0];   // s(infty)
//         msg.evals[1] = l0 * t_hat[1];      // s(0)
//         msg.evals[2] = l2 * t_at_2;        // s(2)
//         return msg;
//     }

//     // --------------------------------------------------------
//     // Compute round message
//     // --------------------------------------------------------
//     ProverMsg compute_round_msg(const Fp& C_prev) {
//         std::vector<Fp> t_hat = compute_t_evals();
//         return procedure_8(t_hat, C_prev);
//     }

//     // --------------------------------------------------------
//     // Derive next C (uses cached Lagrange interpolation)
//     // --------------------------------------------------------
//     Fp derive_next_C(const ProverMsg& msg,
//                      const Fp& C_cur, const Fp& r) const {
//         Fp s1 = C_cur - msg.evals[1];
//         return s_lag_.eval(msg.evals[0], msg.evals[1], s1,
//                            msg.evals[2], r);
//     }

//     // --------------------------------------------------------
//     // Bind challenge
//     // --------------------------------------------------------
//     void bind(const Fp& r) {
//         int h = half();
//         eq_prefix_ *= eq_single(precomp_->w[cur_round_ - 1], r);

//         if (!round1_done_) {
//             // Round 1 bind: read external base data, produce ext arrays
//             const auto& qt = *quad_terms_ptr_;
//             const auto& lt = *lin_terms_ptr_;

//             quad_L_ext_.resize(n_quad_);
//             quad_R_ext_.resize(n_quad_);
//             for (int j = 0; j < n_quad_; j++) {
//                 quad_L_ext_[j].resize(h);
//                 quad_R_ext_[j].resize(h);
//                 for (int x = 0; x < h; x++) {
//                     Fp dL = qt[j].left_evals[h + x] - qt[j].left_evals[x];
//                     quad_L_ext_[j][x] = dL * r + qt[j].left_evals[x];

//                     Fp dR = qt[j].right_evals[h + x] - qt[j].right_evals[x];
//                     quad_R_ext_[j][x] = dR * r + qt[j].right_evals[x];
//                 }
//             }

//             lin_ext_.resize(n_lin_);
//             for (int j = 0; j < n_lin_; j++) {
//                 lin_ext_[j].resize(h);
//                 for (int x = 0; x < h; x++) {
//                     Fp dO = lt[j].evals[h + x] - lt[j].evals[x];
//                     lin_ext_[j][x] = dO * r + lt[j].evals[x];
//                 }
//             }

//             quad_terms_ptr_ = nullptr;
//             lin_terms_ptr_  = nullptr;
//             round1_done_ = true;

//             } else {
//             // Rounds 2+: in-place update (ll mults)
//             for (int j = 0; j < n_quad_; j++) {
//                 for (int x = 0; x < h; x++) {
//                     quad_L_ext_[j][x] +=
//                         (quad_L_ext_[j][h + x] - quad_L_ext_[j][x]) * r;
//                     quad_R_ext_[j][x] +=
//                         (quad_R_ext_[j][h + x] - quad_R_ext_[j][x]) * r;
//                 }
//                 quad_L_ext_[j].resize(h);
//                 quad_R_ext_[j].resize(h);
//             }

//             for (int j = 0; j < n_lin_; j++) {
//                 for (int x = 0; x < h; x++) {
//                     lin_ext_[j][x] +=
//                         (lin_ext_[j][h + x] - lin_ext_[j][x]) * r;
//                 }
//                 lin_ext_[j].resize(h);
//             }
//         }

//         // Phase transition
//         if (cur_round_ == half_ell_ && half_ell_ >= 1) {
//             eq_table_ = precomp_->eq_phase2_init;
//         }

//         // Phase 2: fold eq_table
//         if (cur_round_ > half_ell_ && (int)eq_table_.size() > 1) {
//             int eq_h = (int)eq_table_.size() / 2;
//             for (int j = 0; j < eq_h; j++)
//                 eq_table_[j] += eq_table_[eq_h + j];
//             eq_table_.resize(eq_h);
//         }

//         cur_round_++;
//     }
// };

Fp compute_claimed_sum(
    int ell,
    const std::vector<Fp>& w,
    const std::vector<QuadTermExt>& qt,
    const std::vector<LinTermExt>& lt)
{
    int N = 1 << ell;
    assert((int)w.size() == ell);
    std::vector<Fp> eq_full = compute_eq_table(w);
    Fp C0 = to_fp(0);
    for (int x = 0; x < N; x++) {
        Fp h_val = to_fp(0);
        for (int j = 0; j < (int)qt.size(); j++)
            h_val += to_fp(qt[j].coeff)
                   * qt[j].left_evals[x] * qt[j].right_evals[x];
        for (int j = 0; j < (int)lt.size(); j++)
            h_val += to_fp(lt[j].coeff) * lt[j].evals[x];
        C0 += h_val * eq_full[x];
    }
    return C0;
}

Fp compute_claimed_sum(
    int ell,
    const std::vector<Fp>& w,
    const std::vector<QuadTermExt>& qt,
    const std::vector<LinTermExtFp>& lt)
{
    int N = 1 << ell;
    assert((int)w.size() == ell);
    std::vector<Fp> eq_full = compute_eq_table(w);
    Fp C0 = to_fp(0);
    for (int x = 0; x < N; x++) {
        Fp h_val = to_fp(0);
        for (int j = 0; j < (int)qt.size(); j++)
            h_val += to_fp(qt[j].coeff)
                   * qt[j].left_evals[x] * qt[j].right_evals[x];
        for (int j = 0; j < (int)lt.size(); j++)
            h_val += lt[j].coeff * lt[j].evals[x];
        C0 += h_val * eq_full[x];
    }
    return C0;
}


void run_test_ext(int ell, int n_quad, int n_lin, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", n_quad=" << n_quad << ", n_lin=" << n_lin
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    std::vector<Fp> w(ell);
    for (int i = 0; i < ell; i++) w[i] = random_zz_pE();

    std::vector<QuadTermExt> qt(n_quad);
    for (int j = 0; j < n_quad; j++) {
        qt[j].coeff = RandomBnd(10) - 5;
        qt[j].left_evals.resize(N);
        qt[j].right_evals.resize(N);
        for (int x = 0; x < N; x++) {
            qt[j].left_evals[x]  = to_fp(RandomBnd(100));
            qt[j].right_evals[x] = to_fp(RandomBnd(100));
        }
    }

    std::vector<LinTermExtFp> lt(n_lin);
    for (int j = 0; j < n_lin; j++) {
        lt[j].coeff = random_zz_pE();
        lt[j].evals.resize(N);
        for (int x = 0; x < N; x++)
            lt[j].evals[x] = to_fp(RandomBnd(100));
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
    Fp C0 = compute_claimed_sum(ell, w, qt, lt);
    std::cout << "  C_0 = " << C0 << std::endl;

    std::vector<Fp> challenges(ell);
    for (int i = 0; i < ell; i++) challenges[i] = random_zz_pE();

    SumCheckProductWithEqExtProver prover(precomp);
    auto round_msgs = prover.prove(qt, lt, challenges, C0);
    
    // Per-round debug
    SumCheckVerifier dbg(ell, C0);
    for (int i = 0; i < ell; i++) {
        Fp s1 = dbg.C - round_msgs[i].evals[1];
        std::cout << "  Round " << (i + 1)
                  << (i + 1 <= ell / 2 ? " [ph1]" : " [ph2]")
                  << (i == 0 ? " [sv]" : "")
                  << ": s(0)+s(1)==C ? "
                  << ((round_msgs[i].evals[1] + s1) == dbg.C ? "Y" : "N")
                  << std::endl;
        dbg.process_round(round_msgs[i], challenges[i]);
    }

    Fp eq_r = eq_eval_scalar(w, challenges);
    Fp h_r = to_fp(0);
    for (int j = 0; j < n_quad; j++){
        h_r += to_fp(qt[j].coeff) * multilinear_eval_fp(qt[j].left_evals, challenges) * multilinear_eval_fp(qt[j].right_evals, challenges);
    }
    for (int j = 0; j < n_lin; j++){
        h_r += lt[j].coeff * multilinear_eval_fp(lt[j].evals, challenges);
    }
        

    std::cout << "  final = "
              << (dbg.final_check(eq_r * h_r) ? "Y" : "N") << std::endl;
}



void test_mult_ext() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_ext(2, 2, 1, 1);
    run_test_ext(4, 2, 2, 42);
    run_test_ext(6, 3, 2, 99);
    run_test_ext(8, 2, 1, 123);
    run_test_ext(10, 1, 1, 7);

    // Odd ell
    run_test_ext(3, 2, 1, 10);
    run_test_ext(5, 2, 2, 20);
    run_test_ext(7, 3, 1, 30);
    run_test_ext(9, 1, 2, 40);
}