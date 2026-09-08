#include <iostream>
#include <vector>
#include <cassert>
#include <memory>
#include <random>

#include <NTL/lzz_pE.h>
#include <NTL/lzz_pX.h>
#include <NTL/lzz_pXFactoring.h>
#include <NTL/lzz_p.h>
#include <NTL/ZZ.h>

using namespace std;
using namespace NTL;

#define time_mark(x) auto x = chrono::high_resolution_clock::now()
#define time_diff(start, end) (chrono::duration_cast<chrono::duration<double>>(end - start).count())

using Bp = zz_p;
using Fp = zz_pE;

/***************************************************************

                        Sumcheck PIOP

****************************************************************/
Fp lagrange_basis_at_r(
    const Fp& r,
    const int basis_index,  // 0->∞, 1->0, 2->1, ..., d->d-1
    const int d
){
    Fp one(1);

    if(basis_index == 0){
        // L_{U,0}(r) = r(r-1)(r-2)...(r-(d-1))
        Fp result = one;
        for(int j = 0; j < d; ++j){
            Fp j_conv(j);
            Fp diff = r - j_conv;
            mul(result, result, diff);
        }
        return result;
    }
    else {
        // L_{U,i}(r) for i = 1..d, point = i-1
        int point = basis_index - 1;
        Fp result = one;

        for(int j = 0; j < d; ++j){
            if(j == point) continue;

            Fp j_conv, point_conv;
            conv(j_conv, j);
            conv(point_conv, point);

            Fp numerator = r - j_conv;
            Fp denominator = point_conv - j_conv;

            Fp inv_denom;
            inv(inv_denom, denominator);

            mul(result, result, numerator);
            mul(result, result, inv_denom);
        }
        return result;
    }
}

Fp lagrange_interpolate(
    const Fp& s_at_0,
    const Fp& s_at_1,
    const vector<Fp>& other_evals,  // s(2), s(3), ..., s(d-1), s(∞)
    const Fp& r,
    const int d
){
    // U_d = {∞, 0, 1, 2, ..., d-1}
    vector<Fp> values(d + 1);
    values[0] = other_evals[d - 1];  // s(∞)
    values[1] = s_at_0;              // s(0)
    values[2] = s_at_1;              // s(1)
    for(int i = 2; i < d; ++i){
        values[i + 1] = other_evals[i - 1];  // s(2), ..., s(d-1)
    }

    Fp result(0);
    for(int i = 0; i <= d; ++i){
        Fp lag_basis = lagrange_basis_at_r(r, i, d);
        Fp contribution;
        mul(contribution, lag_basis, values[i]);
        add(result, result, contribution);
    }
    return result;
}

int get_eval_point(int u, int d){
    // Û_d = {∞, 0, 2, 3, ..., d-1}
    if(u == 0) return 0;
    else if(u < d - 1) return u + 1;
    else return -1;  // represent ∞
}

struct SumcheckProof {
    vector<vector<Fp>> round_messages;  // round_messages[i][u] = s_i(u)
    long length(int ext_deg){
        long res = 0;
        res = round_messages.size() * round_messages[0].size() * ext_deg;
        return res;
    }
};

struct SumcheckProverState {
    vector<vector<Fp>> last_round;
    int log_length;
    int d;
};

/***************************************************************
   Product prover: inputs are Bp tables, but prover sends Fp msgs
****************************************************************/
SumcheckProof sumcheck_product_prover(
    vector<vector<Bp>>& poly_evaluations,
    const vector<Fp>& challenges,
    const long log_length,
    const long length
){
    int d = (int)poly_evaluations.size();
    assert((int)challenges.size() == log_length);
    assert(d >= 2);

    SumcheckProof proof;
    proof.round_messages.resize(log_length);

    SumcheckProverState state;
    state.d = d;
    state.log_length = (int)log_length;

    // ============ dealing with round 1 ============
    long half_size = length / 2;
    proof.round_messages[0].resize(d);

    Bp tmp_p;
    Fp tmp_pe;
    vector<Bp> diff_bp(d);

    for(long i = 0; i < half_size; ++i){
        long left_val  = i;
        long right_val = i + half_size;

        for(int k = 0; k < d; ++k){
            sub(diff_bp[k], poly_evaluations[k][right_val],
                          poly_evaluations[k][left_val]);
        }

        for(int u = 0; u < d; ++u){
            Bp product_at_u(1);
            int eval_point = get_eval_point(u, d);  // 0, 2, 3, ..., d-1 or ∞

            if(eval_point == 0){
                for(int k = 0; k < d; ++k)
                    mul(product_at_u, product_at_u, poly_evaluations[k][left_val]);
            } else if(eval_point > 0){
                for(int k = 0; k < d; ++k){
                    mul(tmp_p, diff_bp[k], eval_point);
                    add(tmp_p, tmp_p, poly_evaluations[k][left_val]);
                    mul(product_at_u, product_at_u, tmp_p);
                }
            } else {
                for(int k = 0; k < d; ++k)
                    mul(product_at_u, product_at_u, diff_bp[k]);
            }

            add(proof.round_messages[0][u], proof.round_messages[0][u], product_at_u);
        }
    }

    state.last_round.resize(d);
    for(int k = 0; k < d; ++k)
        state.last_round[k].resize(half_size);

    for(long i = 0; i < half_size; ++i){
        long left_val  = i;
        long right_val = i + half_size;

        for(int k = 0; k < d; ++k){
            sub(diff_bp[k], poly_evaluations[k][right_val], poly_evaluations[k][left_val]);
            mul(tmp_pe, diff_bp[k], challenges[0]);
            add(state.last_round[k][i], poly_evaluations[k][left_val], tmp_pe);
        }
    }

    // ============ the rest rounds ============
    vector<Fp> diff_fp(d);
    for(int round = 1; round < log_length; ++round){
        // now current table length is 2*half_size, fold to half_size
        long cur_len = half_size;
        half_size = half_size / 2; // next size after binding

        proof.round_messages[round].resize(d);
        for(int u = 0; u < d; ++u) proof.round_messages[round][u] = 0;

        for(long i = 0; i < half_size; ++i){
            long left_val  = i;
            long right_val = i + half_size;

            for(int k = 0; k < d; ++k){
                sub(diff_fp[k], state.last_round[k][right_val],
                              state.last_round[k][left_val]);
            }

            for(int u = 0; u < d; ++u){
                Fp product_at_u(1);
                int eval_point = get_eval_point(u, d);

                if(eval_point == 0){
                    for(int k = 0; k < d; ++k)
                        mul(product_at_u, product_at_u, state.last_round[k][left_val]);
                } else if(eval_point > 0){
                    for(int k = 0; k < d; ++k){
                        mul(tmp_pe, diff_fp[k], eval_point);
                        add(tmp_pe, tmp_pe, state.last_round[k][left_val]);
                        mul(product_at_u, product_at_u, tmp_pe);
                    }
                } else {
                    for(int k = 0; k < d; ++k)
                        mul(product_at_u, product_at_u, diff_fp[k]);
                }

                add(proof.round_messages[round][u], proof.round_messages[round][u], product_at_u);
            }
        }

        // update last round in-place into first half_size entries
        for(long i = 0; i < half_size; ++i){
            long left_val  = i;
            long right_val = i + half_size;
            for(int k = 0; k < d; ++k){
                sub(diff_fp[k], state.last_round[k][right_val], state.last_round[k][left_val]);
                mul(tmp_pe, diff_fp[k], challenges[round]);
                add(state.last_round[k][i], tmp_pe, state.last_round[k][left_val]);
            }
        }
        // shrink storage (optional but cleaner)
        for(int k = 0; k < d; ++k) state.last_round[k].resize(half_size);
        (void)cur_len;
    }

    return proof;
}

Fp sumcheck_product_verifier(
    const SumcheckProof& proof,
    const vector<Fp>& challenges,
    const Bp claimed_sum
){
    int log_length = (int)proof.round_messages.size();
    assert((int)challenges.size() == log_length);
    int d = (int)proof.round_messages[0].size();

    Fp current_sum = conv<Fp>(claimed_sum);

    for(int round = 0; round < log_length; ++round){
        const vector<Fp>& round_msg = proof.round_messages[round];

        Fp s_at_0 = round_msg[0];
        Fp s_at_1;
        sub(s_at_1, current_sum, s_at_0);

        current_sum = lagrange_interpolate(s_at_0, s_at_1, round_msg, challenges[round], d);
    }

    return current_sum;
}

/***************************************************************

                When inputs are Fp (quad+lin)
                folding is (i, i+half)

****************************************************************/
SumcheckProof sumcheck_quad_prover(
    vector<vector<Fp>>& left_polys,
    vector<vector<Fp>>& right_polys,
    vector<long>& quad_coef,
    vector<vector<Fp>>& out_polys,
    vector<long>& lin_coef,
    const vector<Fp>& challenges,
    const long log_length,
    const long length
){
    assert((int)challenges.size() == log_length);
    assert(left_polys.size() == quad_coef.size());
    assert(right_polys.size() == quad_coef.size());
    assert(out_polys.size() == lin_coef.size());

    int i_size = (int)left_polys.size();
    int o_size = (int)out_polys.size();
    int num_table = 2 * i_size + o_size;

    SumcheckProof proof;
    proof.round_messages.resize(log_length);

    SumcheckProverState state;
    int d = 2;
    state.d = d;
    state.log_length = (int)log_length;

    // ============ dealing with round 1 ============
    long half_size = length / 2;
    proof.round_messages[0].resize(d);

    Fp tmp_pe;
    vector<Fp> diff(num_table);

    for(long i = 0; i < half_size; ++i){
        long left_val  = i;
        long right_val = i + half_size;

        for(int k = 0; k < i_size; ++k){
            sub(diff[k],           left_polys[k][right_val],  left_polys[k][left_val]);
            sub(diff[k + i_size],  right_polys[k][right_val], right_polys[k][left_val]);
        }
        for(int k = 0; k < o_size; ++k){
            sub(diff[k + 2 * i_size], out_polys[k][right_val], out_polys[k][left_val]);
        }

        // eval at 0
        Fp eval_at_0(0);
        for(int k = 0; k < i_size; ++k){
            mul(tmp_pe, left_polys[k][left_val], right_polys[k][left_val]);
            if(quad_coef[k] != 1) mul(tmp_pe, tmp_pe, quad_coef[k]);
            add(eval_at_0, eval_at_0, tmp_pe);
        }
        for(int k = 0; k < o_size; ++k){
            if(lin_coef[k] == 1) add(eval_at_0, eval_at_0, out_polys[k][left_val]);
            else if(lin_coef[k] == -1) sub(eval_at_0, eval_at_0, out_polys[k][left_val]);
            else{
                mul(tmp_pe, lin_coef[k], out_polys[k][left_val]);
                add(eval_at_0, eval_at_0, tmp_pe);
            }
        }
        add(proof.round_messages[0][0], proof.round_messages[0][0], eval_at_0);

        // eval at ∞  (highest degree coeff)
        Fp eval_at_inf(0);
        for(int k = 0; k < i_size; ++k){
            mul(tmp_pe, diff[k], diff[k + i_size]);
            if(quad_coef[k] != 1) mul(tmp_pe, tmp_pe, quad_coef[k]);
            add(eval_at_inf, eval_at_inf, tmp_pe);
        }
        add(proof.round_messages[0][1], proof.round_messages[0][1], eval_at_inf);
    }

    state.last_round.resize(num_table);
    for(int k = 0; k < num_table; ++k)
        state.last_round[k].resize(half_size);

    for(long i = 0; i < half_size; ++i){
        long left_val  = i;
        long right_val = i + half_size;

        for(int k = 0; k < i_size; ++k){
            sub(diff[k], left_polys[k][right_val], left_polys[k][left_val]);
            mul(tmp_pe, diff[k], challenges[0]);
            add(state.last_round[k][i], left_polys[k][left_val], tmp_pe);

            sub(diff[k + i_size], right_polys[k][right_val], right_polys[k][left_val]);
            mul(tmp_pe, diff[k + i_size], challenges[0]);
            add(state.last_round[k + i_size][i], right_polys[k][left_val], tmp_pe);
        }
        for(int k = 0; k < o_size; ++k){
            sub(diff[k + 2 * i_size], out_polys[k][right_val], out_polys[k][left_val]);
            mul(tmp_pe, diff[k + 2 * i_size], challenges[0]);
            add(state.last_round[k + 2 * i_size][i], out_polys[k][left_val], tmp_pe);
        }
    }

    // ============ the rest rounds ============
    for(int round = 1; round < log_length; ++round){
        half_size = half_size / 2;
        proof.round_messages[round].resize(d);
        proof.round_messages[round][0] = 0;
        proof.round_messages[round][1] = 0;

        for(long i = 0; i < half_size; ++i){
            long left_val  = i;
            long right_val = i + half_size;

            for(int k = 0; k < num_table; ++k){
                sub(diff[k], state.last_round[k][right_val], state.last_round[k][left_val]);
            }

            // eval at 0
            Fp eval_at_0(0);
            for(int k = 0; k < i_size; ++k){
                mul(tmp_pe, state.last_round[k][left_val], state.last_round[k + i_size][left_val]);
                if(quad_coef[k] != 1) mul(tmp_pe, tmp_pe, quad_coef[k]);
                add(eval_at_0, eval_at_0, tmp_pe);
            }
            for(int k = 0; k < o_size; ++k){
                const Fp& v = state.last_round[k + 2 * i_size][left_val];
                if(lin_coef[k] == 1) add(eval_at_0, eval_at_0, v);
                else if(lin_coef[k] == -1) sub(eval_at_0, eval_at_0, v);
                else{
                    mul(tmp_pe, lin_coef[k], v);
                    add(eval_at_0, eval_at_0, tmp_pe);
                }
            }
            add(proof.round_messages[round][0], proof.round_messages[round][0], eval_at_0);

            // eval at ∞
            Fp eval_at_inf(0);
            for(int k = 0; k < i_size; ++k){
                mul(tmp_pe, diff[k], diff[k + i_size]);
                if(quad_coef[k] != 1) mul(tmp_pe, tmp_pe, quad_coef[k]);
                add(eval_at_inf, eval_at_inf, tmp_pe);
            }
            add(proof.round_messages[round][1], proof.round_messages[round][1], eval_at_inf);
        }

        // update last round (bind)
        for(long i = 0; i < half_size; ++i){
            long left_val  = i;
            long right_val = i + half_size;
            for(int k = 0; k < num_table; ++k){
                sub(diff[k], state.last_round[k][right_val], state.last_round[k][left_val]);
                mul(tmp_pe, diff[k], challenges[round]);
                add(state.last_round[k][i], tmp_pe, state.last_round[k][left_val]);
            }
        }
        for(int k = 0; k < num_table; ++k) state.last_round[k].resize(half_size);
    }

    return proof;
}

Fp sumcheck_product_verifier(
    const SumcheckProof& proof,
    const vector<Fp>& challenges,
    const Fp claimed_sum
){
    int log_length = (int)proof.round_messages.size();
    assert((int)challenges.size() == log_length);

    Fp current_sum = claimed_sum;

    for(int round = 0; round < log_length; ++round){
        const vector<Fp>& round_msg = proof.round_messages[round];

        Fp s_at_0 = round_msg[0];
        Fp s_at_inf = round_msg[1];

        Fp s_at_1;
        sub(s_at_1, current_sum, s_at_0);

        // degree-2 optimized interpolation with points {∞,0,1}
        // s(r)= (r-1)r*s_inf + (1-r)*s0 + r*s1
        Fp lag_all = (challenges[round] - 1) * challenges[round];
        mul(current_sum, lag_all, s_at_inf);
        current_sum += (Fp(1) - challenges[round]) * s_at_0;
        current_sum += challenges[round] * s_at_1;
    }

    return current_sum;
}

/***************************************************************
   MLE evaluation
   fold (j, h+j) 
****************************************************************/
Fp multilinear_eval_fp(const std::vector<Fp>& evals,
                        const std::vector<Fp>& pt) {
    int ell = (int)pt.size();
    assert((int)evals.size() == (1 << ell));
    std::vector<Fp> buf = evals;

    for (int i = 0; i < ell; i++) {
        int h = (int)buf.size() / 2;
        for (int j = 0; j < h; j++) {
            buf[j] = buf[j] + (buf[h + j] - buf[j]) * pt[i];
        }
        buf.resize(h);
    }
    return buf[0];
}

/***************************************************************
   Tests
****************************************************************/
void run_test_sumcheck(int ell, int n_quad, int n_lin, int ext_deg, long seed = 0L) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", n_quad=" << n_quad << ", n_lin=" << n_lin
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<vector<Fp>> left_polys(n_quad), right_polys(n_quad);
    vector<long> quad_coef(n_quad);
    Fp claimed_sum(0);

    for (int j = 0; j < n_quad; j++) {
        quad_coef[j] = j + 1;
        left_polys[j].resize(N);
        right_polys[j].resize(N);
        for (int x = 0; x < N; x++) {
            left_polys[j][x] = random_zz_pE();
            right_polys[j][x] = random_zz_pE();
            claimed_sum += quad_coef[j] * left_polys[j][x] * right_polys[j][x];
        }
    }

    vector<vector<Fp>> out_polys(n_lin);
    vector<long> lin_coef(n_lin);
    for (int j = 0; j < n_lin; j++) {
        lin_coef[j] = j + 5;
        out_polys[j].resize(N);
        for (int x = 0; x < N; x++) {
            out_polys[j][x] = random_zz_pE();
            claimed_sum += lin_coef[j] * out_polys[j][x];
        }
    }

    vector<Fp> challenges(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_zz_pE();
    }

    time_mark(prover_0);
    auto proof = sumcheck_quad_prover(left_polys, right_polys, quad_coef,
                                     out_polys, lin_coef,
                                     challenges, ell, N);
    time_mark(prover_1);
    cout << "prover time: " << time_diff(prover_0, prover_1) << " s\n";

    time_mark(verifier_0);
    auto vproof = sumcheck_product_verifier(proof, challenges, claimed_sum);
    time_mark(verifier_1);
    cout << "verifier time: " << time_diff(verifier_0, verifier_1) << " s\n";

    cout << "proof size: " << proof.length(ext_deg) * sizeof(long)/1024.0 << " KB\n";

    Fp final_evals(0);
    for(int j = 0; j < n_quad; ++j){
        Fp l = multilinear_eval_fp(left_polys[j], challenges);
        Fp r = multilinear_eval_fp(right_polys[j], challenges);
        final_evals += quad_coef[j] * l * r;
    }
    for(int j = 0; j < n_lin; ++j){
        Fp o = multilinear_eval_fp(out_polys[j], challenges);
        final_evals += lin_coef[j] * o;
    }

    bool pass = (final_evals == vproof);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}
