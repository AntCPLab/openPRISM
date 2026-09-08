#pragma once

#include "emp-tool/emp-tool.h"
#include "seal/seal.h"
#include "zk_sumcheck.h"
#include <chrono>
#include <numeric>
#include <cassert>

using namespace std;
using namespace emp;
using namespace NTL;
using namespace seal;

#define time_mark(x) auto x = chrono::high_resolution_clock::now()
#define time_diff(start, end) (chrono::duration_cast<chrono::duration<double>>(end - start).count())

/***************************************************************

          		    VOLE-based ZK FHE PIOP

****************************************************************/

class ZK_FHE_PIOP{ public:

    // FHE parameter
	int scheme_id; // 0 for CKKS, 1 for BGV
	long N;
	long logN;
	int NumFields;
	vector<long> Fields; // For CKKS : Fields[0] would be the scaling field, Field[1,...,NumFields-1] would be the modolus field 
					// For BGV: Fields[0] would be the scaling field, Field[1,...,NumFields-2] would be the modolus field of ciphertext, Field[NumFields-1] would be the modulus field of plain_modulus
	vector<long> omega; 
	vector<int> Fields_bitcount;

    vector<uint64_t> bit_reverse_table;
	vec_vec_zz_p inverse_field; // inverse_field[i][j]: Fields[i]^{-1} mod Fields[j] if i != j, 0 if i == j

    // security parameter
	int csp = 128;
	int ssp = 40;
	
	// extension fields via NTL library
	vector<zz_pX> f;
	vector<zz_pContext> pc;
	vector<zz_pEContext> pec;
    int CurPos; // record the current index of pc/pec
	vector<int> ExtDegree;

	vector<int> num_polys_to_be_committed;
	vector<int> num_polys_to_be_committed_prep;
	vector<vector<int>> mfpcs_info;

    // challenge
    vector<vector<Fp>> eq_challenge;
    vector<vector<Fp>> challenge;
    vector<vector<Fp>> challenge_point;
    vector<Fp> eq_at_challenge;

	// vole
	vector<Fp> Delta;
	vector<VolePoolExt> volepool;

    // sumcheck piop
	vector<shared_ptr<EqPolyPrecomputation>> precomp;
    vector<SumCheckProductWithEqProver> mult_prover;
	vector<SumCheckProductWithEqExtProver> mult_ext_prover;

	// preprocessing for NTT proof
	vector<vector<Bp>> NTTpoints; // omega^1, omega^3, ..., omega^{2N-1}
	vector<Bp> HelperPoint; // omega^{2N-4}
	vector<vector<Bp>> PreLagCoe; // Precomputed part of Lagrangian coefficients
	vector<vector<Fp>> PreLagCoe_fp;
	vector<vector<Bp>> sqr_omega; // omega, omega^2, omega^4, ..., omega^N
	bool flag_ntt = false;
	
    vector<vector<Fp>> batched_NTT_nttform;
	vector<vector<Fp>> batched_NTT_coeform;

	// permutation 
	vector<vector<long>> permutation_table;
	vector<bool> permutation_flag;
	
	// Efficiency metrics
	double prover_time = 0;
	double verifier_time = 0;
	double prep_time = 0;
	long proofs_bytes = 0;

    ZK_FHE_PIOP(int n, int num_fields, long * primefields, long* _omega, int * degree, int id = 0){
		N = n;
		NumFields = num_fields;
		scheme_id = id;

		bit_reverse_table.resize(N);
		compute_bit_reversed_table(N);

		logN = (int)(log2(n));
		Fields.resize(NumFields);
		Fields_bitcount.resize(NumFields);
		omega.resize(NumFields);
		ExtDegree.resize(NumFields);
		inverse_field.SetLength(NumFields);
        num_polys_to_be_committed.resize(NumFields, 0);
		num_polys_to_be_committed_prep.resize(NumFields, 0);
		NTTpoints.resize(NumFields);
		PreLagCoe.resize(NumFields);
		PreLagCoe_fp.resize(NumFields);
		HelperPoint.resize(NumFields);
		sqr_omega.resize(NumFields);
		batched_NTT_nttform.resize(NumFields);
		batched_NTT_coeform.resize(NumFields);
		f.resize(NumFields);

		permutation_flag.resize(N);
		permutation_table.resize(N);
		for(int i=0; i < NumFields; i++){
			// assign Field, ExtDegree, and omega
			Fields[i] = primefields[i];
			ExtDegree[i] = degree[i];
			omega[i] = _omega[i];	
			Fields_bitcount[i] = int(log2(Fields[i]))+1;

			// assign the modulus to fields and extension fields
			auto pc_cur = zz_pContext(Fields[i]);
			pc.emplace_back(pc_cur);
			pc[i].restore();
			BuildIrred(f[i], ExtDegree[i]);
			auto pec_cur = zz_pEContext(f[i]);
			pec.emplace_back(pec_cur);
            pec[i].restore();
			CurPos = i;

			NTTpoints[i].resize(N);
			PreLagCoe[i].resize(N);
			PreLagCoe_fp[i].resize(N);
			sqr_omega[i].resize(logN+1);
			conv(NTTpoints[i][0], omega[i]);

			batched_NTT_nttform[i].resize(N);
			batched_NTT_coeform[i].resize(N);
		}

		// assign inverse_field
		for(int i = 0; i < NumFields; ++i){
			inverse_field[i].SetLength(NumFields);
			uint64_t field_to_inverse = static_cast<uint64_t>(Fields[i]);
			uint64_t field_to_mod, result;
			for(int j = 0; j < NumFields; ++j){
				SwitchMod(j);
				if(i == j){
					inverse_field[i][j] = 0;
				}
				else{
					field_to_mod = static_cast<uint64_t>(Fields[j]);
					if(seal::util::try_invert_uint_mod(field_to_inverse, field_to_mod, result)){
						conv(inverse_field[i][j], result);
					}
					else{
						cout << "Invalid RNS bases!\n";
					}
				}

			}
		}

        challenge_gen();
	}

	~ZK_FHE_PIOP(){

	}

	void ttp_init_vole(vector<long>& num, uint64_t seed=12345) {
		time_mark(prep_t0);
        assert(num.size() == NumFields);
		SetSeed(to_ZZ(seed));

        // Delta random in Fp
		Delta.resize(NumFields);
		volepool.resize(NumFields);
		for(int i = 0; i < NumFields; ++i){
			SwitchMod(i);

			Delta[i] = random_zz_pE();
			volepool[i] = random_vole_ext(num[i], Delta[i]);
		}
		time_mark(prep_t1);
		prep_time += time_diff(prep_t0, prep_t1);
    }

	/***************************************************************

          					NTT PIOP

	****************************************************************/

	void preprocessing_ntt(){
		if(!flag_ntt){
			for(int i = 0; i < NumFields; i++){
				// switch to the modulus qi
				SwitchMod(i);

				// generate the preprocessing values for EQT of NTT operations
				if(scheme_id == 1 and i == NumFields - 1){ // in BGV, EQT for NTT over plain modulus is not needed
					continue;
				} 
				
				Bp omegasqr;
				sqr(omegasqr, NTTpoints[i][0]);
				for(int j = 1; j < N; ++j){
					mul(NTTpoints[i][j], NTTpoints[i][j-1], omegasqr);
				}
				mul(HelperPoint[i], NTTpoints[i][0], NTTpoints[i][N-3]); // compute omega^{2N-4}

				sqr_omega[i][0] = NTTpoints[i][0];
				sqr_omega[i][1] = omegasqr;
				for(int j = 2; j <= logN; ++j){
					sqr(sqr_omega[i][j], sqr_omega[i][j - 1]);
				}
				
				// compute PreLagCoe[i][0]
				Bp temp;
				for(int j = 1; j < N; ++j){
					if (j == 1){
						sub(PreLagCoe[i][0], NTTpoints[i][0], NTTpoints[i][j]);
					}
					else{
						sub(temp, NTTpoints[i][0], NTTpoints[i][j]);
						mul(PreLagCoe[i][0], PreLagCoe[i][0], temp);
					}
				}
				// compute PreLagCoe[i][1],...,PreLagCoe[i][N-1] by the following equation:
				// For j \in {1,2,...,N-1}: LagCoe[i][j] = (omega^{2j+1} - omega^1)* omega^{2N-4} * LagCoe[i][j-1] * (omega^{2j-1} - omega^{2N-1})^{-1}
				for(int j = 1; j < N; ++j){
					sub(temp, NTTpoints[i][j], NTTpoints[i][0]);
					mul(temp, temp, HelperPoint[i]);
					mul(PreLagCoe[i][j], temp, PreLagCoe[i][j-1]);
					sub(temp, NTTpoints[i][j-1], NTTpoints[i][N-1]);
					inv(temp, temp);
					mul(PreLagCoe[i][j], PreLagCoe[i][j], temp);
				}

				// permute PreLagCoe in the bit reversed order
				vector<Bp> oldprelagcoe = PreLagCoe[i];
				for(int j = 0; j < N; ++j){
					int index = bit_reverse_table[j];
					PreLagCoe[i][index] = oldprelagcoe[j];
				}

				for(int j = 0; j < N; ++j){
					inv(PreLagCoe[i][j], PreLagCoe[i][j]);
					PreLagCoe_fp[i][j] = conv<Fp>(PreLagCoe[i][j]);
				}

				num_polys_to_be_committed_prep[i]++;
			}

			flag_ntt = true;
		}
	}

	struct ZKNTTProof{
        vector<ZKSumcheckProof> mult_proof;
		vector<ZKSumcheckProof> sumcheck_proof;

		long length(int num_fields, int* deg_ext, int scheme_id_){
			long res = 0;
			for(int i = 0; i < num_fields; ++i){
				if(scheme_id_ == 1 && i == num_fields - 1) continue;
				int deg = deg_ext[i];
				
				res += mult_proof[i].length(deg);
				res += sumcheck_proof[i].length(deg);
			}
			return res;
		}
    };

	ZKNTTProof NTTPIOP_online_prover(vector<unsigned char>&prg_seed){
		SetSeed(prg_seed.data(), prg_seed.size());

		vector<Fp> f_coe(N); // f_coe[i] = s^{i-1}
		vector<Fp> f_ntt(N); // f_ntt[i] = L/(PreLagCoe[i](s-x_i)), L=\prod_i (s - x_i)

		ZKNTTProof proof;
		proof.mult_proof.resize(NumFields);
		proof.sumcheck_proof.resize(NumFields);
		for(int i = 0; i < NumFields; ++i){
			// switch to the modulus qi
			SwitchMod(i);

			if(scheme_id == 1 and i == NumFields - 1){ // in BGV, EQT for NTT over plain modulus is not needed
				continue;
			} 

			// obtain the challenge point
			Fp s = random_zz_pE();

			// compute c_1(b) = s^j (monomial MLE)
			// c_1[j] = s^j for j = 0, ..., N-1
			vector<Fp> c_1(N);
			c_1[0] = 1;
			for(int j = 1; j < N; ++j){
				mul(c_1[j], c_1[j - 1], s);
			}

			// compute d(b) = s - x_j (stored in bit reversed order)
			// d[j] = s - x_j
			vector<Fp> d(N);
			for(int j = 0; j < N; ++j){
				int index = bit_reverse_table[j];
				sub(d[index], s, NTTpoints[i][j]);
			}

			// compute c_2[j] = (s^N+1) / (s - x_j) * PreLagCoe[i][j]
			Fp L_all = c_1[N-1] * s + 1; // L_all = s^N + 1
			vector<Fp> c_2(N);
			for(int j = 0; j < N; ++j){
				div(c_2[j], L_all, d[j]);
				mul(c_2[j], c_2[j], PreLagCoe[i][j]);
			}

			// proving c_2 is correctly computed by
			// performing a ZeroCheck on c_2 * d - L_all * PreLag[i] = 0, 
			vector<QuadTermExt> quad_terms(1);
            quad_terms[0].coeff = 1;
            quad_terms[0].left_evals = c_2;
            quad_terms[0].right_evals = d;
            vector<LinTermExtFp> lin_terms_fp(1);
			lin_terms_fp[0].coeff = -L_all;  // -(s^N+1), Fp type
			lin_terms_fp[0].evals = PreLagCoe_fp[i];  // e(b)
			proof.mult_proof[i] = zksumcheck_with_eq_prover(quad_terms, lin_terms_fp, challenge[i], mult_ext_prover[i], Fp(0), Fp(0), volepool[i], logN, N);


			// proving \sum (c_1 * batchedNTT_coe - c_2 * batchedNTT_ntt) = 0
			vector<vector<Fp>> left_polys = {c_1, c_2}, right_polys = {batched_NTT_coeform[i], batched_NTT_nttform[i]}, out_polys;
			vector<long> quad_coef = {1, -1}, lin_coef;
			proof.sumcheck_proof[i] = zksumcheck_quad_prover(left_polys, right_polys, quad_coef, out_polys, lin_coef, challenge[i], Fp(0), volepool[i], logN, N);

			num_polys_to_be_committed[i] += 3; // c_2, batched_NTT_coeform, batched_NTT_nttform
		}

		return proof;
	}

	vector<vector<Fp>> NTTPIOP_online_verifier(ZKNTTProof& proof, vector<unsigned char>&prg_seed){
        vector<vector<Fp>> res(NumFields);
		SetSeed(prg_seed.data(), prg_seed.size());
        for(int i = 0; i < NumFields; ++i){
			// switch to the modulus qi
			SwitchMod(i);

			if(scheme_id == 1 and i == NumFields - 1){ // in BGV, EQT for NTT over plain modulus is not needed
				continue;
			} 

			// obtain the challenge point
			Fp s = random_zz_pE();
			res[i].resize(4);

			// compute s^N in O(log N) time
			vector<Fp> s_pow(logN + 1);
			s_pow[0] = s;
			for(int j = 1; j <= logN; ++j){
				sqr(s_pow[j], s_pow[j - 1]);
			}
			Fp L_all = s_pow[logN] + 1; // s^N + 1
            
			// verify c2 is correctly computed
			res[i][0] = zksumcheck_with_eq_verifier(proof.mult_proof[i], zz_pE(0), volepool[i], challenge[i]);

			// verify \sum (c1 * batchedNTT_coe - c2 * batchedNTT_ntt) = 0
			res[i][1] = zksumcheck_product_verifier(proof.sumcheck_proof[i], challenge[i], zz_pE(0), volepool[i]);

			Fp c_1_eval = Fp(1);
			for(int j = 0; j < logN; ++j){
				Fp s_2j = s_pow[logN - 1 - j];  // s^{2^{logN-1-j}} = s^{N/2^{j+1}}
				
				c_1_eval *= (Fp(1) - challenge[i][j]) + challenge[i][j] * s_pow[logN - 1 - j];
			}
			res[i][2] = c_1_eval;

			// compute d(r) = s - x_{nat(r)} 
			// MLE: x(r) = ω * \prod_{k=0}^{logN-1} (1 + r_k * (ω^{2^{k+1}} - 1))
			Fp x_eval = Fp(1);
			for(int k = 0; k < logN; ++k){
				Fp term = (Fp(1) - challenge[i][k]) + challenge[i][k] * sqr_omega[i][k + 1];
				x_eval *= term;
			}
			x_eval *= sqr_omega[i][0];  // sqr_omega[i][0] = ω
			Fp d_eval = s - x_eval;
			res[i][3] = d_eval;
        }

        return res;
    }

	void NTT_proof(){
		time_mark(prep_t0);
		preprocessing_ntt();
		time_mark(prep_t1);
		prep_time += time_diff(prep_t0, prep_t1);

		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = NTTPIOP_online_prover(prg_seed);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		long proof_length = proof.length(NumFields, ExtDegree.data(), scheme_id);
		proofs_bytes += proof_length * sizeof(uint64_t);

		time_mark(verifier_t0);
		auto vproof = NTTPIOP_online_verifier(proof, prg_seed);
		time_mark(verifier_t1);
		verifier_time += time_diff(verifier_t0, verifier_t1);

		// // the following codes are for debug
		// SetSeed(prg_seed.data(), prg_seed.size());
		// for(int i = 0; i < NumFields; ++i){
		// 	// switch to the modulus qi
		// 	SwitchMod(i);

		// 	if(scheme_id == 1 and i == NumFields - 1){ // in BGV, EQT for NTT over plain modulus is not needed
		// 		continue;
		// 	} 

		// 	// verify f_ntt_part * g - L_all = 0
		// 	Fp s = random_zz_pE();

		// 	//compute d(b) = s - x_j
		// 	vector<Fp> d(N);
		// 	for(int j = 0; j < N; ++j){
		// 		int index = bit_reverse_table[j];
		// 		sub(d[index], s, NTTpoints[i][j]);
		// 	}

		// 	zz_pE d_eval = multilinear_eval_fp(d, challenge[i]);
		// 	if(d_eval != vproof[i][3]) cout << "d computation is wrong\n";
			
		// 	// compute c_2(b) = (s^N+1) / d(b) * e(b)
		// 	// where e(b) = PreLagCoe[i][j]
		// 	Fp L_all = power(s, N) + 1;
		// 	vector<Fp> c_2(N);
		// 	for(int j = 0; j < N; ++j){
		// 		Fp tmp;
		// 		div(tmp, L_all, d[j]);
		// 		mul(c_2[j], tmp, PreLagCoe[i][j]); // c_2 = (s^N+1)/d(b) * e(b)
		// 	}

		// 	// Verify SumCheck: c_1 * f - c_2 * g = 0
		// 	// where f = batched_NTT_nttform, g = batched_NTT_coeform
		// 	vector<Fp> c_1(N);
		// 	c_1[0] = 1;
		// 	for(int j = 1; j < N; ++j){
		// 		mul(c_1[j], c_1[j - 1], s);
		// 	}
		// 	zz_pE c_2_eval = multilinear_eval_fp(c_2, challenge[i]);
		// 	zz_pE c_1_eval = multilinear_eval_fp(c_1, challenge[i]);
		// 	zz_pE batched_coe_eval = multilinear_eval_fp(batched_NTT_coeform[i], challenge[i]);
		// 	zz_pE batched_ntt_eval = multilinear_eval_fp(batched_NTT_nttform[i], challenge[i]);

		// 	if(c_1_eval != vproof[i][2]) cout << "c_1 computation is wrong\n";

		// 	if((batched_coe_eval * vproof[i][2] - batched_ntt_eval * c_2_eval) * Delta[i] + proof.sumcheck_proof[i].tag_of_eval != vproof[i][1])
		// 		cout << "WRONG: ZK SumCheck fails\n";

		// 	// Verify ZeroCheck
		// 	zz_pE prelagcoe_eval = multilinear_eval_fp(PreLagCoe_fp[i], challenge[i]);
		// 	if(eq_at_challenge[i] * (vproof[i][3] * c_2_eval - L_all * prelagcoe_eval) * Delta[i] + proof.mult_proof[i].tag_of_eval != vproof[i][0])
		// 		cout << "WRONG: ZeroCheck fails\n";
		// }
	}

    /***************************************************************

          			For Ciphertext Multiplication
                        (both CKKS and BGV)

	****************************************************************/
    struct ZKCipherMultProof{
        vector<vector<ZKSumcheckProof>> proof;

        long length(int m, int* deg_ext){
            long res = 0;
            for(int i = 0; i < m; ++i){
                int pos = i + 1;
                int deg = deg_ext[pos];
                res += proof[i].size() * proof[i][0].length(deg);
            }
            return res;
        }
    };

    ZKCipherMultProof ciphertext_mult_prover(int m, vector<vector<Bp>>& x0, vector<vector<Bp>>& x1, vector<vector<Bp>>& y0, vector<vector<Bp>>& y1, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2){
		d0.resize(m);
		d1.resize(m);
		d2.resize(m);

        ZKCipherMultProof res;
        res.proof.resize(m);

		vector<Bp> tmp_vec_p(N);
		for(int i = 0; i < m; ++i){
			// compute the results
			int pos = i + 1;
			SwitchMod(pos);
			d0[i].resize(N);
			d1[i].resize(N);
			d2[i].resize(N);
			multiply_vec(pos, x0[i], y0[i], d0[i], N);
			multiply_vec(pos, x1[i], y1[i], d2[i], N);
			multiply_vec(pos, x0[i], y1[i], d1[i], N);
			multiply_vec(pos, x1[i], y0[i], tmp_vec_p, N);
			for(int j = 0; j < N; ++j){
				add(d1[i][j], d1[i][j], tmp_vec_p[j]);
			}

			// prove the computation
            res.proof[i].resize(3);
            // prove x0[i] * y0[i] = d0[i]
            vector<QuadTerm> quad_terms(1);
            quad_terms[0].coeff = 1;
            quad_terms[0].left_evals = x0[i];
            quad_terms[0].right_evals = y0[i];
            vector<LinTerm> lin_terms(1);
            lin_terms[0].coeff = -1;
            lin_terms[0].evals = d0[i];
            res.proof[i][0] = zksumcheck_with_eq_prover(quad_terms, lin_terms, challenge[pos], mult_prover[pos], Fp(0), Fp(0), volepool[pos], logN, N);
			
            // prove x1[i] * y1[i] = d2[i]
            quad_terms[0].left_evals = x1[i];
            quad_terms[0].right_evals = y1[i];
            lin_terms[0].evals = d2[i];
            res.proof[i][1] = zksumcheck_with_eq_prover(quad_terms, lin_terms, challenge[pos], mult_prover[pos], Fp(0), Fp(0), volepool[pos], logN, N);
			
            // prove x0[i] * y1[i] + x1[i] * y0[i] = d1[i]
            quad_terms[0].left_evals = x0[i];
            QuadTerm qt_tmp;
            qt_tmp.coeff = 1;
            qt_tmp.left_evals = x1[i];
            qt_tmp.right_evals = y0[i];
            quad_terms.emplace_back(qt_tmp);
            lin_terms[0].evals = d1[i];
            res.proof[i][2] = zksumcheck_with_eq_prover(quad_terms, lin_terms, challenge[pos], mult_prover[pos], Fp(0), Fp(0), volepool[pos], logN, N);
            num_polys_to_be_committed[pos] += 4; // x0, x1, y0, y1 (input)
		}

        return res;
	}

    vector<vector<Fp>> ciphertext_mult_verifier(int m, ZKCipherMultProof& proof){
        vector<vector<Fp>> res(m);

        for(int i = 0; i < m; ++i){
			int pos = i + 1;
			SwitchMod(pos);

            res[i].resize(3);

            for(int j = 0; j < 3; ++j){
                res[i][j] = zksumcheck_with_eq_verifier(proof.proof[i][j], Fp(0), volepool[pos], challenge[pos]);
            }
        }

        return res;
    }

    void ciphertext_mult(int m, vector<vector<Bp>>& x0, vector<vector<Bp>>& x1, vector<vector<Bp>>& y0, vector<vector<Bp>>& y1, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2){
        time_mark(prover_t0);
        auto proof = ciphertext_mult_prover(m, x0, x1, y0, y1, d0, d1, d2);
        time_mark(prover_t1);
        prover_time += time_diff(prover_t0, prover_t1);
        long proof_length = proof.length(m, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
        
        time_mark(verifier_t0);
        auto vproof = ciphertext_mult_verifier(m, proof);
        time_mark(verifier_t1);
        verifier_time += time_diff(verifier_t0, verifier_t1);

        // the following codes are for debug
        for(int i = 0; i < m; ++i){
            int pos = i + 1;
			SwitchMod(pos);
            
            // compute x0, y0, d0
            zz_pE x0_val = multilinear_eval_bp(x0[i], challenge[pos]);
            zz_pE y0_val = multilinear_eval_bp(y0[i], challenge[pos]);
            zz_pE d0_val = multilinear_eval_bp(d0[i], challenge[pos]);

            // check if eq * (x0_val * y0_val - d0_val) = vproof[i][0]
            zz_pE g_r = eq_at_challenge[pos] * (x0_val * y0_val - d0_val);
            if(g_r *Delta[pos] + proof.proof[i][0].tag_of_eval != vproof[i][0]){
                cout << "x0[i] * y0[i] != d0[i] for i = " << i << endl; 
            }

            // compute x1, y1, d2
            zz_pE x1_val = multilinear_eval_bp(x1[i], challenge[pos]);
            zz_pE y1_val = multilinear_eval_bp(y1[i], challenge[pos]);
            zz_pE d2_val = multilinear_eval_bp(d2[i], challenge[pos]);

            // check if eq * (x1_val * y1_val - d2_val) = vproof[i][1]
            g_r = eq_at_challenge[pos] * (x1_val * y1_val - d2_val);
            if(g_r*Delta[pos] + proof.proof[i][1].tag_of_eval != vproof[i][1]){
                cout << "x1[i] * y1[i] != d2[i] for i = " << i << endl; 
            }

            zz_pE d1_val = multilinear_eval_bp(d1[i], challenge[pos]);
            // check if eq * (x0_val * y1_val + x1_val * y0_val - d1_val) = vproof[i][2]
            g_r = eq_at_challenge[pos] * (x0_val * y1_val + x1_val * y0_val - d1_val);
            if(g_r *Delta[pos] + proof.proof[i][2].tag_of_eval != vproof[i][2]){
                cout << "x0[i] * y1[i] + x1[i] * y0[i] != d2[i] for i = " << i << endl; 
            }
            
        }
       
    }

	/***************************************************************

          			mult_with_plain, add_inline, ...
                        (both CKKS and BGV)

	****************************************************************/
	ZKCipherMultProof ciphertext_mult_with_plain_prover(int m, vector<vector<Bp>>& x0, vector<vector<Bp>>& x1, vector<vector<Bp>> a, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1){
		ZKCipherMultProof res;
		res.proof.resize(m);

		z0.resize(m);
		z1.resize(m);
		for(int i = 0; i < m; ++i){
			int pos = i+1;
			SwitchMod(pos);

			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				mul(z0[i][j], x0[i][j], a[i][j]);
				mul(z1[i][j], x1[i][j], a[i][j]);
			}

			// prove the computation
            res.proof[i].resize(2);
            // prove x0[i] * a[i] = z0[i]
            vector<QuadTerm> quad_terms(1);
            quad_terms[0].coeff = 1;
            quad_terms[0].left_evals = x0[i];
            quad_terms[0].right_evals = a[i];
            vector<LinTerm> lin_terms(1);
            lin_terms[0].coeff = -1;
            lin_terms[0].evals = z0[i];
            res.proof[i][0] = zksumcheck_with_eq_prover(quad_terms, lin_terms, challenge[pos], mult_prover[pos], Fp(0), Fp(0), volepool[pos], logN, N);

			// prove x1[i] * a[i] = z1[i]
			quad_terms[0].left_evals = x1[i];
			lin_terms[0].evals = z1[i];
			res.proof[i][1] = zksumcheck_with_eq_prover(quad_terms, lin_terms, challenge[pos], mult_prover[pos], Fp(0), Fp(0), volepool[pos], logN, N);
			
			num_polys_to_be_committed[pos] += 3; // x0[i], x1[i], a[i]
		}

		return res;
	}

	vector<vector<Fp>> ciphertext_mult_with_plain_verifier(int m, ZKCipherMultProof& proof){
        vector<vector<Fp>> res(m);

        for(int i = 0; i < m; ++i){
			int pos = i + 1;
			SwitchMod(pos);

            res[i].resize(2);

            for(int j = 0; j < 2; ++j){
                res[i][j] = zksumcheck_with_eq_verifier(proof.proof[i][j], Fp(0), volepool[pos], challenge[pos]);
            }
        }

        return res;
    }

	void ciphertext_mult_with_plain(int m, vector<vector<Bp>>& x0, vector<vector<Bp>>& x1, vector<vector<Bp>> a, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1){
		time_mark(prover_t0);
        auto proof = ciphertext_mult_with_plain_prover(m, x0, x1, a, z0, z1);
        time_mark(prover_t1);
        prover_time += time_diff(prover_t0, prover_t1);
        long proof_length = proof.length(m, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
        
        time_mark(verifier_t0);
        auto vproof = ciphertext_mult_with_plain_verifier(m, proof);
        time_mark(verifier_t1);
        verifier_time += time_diff(verifier_t0, verifier_t1);

        // // the following codes are for debug
        // for(int i = 0; i < m; ++i){
        //     int pos = i + 1;
		// 	SwitchMod(pos);
            
        //     zz_pE x0_val = multilinear_eval_bp(x0[i], challenge[pos]);
        //     zz_pE x1_val = multilinear_eval_bp(x1[i], challenge[pos]);
		// 	zz_pE z0_val = multilinear_eval_bp(z0[i], challenge[pos]);
        //     zz_pE z1_val = multilinear_eval_bp(z1[i], challenge[pos]);
        //     zz_pE a_val = multilinear_eval_bp(a[i], challenge[pos]);

        //     // check if eq * (x0_val * a_val - z0_val) = vproof[i][0]
        //     zz_pE g_r = eq_at_challenge[pos] * (x0_val * a_val - z0_val);
        //     if(g_r != vproof[i][0]){
        //         cout << "x0[i] * a[i] != z0[i] for i = " << i << endl; 
        //     }

        //     // check if eq * (x1_val * a_val - z1_val) = vproof[i][1]
        //     g_r = eq_at_challenge[pos] * (x1_val * a_val - z1_val);
        //     if(g_r != vproof[i][1]){
        //         cout << "x1[i] * a[i] != z1[i] for i = " << i << endl; 
        //     }
            
        // }
	}

	void ciphertext_add(int numfields, vector<vector<Bp>>& a0, vector<vector<Bp>>& a1, vector<vector<Bp>>& b0, vector<vector<Bp>>& b1, 
								vector<vector<Bp>>& z0, vector<vector<Bp>>& z1){
		time_mark(prover_t0);
		z0.resize(numfields);
		z1.resize(numfields);
		for(int i = 0; i < numfields; ++i){
			int pos = i+1;
			SwitchMod(pos);
	
			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				add(z0[i][j], a0[i][j], b0[i][j]);
				add(z1[i][j], a1[i][j], b1[i][j]);
			}
		}
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);
	}


	void ciphertext_add_inline(int numfields, vector<vector<Bp>>& res0, vector<vector<Bp>>& res1,   
								vector<vector<Bp>> to_add0, vector<vector<Bp>> to_add1){
		time_mark(prover_t0);
		for(int i = 0; i < numfields; ++i){
			int pos = i+1;
			SwitchMod(pos);
	
			for(int j = 0; j < N; ++j){
				add(res0[i][j], res0[i][j], to_add0[i][j]);
				add(res1[i][j], res1[i][j], to_add1[i][j]);
			}
		}
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);
	}

	void CKKS_add_plain_inline(int numfields, vector<vector<Bp>>& res0, vector<vector<Bp>>& res1, vector<vector<Bp>>& a){
		time_mark(prover_t0);
		for(int i = 0; i < numfields; ++i){
			int pos = i+1;
			SwitchMod(pos);
	
			for(int j = 0; j < N; ++j){
				add(res0[i][j], a[i][j], res0[i][j]);
			}
		}
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);
	}

	// in BGV, the plain is not in NTT form
	void BGV_add_plain_inline(int numfields, vector<vector<Bp>>& res0, vector<vector<Bp>>& res1, Plaintext& plain, uint64_t correction_factor,Evaluator& eval, parms_id_type& parmid){
		
		// step1: plain_copy = plain * correction_factor and transform plain_copy into NTT form
		// step1 does not need to be proven
		Plaintext plain_copy = plain;
		auto data1 = plain_copy.data();
		auto data0 = plain.data();
		zz_p temp;
		SwitchMod(NumFields-1);
		for(int i = 0; i < plain.coeff_count(); ++i){
			temp = data0[i];
			mul(temp, temp, correction_factor);
			data1[i] = temp.LoopHole();
		}
        //seal::util::multiply_poly_scalar_coeffmod(plain.data(), plain.coeff_count(), correction_factor, parms.plain_modulus(), plain_copy.data());
		eval.transform_to_ntt_inplace(plain_copy, parmid);
		auto a_data = plain_copy.data();
		vector<vector<Bp>> a;
		process_input(numfields, a_data, a);
		
		time_mark(prover_t0);
		for(int i = 0; i < numfields; ++i){
			int pos = i+1;
			SwitchMod(pos);
	
			for(int j = 0; j < N; ++j){
				add(res0[i][j], a[i][j], res0[i][j]);
			}
		}
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);
	}

    /***************************************************************

          			        For CKKS

	****************************************************************/
    // CKKS modswitch
    void CKKS_MS_prover(vector<int>& field, int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms){
		// compute the results
		auto& context_data = * context.get_context_data(parms.parms_id());
		// step1: last0_coe = INTT(last0), last1_coe = INTT(last1), where last0, last1 are the last rows of c0,c1
		int fieldindex_to_remove = field[m-1];
		SwitchMod(fieldindex_to_remove);
		vector<uint64_t> temp0_for_ntt(N), temp1_for_ntt(N);
		for(int i = 0; i < N; ++i){
			conv(temp0_for_ntt[i], c0[m-1][i]); 
			conv(temp1_for_ntt[i], c1[m-1][i]); 
		}
		int fieldindex_original = (fieldindex_to_remove == 0) ? NumFields-1 : fieldindex_to_remove-1;
		auto& ntt_tables = context_data.small_ntt_tables()[fieldindex_original];
		auto temp0_iter = seal::util::iter(temp0_for_ntt.data());
		auto temp1_iter = seal::util::iter(temp1_for_ntt.data());
		seal::util::inverse_ntt_negacyclic_harvey(temp0_iter, ntt_tables);
		seal::util::inverse_ntt_negacyclic_harvey(temp1_iter, ntt_tables);
		vector<Bp> last0_coe(N), last1_coe(N);
		for(int i = 0; i < N; ++i){
			conv(last0_coe[i], temp0_for_ntt[i]);
			conv(last1_coe[i], temp1_for_ntt[i]);
		}
		Fp tmp_fp;
		SetSeed(prg_seed.data(), prg_seed.size());
		vector<Fp> random_coef(2);
		for(int i = 0; i < 2; ++i){
			random(random_coef[i]);
		}
		// proof of step 1 will be defered in ZK_NTT_prove
		for(int i = 0; i < N; ++i){
			mul(tmp_fp, c0[m-1][i], random_coef[0]);
			add(batched_NTT_nttform[fieldindex_to_remove][i], batched_NTT_nttform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, last0_coe[i], random_coef[0]);
			add(batched_NTT_coeform[fieldindex_to_remove][i], batched_NTT_coeform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, c1[m-1][i], random_coef[1]);
			add(batched_NTT_nttform[fieldindex_to_remove][i], batched_NTT_nttform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, last1_coe[i], random_coef[1]);
			add(batched_NTT_coeform[fieldindex_to_remove][i], batched_NTT_coeform[fieldindex_to_remove][i], tmp_fp);
		}
		// last0_coe, last1_coe is later committed in mfpcs

		// step2: add (Fields[i_{m-1}]-1)/2 to last0_coe, last1_coe
		long half = Fields[fieldindex_to_remove] >> 1;
		vector<Bp> last0_coe_new(N), last1_coe_new(N);
		for(int i = 0; i < N; ++i){
			add(last0_coe_new[i], last0_coe[i], half);
			add(last1_coe_new[i], last1_coe[i], half);
		}
		
		// step3: u0[j] = last0_coe_new mod Field[i_j], u1[j] = last1_coe_new mod Field[i_j]
		vector<vector<Bp>> u0, u1;
		u0.resize(m);
		u1.resize(m);
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);
			
			u0[i].resize(N);
			u1[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(u0[i][j], last0_coe_new[j].LoopHole());
				conv(u1[i][j], last1_coe_new[j].LoopHole());
			}
		}
		SwitchMod(fieldindex_to_remove);
		u0[m-1] = last0_coe_new;
		u1[m-1] = last1_coe_new;
		vector<int> mod_info1 = {fieldindex_to_remove};
		for(int i = 0; i < m - 1; ++ i){
			mod_info1.emplace_back(field[i]);
		}
		mfpcs_info.emplace_back(mod_info1); // the correctness of u0 and u1 will be proved using mf-pcs
		mfpcs_info.emplace_back(mod_info1); // emplace_back twice, since there are 2 mod operations

		// step4: u0_new = u0 - half, u1_new = u1 - half
		vector<vector<Bp>> u0_new(m), u1_new(m);
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);
			
			u0_new[i].resize(N);
			u1_new[i].resize(N);
			for(int j = 0; j < N; ++j){
				sub(u0_new[i][j], u0[i][j], half);
				sub(u1_new[i][j], u1[i][j], half);
			}
		}

		// step5: tmp_z0 = NTT(u0_new), tmp_z1 = NTT(u1_new)
		vector<vector<Bp>> tmp_z0(m-1), tmp_z1(m-1);
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);

			for(int j = 0; j < N; ++j){
				conv(temp0_for_ntt[j], u0_new[i][j]);
				conv(temp1_for_ntt[j], u1_new[i][j]);
			}

			temp0_iter = seal::util::iter(temp0_for_ntt.data());
			temp1_iter = seal::util::iter(temp1_for_ntt.data());
			fieldindex_original = (fieldindex == 0) ? NumFields-1 : fieldindex-1;
			auto& ntt_tables2 = context_data.small_ntt_tables()[fieldindex_original];
			seal::util::ntt_negacyclic_harvey(temp0_iter, ntt_tables2);
			seal::util::ntt_negacyclic_harvey(temp1_iter, ntt_tables2);

			tmp_z0[i].resize(N);
			tmp_z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(tmp_z0[i][j], temp0_for_ntt[j]);
				conv(tmp_z1[i][j], temp1_for_ntt[j]);
			}

			random(random_coef[0]);
			random(random_coef[1]);
			for(int j = 0; j < N; ++j){
				mul(tmp_fp, tmp_z0[i][j], random_coef[0]);
				add(batched_NTT_nttform[fieldindex][j], batched_NTT_nttform[fieldindex][j], tmp_fp);

				mul(tmp_fp, u0_new[i][j], random_coef[0]);
				add(batched_NTT_coeform[fieldindex][j], batched_NTT_coeform[fieldindex][j], tmp_fp);

				mul(tmp_fp, tmp_z1[i][j], random_coef[1]);
				add(batched_NTT_nttform[fieldindex][j], batched_NTT_nttform[fieldindex][j], tmp_fp);

				mul(tmp_fp, u1_new[i][j], random_coef[1]);
				add(batched_NTT_coeform[fieldindex][j], batched_NTT_coeform[fieldindex][j], tmp_fp);
			}
			num_polys_to_be_committed[fieldindex] += 2; // tmp_z0[i], tmp_z1[i]
		}

		// step6: z0 = (c0 - tmp_z0) * (Field[i_{m-1}]^-1), z1 = (c1 - tmp_z1) * (Field[i_{m-1}]^-1)
		z0.resize(m-1);
		z1.resize(m-1);
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);

			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				sub(z0[i][j], c0[i][j], tmp_z0[i][j]);
				sub(z1[i][j], c1[i][j], tmp_z1[i][j]);
			}
			long mult_const = inverse_field[fieldindex_to_remove][fieldindex].LoopHole();
			if(mult_const == 0){
				cout << "Invalid RNS bases!";
			}
			else{
				for(int j = 0; j < N; ++j){
					mul(z0[i][j], z0[i][j], mult_const);
					mul(z1[i][j], z1[i][j], mult_const);
				}
			}	
		}

		for(int i = 0; i < m; ++i){
			num_polys_to_be_committed[field[i]] += 2; // c0[i], c1[i] (input)
		}
    }

	void CKKS_MS(vector<int>& field, int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1,  const SEALContext& context, const EncryptionParameters& parms){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		CKKS_MS_prover(field, m, c0, c1, z0, z1, prg_seed, context, parms);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		// no verifier, since (1) NTT proofs are delayed; (2) mod and linear relations proofs are proved using PCS 
	}

	struct ZKCKKSKSProof{
        vector<vector<ZKSumcheckProof>> proof;

        long length(int m, int* deg_ext){
            long res = 0;
            for(int i = 0; i < m; ++i){
                int deg = deg_ext[i];
                res += proof[i].size() * proof[i][0].length(deg);
            }
            return res;
        }
    };

	ZKCKKSKSProof CKKS_KS_prover(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk, bool IfFirstZero = true){
		// compute the results
		auto& context_data = * context.get_context_data(parms.parms_id());
		SetSeed(prg_seed.data(), prg_seed.size());
		Fp tmp_fp;

		// step1: compute c1_coe = INTT(c1)
		vector<vector<Bp>> c1_coe(m);
		vector<uint64_t> tmp_ntt(N);
		c1_coe.resize(m);
		for(int i = 0; i < m; ++i){
			int pos = i+1;
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				conv(tmp_ntt[j], c1[i][j]);
			}
			auto temp_iter = seal::util::iter(tmp_ntt.data());
			int pos_original = (pos == 0) ? NumFields-1 : pos-1;
			auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
			seal::util::inverse_ntt_negacyclic_harvey(temp_iter, ntt_tables);

			c1_coe[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(c1_coe[i][j], tmp_ntt[j]);
			}

			// proof of step 1 is deferred in ZK_NTT_prover
			zz_pE alpha = random_zz_pE();
			for(int j = 0; j < N; ++j){
				mul(tmp_fp, alpha, c1_coe[i][j]);
				add(batched_NTT_coeform[pos][j], batched_NTT_coeform[pos][j], tmp_fp);

				mul(tmp_fp, alpha, c1[i][j]);
				add(batched_NTT_nttform[pos][j], batched_NTT_nttform[pos][j], tmp_fp);
			}
			num_polys_to_be_committed[pos] += 1; //c1_coe[i]
		}

		// step2: compute h_coe[m], each h_coe[j] = c1_coe mod Field[i_j], and h_coe[j] is over Field[1],...,Field[m], Field[0]
		vector<vector<vector<Bp>>> h_coe(m);
		for(int i = 0; i < m; ++i){
			h_coe[i].resize(m+1); // the last row of h_coe[i] is over Field[0]

			int pos = i+1;
			vector<int> mod_index_info = {pos};
			
			// construct h_coe[i][j]
			for(int j = 0; j < m; ++j){ // deal with Field[1], ... ,Field[m]
				SwitchMod(j+1);
				h_coe[i][j].resize(N);
				
				for(int k = 0; k < N; ++k){
					h_coe[i][j][k] = c1_coe[i][k].LoopHole(); // copy c1_coe[i][k] to be the j-th row of h_coe[i]
				}	
				if(j + 1 != pos) mod_index_info.emplace_back(j+1);	
			}
			// deal with Field[0]
			SwitchMod(0);
			h_coe[i][m].resize(N);
			for(int k = 0; k < N; ++k){
				h_coe[i][m][k] = c1_coe[i][k].LoopHole(); 
			}
			mod_index_info.emplace_back(0);
			mfpcs_info.emplace_back(mod_index_info);
		}

		// step3: compute h_ntt[i] = NTT(h_coe[i]), note that h_coe is over Field[1],...,Field[m], Field[0]
		vector<vector<vector<Bp>>> h_ntt(m);
		for(int i = 0; i < m; ++i){
			h_ntt[i].resize(m+1); // the last row of h_ntt[i] is over Field[0]

			for(int j = 0; j < m; ++j){ // deal with Field[1], ... ,Field[m]
				SwitchMod(j+1);
				if(j == i){
					h_ntt[i][j] = c1[i]; // simply copy c1[i], so we can save NTT operations
					continue;
				}

				for(int k = 0; k < N; ++k){
					tmp_ntt[k] = h_coe[i][j][k].LoopHole();
				}
				auto temp_iter = seal::util::iter(tmp_ntt.data());
				int pos_original = j; // here j =  the originial index in seal = the updated index in vole-zk
				auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
				seal::util::ntt_negacyclic_harvey_lazy(temp_iter, ntt_tables);

				h_ntt[i][j].resize(N);
				for(int k = 0; k < N; ++k){
					conv(h_ntt[i][j][k], tmp_ntt[k]);
				}

				zz_pE alpha = random_zz_pE();
				for(int k = 0; k < N; ++k){
					mul(tmp_fp, alpha, h_coe[i][j][k]);
					add(batched_NTT_coeform[j+1][k], batched_NTT_coeform[j+1][k], tmp_fp);

					mul(tmp_fp, alpha, h_ntt[i][j][k]);
					add(batched_NTT_nttform[j+1][k], batched_NTT_nttform[j+1][k], tmp_fp);
				}
				num_polys_to_be_committed[j+1] += 1; //h_ntt[i][j]
			}
			// deal with Field[0]
			SwitchMod(0);
			for(int k = 0; k < N; ++k){
				tmp_ntt[k] = h_coe[i][m][k].LoopHole();
			}
			auto temp_iter = seal::util::iter(tmp_ntt.data());
			int pos_original = NumFields-1;
			auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
			seal::util::ntt_negacyclic_harvey_lazy(temp_iter, ntt_tables);
			h_ntt[i][m].resize(N);
			for(int k = 0; k < N; ++k){
				conv(h_ntt[i][m][k], tmp_ntt[k]);
			}

			zz_pE alpha = random_zz_pE();
			for(int k = 0; k < N; ++k){
				mul(tmp_fp, alpha, h_coe[i][m][k]);
				add(batched_NTT_coeform[0][k], batched_NTT_coeform[0][k], tmp_fp);

				mul(tmp_fp, alpha, h_ntt[i][m][k]);
				add(batched_NTT_nttform[0][k], batched_NTT_nttform[0][k], tmp_fp);
			}
			num_polys_to_be_committed[0] += 1; //h_ntt[i][m]
		} 

		// step4: extract swk0[i], swk1[i]
		vector<uint64_t*> swk0_data(m), swk1_data(m);
		for(int i = 0; i < m; ++i){
			swk0_data[i] = swk[i].data().data(0);
			swk1_data[i] = swk[i].data().data(1);
		}

		//step5: update (g0[i], g1[i]) = (h_ntt[i]*swk0[i], h_ntt[i]*swk1[i])
		vector<vector<Bp>> g0(m+1), g1(m+1);
		for(int i = 0; i < m+1; ++i){
			SwitchMod(i);
			g0[i].resize(N);
			g1[i].resize(N);
		}

		ZKCKKSKSProof res;
		res.proof.resize(m+1);
		vector<Bp> tmp_im0(N), tmp_im1(N), tmp_swk0(N), tmp_swk1(N);
		vector<QuadTerm> qt(1);
		vector<LinTerm> lt(1);
		qt[0].coeff = 1;
		lt[0].coeff = -1;
		for(int i = 0; i < m; ++i){
			for(int j = 0; j < m+1; ++j){
				SwitchMod(j);
				if(j == 0){
					process_input(0, swk0_data[i]+(NumFields-1)*N, tmp_swk0);
					multiply_vec(0, h_ntt[i][m], tmp_swk0, tmp_im0, N);

					process_input(0, swk1_data[i]+(NumFields-1)*N, tmp_swk1);
					multiply_vec(0, h_ntt[i][m], tmp_swk1, tmp_im1, N);
					for(int k = 0; k < N; ++k){
						add(g0[m][k], g0[m][k], tmp_im0[k]);
						add(g1[m][k], g1[m][k], tmp_im1[k]);
					}

					// prove the multiplications
					qt[0].left_evals = h_ntt[i][m];
					qt[0].right_evals = tmp_swk0;
					lt[0].evals = tmp_im0;
					auto tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[0], mult_prover[0], Fp(0), Fp(0), volepool[0], logN, N);
					res.proof[0].emplace_back(tmp_proof);

					qt[0].right_evals = tmp_swk1;
					lt[0].evals = tmp_im1;
					tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[0], mult_prover[0], Fp(0), Fp(0), volepool[0], logN, N);
					res.proof[0].emplace_back(tmp_proof);

					num_polys_to_be_committed[0] += 2; //tmp_im0, tmp_im1
				}
				else{
					process_input(j, swk0_data[i]+(j-1)*N, tmp_swk0);
					multiply_vec(j, h_ntt[i][j-1], tmp_swk0, tmp_im0, N);

					process_input(j, swk1_data[i]+(j-1)*N, tmp_swk1);
					multiply_vec(j, h_ntt[i][j-1], tmp_swk1, tmp_im1, N);
					for(int k = 0; k < N; ++k){
						add(g0[j-1][k], g0[j-1][k], tmp_im0[k]);
						add(g1[j-1][k], g1[j-1][k], tmp_im1[k]);
					}

					// prove the multiplications
					qt[0].left_evals = h_ntt[i][j-1];
					qt[0].right_evals = tmp_swk0;
					lt[0].evals = tmp_im0;
					auto tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[j], mult_prover[j], Fp(0), Fp(0), volepool[j], logN, N);
					res.proof[j].emplace_back(tmp_proof);

					qt[0].right_evals = tmp_swk1;
					lt[0].evals = tmp_im1;
					tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[j], mult_prover[j], Fp(0), Fp(0), volepool[j], logN, N);
					res.proof[j].emplace_back(tmp_proof);

					num_polys_to_be_committed[j] += 2; //tmp_im0, tmp_im1
				}
			}
		}

		// step6: perform modswitch on (g0[0], g1[0])
		vector<int> modswitchfield(m+1);
		for(int i = 0; i < m; ++i){
			modswitchfield[i] = i+1;
		}
		modswitchfield[m] = 0;
		if( IfFirstZero ){
			CKKS_MS_prover(modswitchfield, m+1, g0, g1, z0, z1, prg_seed, context, parms);
			for(int i = 0; i < m; ++i){
				num_polys_to_be_committed[i+1] += 1; // c1[i]
			}
			return res;
		}
		vector<vector<Bp>> tmp_z0;
		CKKS_MS_prover(modswitchfield, m+1, g0, g1, tmp_z0, z1, prg_seed, context, parms);
		z0.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			z0.resize(N);
			for(int j = 0; j < N; ++j){
				add(z0[i][j], c0[i][j], tmp_z0[i][j]);
			}

			num_polys_to_be_committed[i+1] += 3; // c0[i], c1[i], tmp_z0
		}

		return res;
	}

	void CKKS_MS_drop(int numfields, int drop_times, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1){
		time_mark(common_t0);
		int numfields_dest = numfields - drop_times;
		z0.resize(numfields_dest);
		z1.resize(numfields_dest);
		time_mark(common_t1);

		prover_time += time_diff(common_t0, common_t1);
		verifier_time += time_diff(common_t0, common_t1);
	}

	// input: c0, c1; output: z0, z1
	void CKKS_MS_drop(int numfields, int drop_times, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1){
		z0 = c0; z1 = c1;
		CKKS_MS_drop(numfields, drop_times, z0, z1);
	}

	vector<vector<Fp>> CKKS_KS_verifier(int m, ZKCKKSKSProof& proof){
        vector<vector<Fp>> res(m + 1);

        for(int i = 0; i < m + 1; ++i){
			SwitchMod(i);

            int vec_size = proof.proof[i].size();
			res[i].resize(vec_size);
            for(int j = 0; j < vec_size; ++j){
               res[i][j] = zksumcheck_with_eq_verifier(proof.proof[i][j], Fp(0), volepool[i], challenge[i]);
            }
        }

        return res;
    }

	void CKKS_KS(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk, bool IfFirstZero = true){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = CKKS_KS_prover(m, c0, c1, z0, z1, prg_seed, context, parms, swk, IfFirstZero);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = CKKS_KS_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m+1, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}

	ZKCKKSKSProof CKKS_relin_prover(int m, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk){
		// step1: apply keyswitching on (0, d2) and relinkey, and obtain (c0, c1)
		vector<vector<Bp>> zero_cipher, tmp_z0, tmp_z1;
		auto res = CKKS_KS_prover(m, zero_cipher, d2, tmp_z0, tmp_z1, prg_seed, context, parms, swk, true);

		// step2: (z0, z1) = (d0, d1) + (tmp_z0, tmp_z1)
		z0.resize(m);
		z1.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				add(z0[i][j], d0[i][j], tmp_z0[i][j]);
				add(z1[i][j], d1[i][j], tmp_z1[i][j]);
			}

			num_polys_to_be_committed[i+1] += 4;//d0[i], d1[i], tmp_z0, tmp_z1 (d2[i] has been countted in CKKS_KS_prover)
		}

		return res;
	}

	vector<vector<Fp>> CKKS_relin_verifier(int m, ZKCKKSKSProof& proof){
        vector<vector<Fp>> res = CKKS_KS_verifier(m, proof);
        return res;
    }

	void CKKS_relin(int m, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = CKKS_relin_prover(m, d0, d1, d2, z0, z1, prg_seed, context, parms, swk);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = CKKS_relin_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m+1, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}

	struct ZKCKKSRotProof{
        ZKCKKSKSProof proof_KS;
		vector<ZKPermCheckProof> proof_perm0, proof_perm1;

		long length(int m, int* deg_ext){
            long res = 0;
            res += proof_KS.length(m+1, deg_ext);

			for(int i = 0; i < m; ++i){
				res += proof_perm0[i].length(deg_ext[i]);
				res += proof_perm1[i].length(deg_ext[i]);
			}

            return res;
        }
    };

	ZKCKKSRotProof CKKS_rotate_prover(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, 
									int step, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, GaloisKeys& totalgalkeys){
		auto& context_data = * context.get_context_data(parms.parms_id());
		// step1: generate the permutation table
		auto galois_tool = context_data.galois_tool();
		uint32_t galois_etl = galois_tool->get_elt_from_step(step);
		auto index = get_index_from_elt(galois_etl);
		vector<PublicKey> gal_key = totalgalkeys.key(galois_etl);
		
		generate_permutation_table(galois_etl, index);

		// step2: permute the witness
		ZKCKKSRotProof out;
		out.proof_perm0.resize(m);
		out.proof_perm1.resize(m);
		vector<vector<Bp>> tmp0(m), tmp1(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			tmp0[i].resize(N);
			tmp1[i].resize(N);
			
			for(int j = 0; j < N; ++j){
				tmp0[i][j] = c0[i][permutation_table[index][j]];
				tmp1[i][j] = c1[i][permutation_table[index][j]];
			}

			// prove the permutation is correct
			out.proof_perm0[i] = zkperm_check_prover(c0[i], tmp0[i], permutation_table[index], challenge[i+1], prg_seed, mult_ext_prover[i+1], volepool[i+1], logN, N);
			out.proof_perm1[i] = zkperm_check_prover(c1[i], tmp1[i], permutation_table[index], challenge[i+1], prg_seed, mult_ext_prover[i+1], volepool[i+1], logN, N);
		}

		// step3: perform the key switching on (0, tmp1) and obtain (z0,z1)
		vector<vector<Bp>> zero_cipher;
		out.proof_KS = CKKS_KS_prover(m, zero_cipher, tmp1, z0, z1, prg_seed, context, parms, gal_key, true);

		// step4: compute (z0, z1):= (z0, z1) + (tmp0, 0)
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			
			for(int j = 0; j < N; ++j){
				add(z0[i][j], z0[i][j], tmp0[i][j]);
			}

			num_polys_to_be_committed[i+1] += 3; // c0, c1(input), tmp0
												// NOTE: tmp1 is included during BGV_KS_prover
		}
		return out;
	}

	struct ZKCKKSRotVproof{
        vector<vector<Fp>> vproof_KS;
		vector<vector<Fp>> vproof_perm0, vproof_perm1;
    };

	ZKCKKSRotVproof CKKS_rotate_verifier(int m, ZKCKKSRotProof& proof){
        ZKCKKSRotVproof out;
		out.vproof_KS = CKKS_KS_verifier(m, proof.proof_KS);
		out.vproof_perm0.resize(m);
		out.vproof_perm1.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			
			out.vproof_perm0[i] = zkperm_check_verifier(proof.proof_perm0[i], challenge[i+1], volepool[i+1], logN, N);
			out.vproof_perm1[i] = zkperm_check_verifier(proof.proof_perm1[i], challenge[i+1], volepool[i+1], logN, N);
		}

        return out;
    }

	void CKKS_rotate(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, 
					int step, const SEALContext& context, const EncryptionParameters& parms, GaloisKeys& totalgalkeys){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = CKKS_rotate_prover(m, c0, c1, z0, z1, step, prg_seed, context, parms, totalgalkeys);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = CKKS_rotate_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}

	/***************************************************************

          			        For BGV

	****************************************************************/
    // BGV modswitch
	void BGV_MS_prover(vector<int>& field, int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms){
		// compute the results
		auto& context_data = * context.get_context_data(parms.parms_id());
		// step1: last0_coe = INTT(last0), last1_coe = INTT(last1), where last0, last1 are the last rows of c0,c1
		int fieldindex_to_remove = field[m-1];
		SwitchMod(fieldindex_to_remove);
		vector<uint64_t> temp0_for_ntt(N), temp1_for_ntt(N);
		for(int i = 0; i < N; ++i){
			conv(temp0_for_ntt[i], c0[m-1][i]); 
			conv(temp1_for_ntt[i], c1[m-1][i]); 
		}
		int fieldindex_original = (fieldindex_to_remove == 0) ? NumFields-2 : fieldindex_to_remove-1;// NOTE: in BGV, the original index of scaling prime field is NumFields-2
		auto& ntt_tables = context_data.small_ntt_tables()[fieldindex_original];
		auto temp0_iter = seal::util::iter(temp0_for_ntt.data());
		auto temp1_iter = seal::util::iter(temp1_for_ntt.data());
		seal::util::inverse_ntt_negacyclic_harvey(temp0_iter, ntt_tables);
		seal::util::inverse_ntt_negacyclic_harvey(temp1_iter, ntt_tables);
		vector<Bp> last0_coe(N), last1_coe(N);
		for(int i = 0; i < N; ++i){
			conv(last0_coe[i], temp0_for_ntt[i]);
			conv(last1_coe[i], temp1_for_ntt[i]);
		}
		Fp tmp_fp;
		SetSeed(prg_seed.data(), prg_seed.size());
		vector<Fp> random_coef(4);
		for(int i = 0; i < 4; ++i){
			random(random_coef[i]);
		}
		// proof of step 1 will be defered in NTT_prove
		for(int i = 0; i < N; ++i){
			mul(tmp_fp, c0[m-1][i], random_coef[0]);
			add(batched_NTT_nttform[fieldindex_to_remove][i], batched_NTT_nttform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, last0_coe[i], random_coef[0]);
			add(batched_NTT_coeform[fieldindex_to_remove][i], batched_NTT_coeform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, c1[m-1][i], random_coef[1]);
			add(batched_NTT_nttform[fieldindex_to_remove][i], batched_NTT_nttform[fieldindex_to_remove][i], tmp_fp);

			mul(tmp_fp, last1_coe[i], random_coef[1]);
			add(batched_NTT_coeform[fieldindex_to_remove][i], batched_NTT_coeform[fieldindex_to_remove][i], tmp_fp);
		}
		// last0_coe, last1_coe1 are later committed in mfpcs

		// step2: compute neg_c0_last_mod_t = - last0_coe mod t, neg_c1_last_mod_t = - last1_coe mod t
		vector<Bp> neg_c0_last_mod_t(N), neg_c1_last_mod_t(N);
		SwitchMod(NumFields-1); // switch to Field[NumField-1], i.e., plain_modulus t
		for(int i = 0; i < N; ++i){
			conv(neg_c0_last_mod_t[i], -last0_coe[i].LoopHole());
			conv(neg_c1_last_mod_t[i], -last1_coe[i].LoopHole());
		}
		vector<int> mod_info1 = {fieldindex_to_remove, NumFields-1};
		mfpcs_info.emplace_back(mod_info1);
		mfpcs_info.emplace_back(mod_info1);//emplace_back twice since there are 2 mod operations

		// step3: multiply  neg_c0_last_mod_t and Field[fieldindex_to_remove]^{-1} mod t
		if(inverse_field[fieldindex_to_remove][NumFields-1] != 1){
			SwitchMod(NumFields-1);
			for(int i = 0; i < N; ++i){
				mul(neg_c0_last_mod_t[i], neg_c0_last_mod_t[i], inverse_field[fieldindex_to_remove][NumFields-1]);
				mul(neg_c1_last_mod_t[i], neg_c1_last_mod_t[i], inverse_field[fieldindex_to_remove][NumFields-1]);
			}
		}

		// step4: compute delta_mod_qi = neg_c0_last_mod_t mod Field[field[i]]
		vector<vector<Bp>> delta0_mod_qi(m), delta1_mod_qi(m);
		SwitchMod(NumFields-1);
		delta0_mod_qi[m-1] = neg_c0_last_mod_t;
		delta1_mod_qi[m-1] = neg_c1_last_mod_t;
		vector<int> mod_info2 = {NumFields-1};
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);
			delta0_mod_qi[i].resize(N);
			delta1_mod_qi[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(delta0_mod_qi[i][j], neg_c0_last_mod_t[j].LoopHole());
				conv(delta1_mod_qi[i][j], neg_c1_last_mod_t[j].LoopHole());
			}
			mod_info2.emplace_back(fieldindex);
		}
		mfpcs_info.emplace_back(mod_info2);
		mfpcs_info.emplace_back(mod_info2); // emplace_back twice since there are 2 module operations

		// step5: delta_mod_q_i *= Fields[fieldindex_to_remove] (mod Fields[field[i]])
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				mul(delta0_mod_qi[i][j], delta0_mod_qi[i][j], Fields[fieldindex_to_remove]);
				mul(delta1_mod_qi[i][j], delta1_mod_qi[i][j], Fields[fieldindex_to_remove]);
			}
		}

		// step6a: compute last0_coe_mod_qi = last0_coe mod Field[field[i]], last1_coe_mod_qi = last1_coe mod Field[field[i]]
		vector<vector<Bp>> last0_coe_mod_qi(m), last1_coe_mod_qi(m);
		SwitchMod(fieldindex_to_remove);
		last0_coe_mod_qi[m-1] = last0_coe;
		last1_coe_mod_qi[m-1] = last1_coe;
		vector<int> mod_info3 = {fieldindex_to_remove};
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);

			last0_coe_mod_qi[i].resize(N);
			last1_coe_mod_qi[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(last0_coe_mod_qi[i][j], last0_coe[j].LoopHole());
				conv(last1_coe_mod_qi[i][j], last1_coe[j].LoopHole());
			}
			mod_info3.emplace_back(pos);
		}
		mfpcs_info.emplace_back(mod_info3);
		mfpcs_info.emplace_back(mod_info3); // emplace_back twice since there are 2 module operations


		// step6b: delta_mod_q_i+= last0_coe_mod_qi
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				add(delta0_mod_qi[i][j], delta0_mod_qi[i][j], last0_coe_mod_qi[i][j]); 
				add(delta1_mod_qi[i][j], delta1_mod_qi[i][j], last1_coe_mod_qi[i][j]);
			}
			num_polys_to_be_committed[pos] += 2;//delta0_mod_qi, delta1_mod_qi
		}

		// step7: z0 = NTT(delta0_mod_q_i), z1 = NTT(delta1_mod_q_i)
		z0.resize(m-1);
		z1.resize(m-1);
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				conv(temp0_for_ntt[j], delta0_mod_qi[i][j]);
				conv(temp1_for_ntt[j], delta1_mod_qi[i][j]);
			}
			auto temp_iter0 = seal::util::iter(temp0_for_ntt);
			auto temp_iter1 = seal::util::iter(temp1_for_ntt);
			
			fieldindex_original = (pos == 0) ? NumFields-2 : pos-1; // NOTE: in BGV, the original index of scaling prime field is NumFields-2
			auto& ntt_tables2 = context_data.small_ntt_tables()[fieldindex_original];
			seal::util::ntt_negacyclic_harvey(temp0_iter, ntt_tables2);
			seal::util::ntt_negacyclic_harvey(temp1_iter, ntt_tables2);

			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(z0[i][j], temp0_for_ntt[j]);
				conv(z1[i][j], temp1_for_ntt[j]);
			}

			num_polys_to_be_committed[pos] += 2; //z0, z1
		}
		// proof of step 7 will be defered in ZK_NTT_prove
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);
			for(int j = 0; j < N; ++j){
				mul(tmp_fp, z0[i][j], random_coef[2]);
				add(batched_NTT_nttform[pos][j], batched_NTT_nttform[pos][j], tmp_fp);

				mul(tmp_fp, delta0_mod_qi[i][j], random_coef[2]);
				add(batched_NTT_coeform[pos][j], batched_NTT_coeform[pos][j], tmp_fp);

				mul(tmp_fp, z1[i][j], random_coef[3]);
				add(batched_NTT_nttform[pos][j], batched_NTT_nttform[pos][j], tmp_fp);

				mul(tmp_fp, delta1_mod_qi[i][j], random_coef[3]);
				add(batched_NTT_coeform[pos][j], batched_NTT_coeform[pos][j], tmp_fp);
			}
		}
		
		// step8: z0 = c0 - z0; z1 = c1 - z1
		for(int i = 0; i < m-1; ++i){
			int pos = field[i];
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				sub(z0[i][j], c0[i][j], z0[i][j]);
				sub(z1[i][j], c1[i][j], z1[i][j]);
			}
		}

		// step9: multiply  z0/z1 and Field[fieldindex_to_remove]^{-1} mod Fields[field[i]]
		for(int i = 0; i < m-1; ++i){
			int fieldindex = field[i];
			SwitchMod(fieldindex);

			if(inverse_field[fieldindex_to_remove][fieldindex] == 0){
				cout << "Invalid RNS bases!";
			}
			else{
				for(int j = 0; j < N; ++j){
					mul(z0[i][j], z0[i][j], inverse_field[fieldindex_to_remove][fieldindex]);
					mul(z1[i][j], z1[i][j], inverse_field[fieldindex_to_remove][fieldindex]);
				}
			}	
		}

		for(int i = 0; i < m; ++i){
			num_polys_to_be_committed[field[i]] += 2; // c0[i], c1[i] (input)
		}
    }

	void BGV_MS(vector<int>& field, int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1,  const SEALContext& context, const EncryptionParameters& parms){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		BGV_MS_prover(field, m, c0, c1, z0, z1, prg_seed, context, parms);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		// no verifier, since (1) NTT proofs are delayed; (2) mod and linear relations proofs are proved using PCS 
	}

	struct ZKBGVKSProof{
        vector<vector<ZKSumcheckProof>> proof;

        long length(int m, int* deg_ext){
            long res = 0;
            for(int i = 0; i < m; ++i){
                int deg = deg_ext[i];
                res += proof[i].size() * proof[i][0].length(deg);
            }
            return res;
        }
    };

	ZKBGVKSProof BGV_KS_prover(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk, bool IfFirstZero = true){
		// compute the results
		auto& context_data = * context.get_context_data(parms.parms_id());
		SetSeed(prg_seed.data(), prg_seed.size());
		Fp tmp_fp;

		// step1: compute c1_coe = INTT(c1)
		vector<vector<Bp>> c1_coe(m);
		vector<uint64_t> tmp_ntt(N);
		c1_coe.resize(m);
		for(int i = 0; i < m; ++i){
			int pos = i+1;
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				conv(tmp_ntt[j], c1[i][j]);
			}
			auto temp_iter = seal::util::iter(tmp_ntt.data());
			int pos_original = (pos == 0) ? NumFields-2 : pos-1;
			auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
			seal::util::inverse_ntt_negacyclic_harvey(temp_iter, ntt_tables);

			c1_coe[i].resize(N);
			for(int j = 0; j < N; ++j){
				conv(c1_coe[i][j], tmp_ntt[j]);
			}

			// proof of step 1 is deferred in NTT_prover
			zz_pE alpha = random_zz_pE();
			for(int j = 0; j < N; ++j){
				mul(tmp_fp, alpha, c1_coe[i][j]);
				add(batched_NTT_coeform[pos][j], batched_NTT_coeform[pos][j], tmp_fp);

				mul(tmp_fp, alpha, c1[i][j]);
				add(batched_NTT_nttform[pos][j], batched_NTT_nttform[pos][j], tmp_fp);
			}
			num_polys_to_be_committed[pos] += 1; //c1_coe[i]
		}

		// step2: compute h_coe[m], each h_coe[j] = c1_coe mod Field[i_j], and h_coe[j] is over Field[1],...,Field[m], Field[0]
		vector<vector<vector<Bp>>> h_coe(m);
		for(int i = 0; i < m; ++i){
			h_coe[i].resize(m+1); // the last row of h_coe[i] is over Field[0]

			int pos = i+1;
			vector<int> mod_index_info = {pos};
			
			// construct h_coe[i][j]
			for(int j = 0; j < m; ++j){ // deal with Field[1], ... ,Field[m]
				SwitchMod(j+1);
				h_coe[i][j].resize(N);
				
				for(int k = 0; k < N; ++k){
					h_coe[i][j][k] = c1_coe[i][k].LoopHole(); // copy c1_coe[i][k] to be the j-th row of h_coe[i]
				}	
				if(j + 1 != pos) mod_index_info.emplace_back(j+1);	
			}
			// deal with Field[0]
			SwitchMod(0);
			h_coe[i][m].resize(N);
			for(int k = 0; k < N; ++k){
				h_coe[i][m][k] = c1_coe[i][k].LoopHole(); 
			}
			mod_index_info.emplace_back(0);
			mfpcs_info.emplace_back(mod_index_info);
		}

		// step3: compute h_ntt[i] = NTT(h_coe[i]), note that h_coe is over Field[1],...,Field[m], Field[0]
		vector<vector<vector<Bp>>> h_ntt(m);
		for(int i = 0; i < m; ++i){
			h_ntt[i].resize(m+1); // the last row of h_ntt[i] is over Field[0]

			for(int j = 0; j < m; ++j){ // deal with Field[1], ... ,Field[m]
				SwitchMod(j+1);
				if(j == i){
					h_ntt[i][j] = c1[i]; // simply copy c1[i], so we can save NTT operations
					continue;
				}

				for(int k = 0; k < N; ++k){
					tmp_ntt[k] = h_coe[i][j][k].LoopHole();
				}
				auto temp_iter = seal::util::iter(tmp_ntt.data());
				int pos_original = j; // here j =  the originial index in seal 
				auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
				seal::util::ntt_negacyclic_harvey_lazy(temp_iter, ntt_tables);

				h_ntt[i][j].resize(N);
				for(int k = 0; k < N; ++k){
					conv(h_ntt[i][j][k], tmp_ntt[k]);
				}

				zz_pE alpha = random_zz_pE();
				for(int k = 0; k < N; ++k){
					mul(tmp_fp, alpha, h_coe[i][j][k]);
					add(batched_NTT_coeform[j+1][k], batched_NTT_coeform[j+1][k], tmp_fp);

					mul(tmp_fp, alpha, h_ntt[i][j][k]);
					add(batched_NTT_nttform[j+1][k], batched_NTT_nttform[j+1][k], tmp_fp);
				}
				num_polys_to_be_committed[j+1] += 1; //h_ntt[i][j]
			}
			// deal with Field[0]
			SwitchMod(0);
			for(int k = 0; k < N; ++k){
				tmp_ntt[k] = h_coe[i][m][k].LoopHole();
			}
			auto temp_iter = seal::util::iter(tmp_ntt.data());
			int pos_original = NumFields-2;
			auto& ntt_tables = context_data.small_ntt_tables()[pos_original];
			seal::util::ntt_negacyclic_harvey_lazy(temp_iter, ntt_tables);
			h_ntt[i][m].resize(N);
			for(int k = 0; k < N; ++k){
				conv(h_ntt[i][m][k], tmp_ntt[k]);
			}

			zz_pE alpha = random_zz_pE();
			for(int k = 0; k < N; ++k){
				mul(tmp_fp, alpha, h_coe[i][m][k]);
				add(batched_NTT_coeform[0][k], batched_NTT_coeform[0][k], tmp_fp);

				mul(tmp_fp, alpha, h_ntt[i][m][k]);
				add(batched_NTT_nttform[0][k], batched_NTT_nttform[0][k], tmp_fp);
			}
			num_polys_to_be_committed[0] += 1; //h_ntt[i][m]
		} 

		// step4: extract swk0[i], swk1[i]
		vector<uint64_t*> swk0_data(m), swk1_data(m);
		for(int i = 0; i < m; ++i){
			swk0_data[i] = swk[i].data().data(0);
			swk1_data[i] = swk[i].data().data(1);
		}

		//step5: update (g0[i], g1[i]) = (h_ntt[i]*swk0[i], h_ntt[i]*swk1[i])
		vector<vector<Bp>> g0(m+1), g1(m+1);
		for(int i = 0; i < m+1; ++i){
			SwitchMod(i);
			g0[i].resize(N);
			g1[i].resize(N);
		}

		ZKBGVKSProof res;
		res.proof.resize(m+1);
		vector<Bp> tmp_im0(N), tmp_im1(N), tmp_swk0(N), tmp_swk1(N);
		vector<QuadTerm> qt(1);
		vector<LinTerm> lt(1);
		qt[0].coeff = 1;
		lt[0].coeff = -1;
		for(int i = 0; i < m; ++i){
			for(int j = 0; j < m+1; ++j){
				SwitchMod(j);
				if(j == 0){
					process_input(0, swk0_data[i]+(NumFields-2)*N, tmp_swk0);
					multiply_vec(0, h_ntt[i][m], tmp_swk0, tmp_im0, N);

					process_input(0, swk1_data[i]+(NumFields-2)*N, tmp_swk1);
					multiply_vec(0, h_ntt[i][m], tmp_swk1, tmp_im1, N);
					for(int k = 0; k < N; ++k){
						add(g0[m][k], g0[m][k], tmp_im0[k]);
						add(g1[m][k], g1[m][k], tmp_im1[k]);
					}

					// prove the multiplications
					qt[0].left_evals = h_ntt[i][m];
					qt[0].right_evals = tmp_swk0;
					lt[0].evals = tmp_im0;
					auto tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[0], mult_prover[0], Fp(0), Fp(0), volepool[0], logN, N);
					res.proof[0].emplace_back(tmp_proof);

					qt[0].right_evals = tmp_swk1;
					lt[0].evals = tmp_im1;
					auto tmp_proof2 = zksumcheck_with_eq_prover(qt, lt, challenge[0], mult_prover[0], Fp(0), Fp(0), volepool[0], logN, N);
					res.proof[0].emplace_back(tmp_proof2);

					num_polys_to_be_committed[0] += 2; //tmp_im0, tmp_im1
				}
				else{
					process_input(j, swk0_data[i]+(j-1)*N, tmp_swk0);
					multiply_vec(j, h_ntt[i][j-1], tmp_swk0, tmp_im0, N);

					process_input(j, swk1_data[i]+(j-1)*N, tmp_swk1);
					multiply_vec(j, h_ntt[i][j-1], tmp_swk1, tmp_im1, N);
					for(int k = 0; k < N; ++k){
						add(g0[j-1][k], g0[j-1][k], tmp_im0[k]);
						add(g1[j-1][k], g1[j-1][k], tmp_im1[k]);
					}

					// prove the multiplications
					qt[0].left_evals = h_ntt[i][j-1];
					qt[0].right_evals = tmp_swk0;
					lt[0].evals = tmp_im0;
					auto tmp_proof = zksumcheck_with_eq_prover(qt, lt, challenge[j], mult_prover[j], Fp(0), Fp(0), volepool[j], logN, N);
					res.proof[j].emplace_back(tmp_proof);

					qt[0].right_evals = tmp_swk1;
					lt[0].evals = tmp_im1;
					auto tmp_proof2 = zksumcheck_with_eq_prover(qt, lt, challenge[j], mult_prover[j], Fp(0), Fp(0), volepool[j], logN, N);
					res.proof[j].emplace_back(tmp_proof2);

					num_polys_to_be_committed[j] += 2; //tmp_im0, tmp_im1
				}
			}
		}

		// step6: perform modswitch on (g0[0], g1[0])
		vector<int> modswitchfield(m+1);
		for(int i = 0; i < m; ++i){
			modswitchfield[i] = i+1;
		}
		modswitchfield[m] = 0;
		if( IfFirstZero ){
			BGV_MS_prover(modswitchfield, m+1, g0, g1, z0, z1, prg_seed, context, parms);
			for(int i = 0; i < m; ++i){
				num_polys_to_be_committed[i+1] += 1; // c1[i]
			}
			return res;
		}
		vector<vector<Bp>> tmp_z0;
		BGV_MS_prover(modswitchfield, m+1, g0, g1, tmp_z0, z1, prg_seed, context, parms);
		z0.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			z0.resize(N);
			for(int j = 0; j < N; ++j){
				add(z0[i][j], c0[i][j], tmp_z0[i][j]);
			}

			num_polys_to_be_committed[i+1] += 3; // c0[i], c1[i], tmp_z0
		}

		return res;
	}


	vector<vector<Fp>> BGV_KS_verifier(int m, ZKBGVKSProof& proof){
        vector<vector<Fp>> res(m + 1);

        for(int i = 0; i < m + 1; ++i){
			SwitchMod(i);

            int vec_size = proof.proof[i].size();
			res[i].resize(vec_size);
            for(int j = 0; j < vec_size; ++j){
                res[i][j] = zksumcheck_with_eq_verifier(proof.proof[i][j], Fp(0), volepool[i], challenge[i]);
            }
        }

        return res;
    }

	void BGV_KS(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk, bool IfFirstZero = true){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = BGV_KS_prover(m, c0, c1, z0, z1, prg_seed, context, parms, swk, IfFirstZero);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = BGV_KS_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m+1, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}

	ZKBGVKSProof BGV_relin_prover(int m, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk){
		// step1: apply keyswitching on (0, d2) and relinkey, and obtain (c0, c1)
		vector<vector<Bp>> zero_cipher, tmp_z0, tmp_z1;
		auto res = BGV_KS_prover(m, zero_cipher, d2, tmp_z0, tmp_z1, prg_seed, context, parms, swk, true);

		// step2: (z0, z1) = (d0, d1) + (tmp_z0, tmp_z1)
		z0.resize(m);
		z1.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			z0[i].resize(N);
			z1[i].resize(N);
			for(int j = 0; j < N; ++j){
				add(z0[i][j], d0[i][j], tmp_z0[i][j]);
				add(z1[i][j], d1[i][j], tmp_z1[i][j]);
			}

			num_polys_to_be_committed[i+1] += 4;//d0[i], d1[i], tmp_z0, tmp_z1 (d2[i] has been countted in BGV_KS_prover)
		}

		return res;
	}

	vector<vector<Fp>> BGV_relin_verifier(int m, ZKBGVKSProof& proof){
        vector<vector<Fp>> res = BGV_KS_verifier(m, proof);
        return res;
    }

	void BGV_relin(int m, vector<vector<Bp>>& d0, vector<vector<Bp>>& d1, vector<vector<Bp>>& d2, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, const SEALContext& context, const EncryptionParameters& parms, vector<PublicKey>& swk){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = BGV_relin_prover(m, d0, d1, d2, z0, z1, prg_seed, context, parms, swk);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = BGV_relin_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m+1, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}

	struct ZKBGVRotProof{
        ZKBGVKSProof proof_KS;
		vector<ZKPermCheckProof> proof_perm0, proof_perm1;

		long length(int m, int* deg_ext){
            long res = 0;
            res += proof_KS.length(m+1, deg_ext);

			for(int i = 0; i < m; ++i){
				res += proof_perm0[i].length(deg_ext[i]);
				res += proof_perm1[i].length(deg_ext[i]);
			}

            return res;
        }
    };

	ZKBGVRotProof BGV_rotate_prover(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, 
									int step, vector<unsigned char>& prg_seed, const SEALContext& context, const EncryptionParameters& parms, GaloisKeys& totalgalkeys){
		auto& context_data = * context.get_context_data(parms.parms_id());
		// step1: generate the permutation table
		auto galois_tool = context_data.galois_tool();
		uint32_t galois_etl = galois_tool->get_elt_from_step(step);
		auto index = get_index_from_elt(galois_etl);
		vector<PublicKey> gal_key = totalgalkeys.key(galois_etl);
		
		generate_permutation_table(galois_etl, index);

		// step2: permute the witness
		ZKBGVRotProof out;
		out.proof_perm0.resize(m);
		out.proof_perm1.resize(m);
		vector<vector<Bp>> tmp0(m), tmp1(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			tmp0[i].resize(N);
			tmp1[i].resize(N);
			
			for(int j = 0; j < N; ++j){
				tmp0[i][j] = c0[i][permutation_table[index][j]];
				tmp1[i][j] = c1[i][permutation_table[index][j]];
			}

			// prove the permutation is correct
			out.proof_perm0[i] = zkperm_check_prover(c0[i], tmp0[i], permutation_table[index], challenge[i+1], prg_seed, mult_ext_prover[i+1], volepool[i+1], logN, N);
			out.proof_perm1[i] = zkperm_check_prover(c1[i], tmp1[i], permutation_table[index], challenge[i+1], prg_seed, mult_ext_prover[i+1], volepool[i+1], logN, N);
		}

		// step3: perform the key switching on (0, tmp1) and obtain (z0,z1)
		vector<vector<Bp>> zero_cipher;
		out.proof_KS = BGV_KS_prover(m, zero_cipher, tmp1, z0, z1, prg_seed, context, parms, gal_key, true);

		// step4: compute (z0, z1):= (z0, z1) + (tmp0, 0)
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			
			for(int j = 0; j < N; ++j){
				add(z0[i][j], z0[i][j], tmp0[i][j]);
			}

			num_polys_to_be_committed[i+1] += 3; // c0, c1(input), tmp0
												// NOTE: tmp1 is included during CKKS_KS_prover
		}

		return out;
	}

	struct ZKBGVRotVproof{
        vector<vector<Fp>> vproof_KS;
		vector<vector<Fp>> vproof_perm0, vproof_perm1;
    };

	ZKBGVRotVproof BGV_rotate_verifier(int m, ZKBGVRotProof& proof){
        ZKBGVRotVproof out;
		out.vproof_KS = BGV_KS_verifier(m, proof.proof_KS);
		out.vproof_perm0.resize(m);
		out.vproof_perm1.resize(m);
		for(int i = 0; i < m; ++i){
			SwitchMod(i+1);
			
			out.vproof_perm0[i] = zkperm_check_verifier(proof.proof_perm0[i], challenge[i+1], volepool[i+1], logN, N);
			out.vproof_perm1[i] = zkperm_check_verifier(proof.proof_perm1[i], challenge[i+1], volepool[i+1], logN, N);
		}

        return out;
    }

	void BGV_rotate(int m, vector<vector<Bp>>& c0, vector<vector<Bp>>& c1, vector<vector<Bp>>& z0, vector<vector<Bp>>& z1, 
					int step, const SEALContext& context, const EncryptionParameters& parms, GaloisKeys& totalgalkeys){
		time_mark(prover_t0);
		vector<unsigned char> prg_seed(32);
		PRG prg;
		prg.random_data(prg_seed.data(), 32);
		auto proof = BGV_rotate_prover(m, c0, c1, z0, z1, step, prg_seed, context, parms, totalgalkeys);
		time_mark(prover_t1);
		prover_time += time_diff(prover_t0, prover_t1);

		time_mark(verifier_t0);
		auto vproof = BGV_rotate_verifier(m, proof);
		time_mark(verifier_t1);

		long proof_length = proof.length(m, ExtDegree.data());
        proofs_bytes += proof_length * sizeof(uint64_t);
	}


    /***************************************************************

          				    Helper functions

	****************************************************************/
	// switch modulus
	void SwitchMod(int mod_pos){
		if(mod_pos != CurPos){
			pc[mod_pos].restore();
			pec[mod_pos].restore();
			CurPos = mod_pos;
		}		
	}

    // bit_reversed_table is used in NTT
    void compute_bit_reversed_table(int length){
		int num = length-1;
		size_t count = 0;
		while(num > 0){
			count++;
			num = num >> 1;
		}
		bit_reverse_table[0] = 0;
		for(int i = 1; i < length; ++i){
			int a = i;
			bitset<20> binary(a);

			for(int j = 0; j < count/2; j++){
				bool tmp = binary[j];
				binary[j] = binary[count-j-1];
				binary[count-j-1] = tmp;
			}

			bit_reverse_table[i] = binary.to_ulong();
		}
	}

	// compute the permutation table
	size_t get_index_from_elt(uint32_t galois_elt){
		return seal::util::safe_cast<std::size_t>((galois_elt - 1) >> 1);
	}

	void generate_permutation_table(uint32_t galois_elt, size_t index){
		if(permutation_flag[index])
			return;
		
		permutation_table[index].resize(N);

		uint32_t N_minus_one = seal::util::safe_cast<uint32_t>(N) - 1;
		for (size_t i = N; i < N << 1; i++)
		{
			uint32_t reversed = seal::util::reverse_bits<uint32_t>(seal::util::safe_cast<uint32_t>(i), logN + 1);
			uint64_t index_raw = (static_cast<uint64_t>(galois_elt) * static_cast<uint64_t>(reversed)) >> 1;
			index_raw &= static_cast<uint64_t>(N_minus_one);
			permutation_table[index][i-N] = seal::util::reverse_bits<uint32_t>(static_cast<uint32_t>(index_raw), logN);
		}
		permutation_flag[index] = true;
	}

    // compute z = x*y over Field[pos]
	void multiply_vec(int pos, vector<Bp>& x, vector<Bp>& y, vector<Bp>& z, int length){
		SwitchMod(pos);
		 
		for(int i = 0; i < length; ++i)
		{
			mul(z[i], x[i], y[i]);
		}
	}

	void multiply_vec(int pos, vector<Bp>& x, uint64_t * y, vector<Bp>& z, int length){
		SwitchMod(pos);
		 
		for(int i = 0; i < length; ++i)
		{
			mul(z[i], x[i], y[i]);
		}
	}

    void process_input(int numfields, size_t* input, vector<vector<Bp>>& output){
		
		output.resize(numfields);
		for(int i = 0; i < numfields; ++i){
			int field_pos = i+1;
			output[i].resize(N);

			process_input(field_pos, input + i * N, output[i]);
		}
	}

	void process_input(int pos, size_t* input, vector<Bp>& output){
		
		SwitchMod(pos);

		for(int j = 0; j < N; ++j){
			output[j] = input[j];
		}
	
	}

    bool check_computed_results(int numberfields, uint64_t* seal_results, vector<vector<Bp>>& our_results){
		for(int i = 0; i < numberfields; ++i){
			int pos = i+1;
			SwitchMod(pos);

			for(int j = 0; j < N; ++j){
				if(seal_results[i*N+j] != our_results[i][j].LoopHole())
					return false;
			}
		}

		return true;
	}

    void challenge_gen(){
        time_mark(common_t0);
        eq_challenge.resize(NumFields);
        challenge.resize(NumFields);
        eq_at_challenge.resize(NumFields);

        for(int i = 0; i < NumFields; ++i){
            SwitchMod(i);
            eq_challenge[i].resize(logN);
            challenge[i].resize(logN);
            eq_at_challenge[i] = 1;
            for(int j = 0; j < logN; ++j){
                eq_challenge[i][j] = random_zz_pE();
                challenge[i][j] = random_zz_pE();
                eq_at_challenge[i] *= ((1 - eq_challenge[i][j]) * (1 - challenge[i][j]) + eq_challenge[i][j] * challenge[i][j]);
            }
        }
        time_mark(common_t1);
        prover_time += time_diff(common_t0, common_t1);
        verifier_time += time_diff(common_t0, common_t1);

        time_mark(prover_t0);
        for(int i = 0; i < NumFields; ++i){
            SwitchMod(i);
            auto precomp_cur = std::make_shared<EqPolyPrecomputation>(logN, eq_challenge[i]);
			precomp.emplace_back(precomp_cur);
            SumCheckProductWithEqProver prover_cur(precomp_cur);
            mult_prover.emplace_back(prover_cur);
			SumCheckProductWithEqExtProver prover_ext_cur(precomp_cur);
			mult_ext_prover.emplace_back(prover_ext_cur);
        }
        time_mark(prover_t1);
        prover_time += time_diff(prover_t0, prover_t1);
    }



};