#include "sumcheck_for_quadratic_relation.h"

/***************************************************************

                        Rational Sumcheck

****************************************************************/
struct RSum_Proof{
	vector<ProverMsg> proofs0;
	SumcheckProof proofs1;

    long length(int ext_deg){
        long res = 0;
        res += proofs0.size() * proofs0[0].length(ext_deg);

        res += proofs1.length(ext_deg);

        return res;
    }
};

// proving \sum_x p_eval(x)/q_eval(x) = H
RSum_Proof rational_sumcheck_prover(vector<Fp>& p_eval, vector<Fp>& q_eval, vector<Fp>& q_inv_eval, vector<Fp>& challenge, 
                                    SumCheckProductWithEqExtProver& eq_prover, Fp H, const long log_length, const long length){
    RSum_Proof res;
	// check q_inv_eval is computed correctly
	// by performing \sum_x eq(r', x)*(q_eval(x)*q_inv_eval(x) - 1) = 0
    vector<QuadTermExt> qt(1);
    qt[0].coeff = 1;
    qt[0].left_evals = q_eval;
    qt[0].right_evals = q_inv_eval;
    vector<LinTermExt> lt;
	res.proofs0 = eq_prover.prove(qt, lt, challenge, Fp(1));

	// check \sum_x p_eval(x) * q_inv_eval(x) = H
    vector<vector<Fp>> left_poly(1), right_poly(1), out_poly;
    left_poly[0] = p_eval; right_poly[0] = q_inv_eval;
    vector<long> quad_coeff(1, 1), lin_coeff;
	res.proofs1 = sumcheck_quad_prover(left_poly, right_poly, quad_coeff, out_poly, lin_coeff, challenge, log_length, length);

	return res;
}

vector<Fp> rational_sumcheck_verifier(RSum_Proof& proof, vector<Fp>& challenge, const Fp H, const long log_length, const long length){
	vector<Fp> res(2);

	SumCheckVerifier verifier(log_length, Fp(1));
    for (int i = 0; i < log_length; i++) {
        verifier.process_round(proof.proofs0[i], challenge[i]);
    }
	res[0] = verifier.C;

	res[1] = sumcheck_product_verifier(proof.proofs1, challenge, H);
	return res;
}


void run_test_rsum(int ell, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<Fp> poly0(N), poly1(N), inv_poly1(N);
    Fp claimed_sum(0);

    for (int x = 0; x < N; x++) {
        poly0[x] = random_zz_pE();
        poly1[x] = random_zz_pE();
        inv_poly1[x] = inv(poly1[x]);
        claimed_sum += poly0[x]  * inv_poly1[x];
    }

    vector<Fp> challenges(ell), eq_challenge(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_zz_pE();
        eq_challenge[i] = random_zz_pE();
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, eq_challenge);
    SumCheckProductWithEqExtProver prover(precomp);

    auto proof = rational_sumcheck_prover(poly0, poly1, inv_poly1, challenges, prover, claimed_sum, ell, N);

    auto vproof = rational_sumcheck_verifier(proof, challenges, claimed_sum, ell, N);

    Fp eq_r = eq_eval_scalar(eq_challenge, challenges);
    Fp final_evals0 = eq_r * multilinear_eval_fp(poly1, challenges) * multilinear_eval_fp(inv_poly1, challenges);
    Fp final_evals1 = multilinear_eval_fp(poly0, challenges) * multilinear_eval_fp(inv_poly1, challenges);

    bool pass = (final_evals0 == vproof[0] and final_evals1 == vproof[1]);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

void test_rational_sumcheck() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_rsum(2, 1);
    run_test_rsum(4, 42);
    run_test_rsum(6, 99);
    run_test_rsum(8, 123);
    run_test_rsum(10, 7);

    // Odd ell
    run_test_rsum(3, 10);
    run_test_rsum(5, 20);
    run_test_rsum(7, 30);
    run_test_rsum(9, 40);
}


/***************************************************************

                        Permutaion Sumcheck

****************************************************************/

struct Perm_Proof{
	RSum_Proof proof;

    long length(int ext_deg){
        long res = 0;
        res += proof.length(ext_deg);

        return res;
    }
};

Perm_Proof perm_check_prover(vector<Bp>& eval, vector<Bp>& perm_eval, vector<long>& perm, vector<Fp>& challenge, vector<unsigned char>& prg_seed, 
                            SumCheckProductWithEqExtProver& eq_prover, const long log_length, const long length){
    Perm_Proof res;

    SetSeed(prg_seed.data(), prg_seed.size());
    Fp r0, r1;
    random(r0); random(r1);

    Fp f_eval, g_eval; // f_eval = eval(x) + r0 * x, g_eval = perm_eval(x) + r0 * perm(x) 
    vector<Fp> p_eval(length), q_eval(length), q_inv_eval(length);//p_eval(x) = f_eval(x) - g_eval(x), q_eval(x) = (f_eval(x) + r1)*(g_eval(x) + r1)
    for(int i = 0; i < length; ++i){
        mul(f_eval, r0, i);
        add(f_eval, f_eval, eval[i]);

        mul(g_eval, r0, perm[i]);
        add(g_eval, g_eval, perm_eval[i]);

        sub(p_eval[i], f_eval, g_eval);

        add(f_eval, f_eval, r1);
        add(g_eval, g_eval, r1);
        mul(q_eval[i], f_eval, g_eval);
        q_inv_eval[i] = inv(q_eval[i]);
    }
    
    res.proof = rational_sumcheck_prover(p_eval, q_eval, q_inv_eval, challenge, eq_prover, Fp(0), log_length, length);

    return res;
}


vector<Fp> perm_check_verifier(Perm_Proof& proof, vector<Fp>& challenge, const long log_length, const long length){
	vector<Fp> res = rational_sumcheck_verifier(proof.proof, challenge, Fp(0), log_length, length);
	return res;
}



void run_test_perm(int ell, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<Bp> poly0(N), poly1(N);
    vector<long> perm(N);

    std::mt19937_64 rng(seed);

    for (uint32_t i=0;i<N;++i) perm[i]=i;
    for (int i=0;i<N;++i) {
        std::uniform_int_distribution<uint32_t> dist((uint32_t)i, N-1);
        uint32_t j = dist(rng);
        std::swap(perm[(size_t)i], perm[j]);
    }

    for (int x = 0; x < N; x++) {
        poly0[x] = random_zz_p();
    }
    for (int x = 0; x < N; x++) {
        poly1[x] = poly0[perm[x]];
    }

    vector<Fp> challenges(ell), eq_challenge(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_zz_pE();
        eq_challenge[i] = random_zz_pE();
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, eq_challenge);
    SumCheckProductWithEqExtProver prover(precomp);

    vector<unsigned char> prg_seed(32);

    auto proof = perm_check_prover(poly0, poly1, perm, challenges, prg_seed, prover, ell, N);

    auto vproof = perm_check_verifier(proof, challenges, ell, N);

    SetSeed(prg_seed.data(), prg_seed.size());
    Fp r0, r1;
    random(r0); random(r1);

    Fp eq_r = eq_eval_scalar(eq_challenge, challenges);

    vector<Bp> x_poly(N), perm_poly(N);
    for(int i = 0; i < N; ++i){
        x_poly[i] = i;
        perm_poly[i] = perm[i];
    }
    auto x_eval = multilinear_eval_bp(x_poly, challenges);
    auto perm_eval = multilinear_eval_bp(perm_poly, challenges);
    auto polys0_eval = multilinear_eval_bp(poly0, challenges);
    auto polys1_eval = multilinear_eval_bp(poly1, challenges);

    auto p_eval = polys0_eval + r0 * x_eval - polys1_eval - r0 * perm_eval;
    vector<Fp> q_eval(N), q_inv_eval(N);//q_eval(x) = (f_eval(x) + r1)*(g_eval(x) + r1)
    for(int i = 0; i < N; ++i){
        Fp f_eval = r0 * i + poly0[i];
        Fp g_eval = r0 * perm[i] + poly1[i];
        
        add(f_eval, f_eval, r1);
        add(g_eval, g_eval, r1);
        mul(q_eval[i], f_eval, g_eval);
        q_inv_eval[i] = inv(q_eval[i]);
    }

    Fp final_evals0 = eq_r * multilinear_eval_fp(q_eval, challenges) * multilinear_eval_fp(q_inv_eval, challenges);
    Fp final_evals1 = p_eval * multilinear_eval_fp(q_inv_eval, challenges);

    bool pass = (final_evals0 == vproof[0] and final_evals1 == vproof[1]);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

void test_perm_check() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_perm(2, 1);
    run_test_perm(4, 42);
    run_test_perm(6, 99);
    run_test_perm(8, 123);
    run_test_perm(10, 7);

    // Odd ell
    run_test_perm(3, 10);
    run_test_perm(5, 20);
    run_test_perm(7, 30);
    run_test_perm(9, 40);
}
