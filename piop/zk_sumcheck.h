#include "more_sumcheck.h"

// ================================================================
// VOLE/MAC pools
// MAC: prover has (U, T=K-ΔU), verifier has K.
// ================================================================
struct VolePoolBase {
    vector<uint64_t> U; // prover mask in F_p
    vector<Fp> T;       // prover tag in Fp
    vector<Fp> K;       // verifier key in Fp
    Fp Delta;
    size_t ptrP=0, ptrV=0;
};

struct VolePoolExt {
    vector<Fp> U; // prover mask in Fp
    vector<Fp> T; // prover tag
    vector<Fp> K; // verifier key
    Fp Delta;
    size_t ptrP=0, ptrV=0;
};

VolePoolBase random_vole_base(long length, Fp& Delta_, uint64_t seed=12345){
    VolePoolBase res;
    res.Delta = Delta_;
    res.U.resize(length);
    res.T.resize(length);
    res.K.resize(length);

    long p = zz_p::modulus();
    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<uint64_t> dist(0, p-1);
    SetSeed(to_ZZ(seed));
    for(int i = 0; i < length; ++i){
        res.U[i] = dist(rng);

        res.K[i] = random_zz_pE();
        res.T[i] = res.K[i] - res.Delta * res.U[i];
    }
    res.ptrP = res.ptrV = 0;
    return res;
}

VolePoolExt random_vole_ext(long length, Fp& Delta_){
    VolePoolExt res;
    res.Delta = Delta_;
    res.U.resize(length);
    res.T.resize(length);
    res.K.resize(length);

    for(int i = 0; i < length; ++i){
        res.U[i] = random_zz_pE();
        res.K[i] = random_zz_pE();
        res.T[i] = res.K[i] - res.Delta * res.U[i];
    }
    res.ptrP = res.ptrV = 0;
    return res;
}

// ================================================================
// zk sumcheck (without eq)
// ================================================================
struct ZKSumcheckProof {
    vector<vector<Fp>> masked_round_messages;  // round_messages[i][u] = s_i(u)
    Fp tag_of_eval; 

    long length(int ext_deg){
        long res = 0;
        res = masked_round_messages.size() * masked_round_messages[0].size() * ext_deg;
        return res;
    }
};

ZKSumcheckProof zksumcheck_quad_prover(vector<vector<Fp>>& left_polys,
    vector<vector<Fp>>& right_polys,
    vector<long>& quad_coef,
    vector<vector<Fp>>& out_polys,
    vector<long>& lin_coef,
    const vector<Fp>& challenges,
    Fp tag_claimed_sum,
    VolePoolExt& volepool,
    const long log_length,
    const long length
){
    int i_size = (int)left_polys.size();
    int o_size = (int)out_polys.size();
    int num_table = 2 * i_size + o_size;

    ZKSumcheckProof out;
    out.masked_round_messages.resize(log_length);

    auto sumcheckproof = sumcheck_quad_prover(left_polys, right_polys, quad_coef, out_polys, lin_coef, challenges, log_length, length);
    SumcheckProof tmp_proof;
    tmp_proof.round_messages.resize(log_length);
    assert(volepool.ptrP + 2 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].resize(2);
        out.masked_round_messages[i][0] = sumcheckproof.round_messages[i][0] - volepool.U[volepool.ptrP + 2 * i];
        out.masked_round_messages[i][1] = sumcheckproof.round_messages[i][1] - volepool.U[volepool.ptrP + 2 * i + 1];
        tmp_proof.round_messages[i].resize(2);
        tmp_proof.round_messages[i][0] = volepool.T[volepool.ptrP + 2 * i];
        tmp_proof.round_messages[i][1] = volepool.T[volepool.ptrP + 2 * i + 1];
    }
    volepool.ptrP += 2 * log_length;

    // use sumcheck_verifier to compute the tag_of_eval
    out.tag_of_eval = sumcheck_product_verifier(tmp_proof, challenges, tag_claimed_sum);

    return out;
}

Fp zksumcheck_product_verifier(
    const ZKSumcheckProof& proof,
    const vector<Fp>& challenges,
    const Fp key_claimed_sum,
    VolePoolExt& volepool
){
    int log_length = (int)proof.masked_round_messages.size();

    //update masked_round_messages to obtain the key_round_messages
    Fp tmp_fp;
    SumcheckProof key_proof;
    key_proof.round_messages.resize(log_length);
    assert(volepool.ptrV + 2 * log_length <= volepool.K.size());
    for(int i = 0; i < log_length; ++i){
        key_proof.round_messages[i].resize(2);
        mul(tmp_fp, proof.masked_round_messages[i][0], volepool.Delta);
        add(key_proof.round_messages[i][0], tmp_fp, volepool.K[volepool.ptrV + 2 * i]);
        
        mul(tmp_fp, proof.masked_round_messages[i][1], volepool.Delta);
        add(key_proof.round_messages[i][1], tmp_fp, volepool.K[volepool.ptrV + 2 * i + 1]);
    }
    volepool.ptrV += 2 * log_length;

    return sumcheck_product_verifier(key_proof, challenges, key_claimed_sum);
}


/***************************************************************
   Tests
****************************************************************/
void run_test_zksumcheck(int ell, int n_quad, int n_lin, int ext_deg, long seed = 0L) {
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

    time_mark(ttp_0);
    Fp Delta = random_zz_pE();
    auto volepool = random_vole_ext(2 * ell, Delta);
    time_mark(ttp_1);
    cout << "prep time: " << time_diff(ttp_0, ttp_1) << " s\n";

    Fp key_claimed_sum = random_zz_pE();
    Fp tag_claimed_sum = key_claimed_sum - Delta * claimed_sum;

    time_mark(prover_0);
    auto zkproof = zksumcheck_quad_prover(left_polys, right_polys, quad_coef,
                                     out_polys, lin_coef,
                                     challenges, tag_claimed_sum, volepool, ell, N);
    time_mark(prover_1);
    cout << "prover time: " << time_diff(prover_0, prover_1) << " s\n";
                                     
    time_mark(verifier_0);
    auto vproof = zksumcheck_product_verifier(zkproof, challenges, key_claimed_sum, volepool);
    time_mark(verifier_1);
    cout << "verifier time: " << time_diff(verifier_0, verifier_1) << " s\n";

    cout << "proof size: " << zkproof.length(ext_deg) * sizeof(long)/1024.0 << " KB\n";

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

    bool pass = (final_evals * Delta + zkproof.tag_of_eval == vproof);
    

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}

// ================================================================
// zk sumcheck (with eq)
// ================================================================
ZKSumcheckProof zksumcheck_with_eq_prover(vector<QuadTerm>& qt, vector<LinTerm>& lt, vector<Fp>& challenge, SumCheckProductWithEqProver& prover,
                                          Fp claimed_sum, Fp tag_claimed_sum, VolePoolExt& volepool, const long log_length, const long length){

    ZKSumcheckProof out;
    out.masked_round_messages.resize(log_length);
    
    auto round_msgs = prover.prove(qt, lt, challenge, claimed_sum);
    vector<ProverMsg> tag_round_msgs;
    tag_round_msgs.resize(log_length);
    assert(volepool.ptrP + 3 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].resize(3);
        tag_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            out.masked_round_messages[i][j] = round_msgs[i].evals[j] - volepool.U[volepool.ptrP + 3 * i + j];
            tag_round_msgs[i].evals[j] = volepool.T[volepool.ptrP + 3 * i + j];
        }
    }
    volepool.ptrP += 3 * log_length;

    // use sumcheck_verifier to compute the tag_of_eval
    SumCheckVerifier updater(log_length, tag_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        updater.process_round(tag_round_msgs[i], challenge[i]);
    }
    out.tag_of_eval = updater.C;

    return out;
}

ZKSumcheckProof zksumcheck_with_eq_prover(vector<QuadTermExt>& qt, vector<LinTermExt>& lt, vector<Fp>& challenge, SumCheckProductWithEqExtProver& prover,
                                          Fp claimed_sum, Fp tag_claimed_sum, VolePoolExt& volepool, const long log_length, const long length){

    ZKSumcheckProof out;
    out.masked_round_messages.resize(log_length);
    
    auto round_msgs = prover.prove(qt, lt, challenge, claimed_sum);
    vector<ProverMsg> tag_round_msgs;
    tag_round_msgs.resize(log_length);
    assert(volepool.ptrP + 3 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].resize(3);
        tag_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            out.masked_round_messages[i][j] = round_msgs[i].evals[j] - volepool.U[volepool.ptrP + 3 * i + j];
            tag_round_msgs[i].evals[j] = volepool.T[volepool.ptrP + 3 * i + j];
        }
    }
    volepool.ptrP += 3 * log_length;

    // use sumcheck_verifier to compute the tag_of_eval
    SumCheckVerifier updater(log_length, tag_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        updater.process_round(tag_round_msgs[i], challenge[i]);
    }
    out.tag_of_eval = updater.C;

    return out;
}

ZKSumcheckProof zksumcheck_with_eq_prover(vector<QuadTermExt>& qt, vector<LinTermExtFp>& lt, vector<Fp>& challenge, SumCheckProductWithEqExtProver& prover,
                                          Fp claimed_sum, Fp tag_claimed_sum, VolePoolExt& volepool, const long log_length, const long length){

    ZKSumcheckProof out;
    out.masked_round_messages.resize(log_length);
    
    auto round_msgs = prover.prove(qt, lt, challenge, claimed_sum);
    vector<ProverMsg> tag_round_msgs;
    tag_round_msgs.resize(log_length);
    assert(volepool.ptrP + 3 * log_length <= volepool.T.size());
    for(int i = 0; i < log_length; ++i){
        out.masked_round_messages[i].resize(3);
        tag_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            out.masked_round_messages[i][j] = round_msgs[i].evals[j] - volepool.U[volepool.ptrP + 3 * i + j];
            tag_round_msgs[i].evals[j] = volepool.T[volepool.ptrP + 3 * i + j];
        }
    }
    volepool.ptrP += 3 * log_length;

    // use sumcheck_verifier to compute the tag_of_eval
    SumCheckVerifier updater(log_length, tag_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        updater.process_round(tag_round_msgs[i], challenge[i]);
    }
    out.tag_of_eval = updater.C;

    return out;
}

Fp zksumcheck_with_eq_verifier(const ZKSumcheckProof& proof, Fp key_claimed_sum, VolePoolExt& volepool, vector<Fp>& challenge){
    int log_length = (int)proof.masked_round_messages.size();

    vector<ProverMsg> key_round_msgs;
    key_round_msgs.resize(log_length);
    assert(volepool.ptrV + 3 * log_length <= volepool.K.size());
    Fp tmp_fp;
    for(int i = 0; i < log_length; ++i){
        key_round_msgs[i].evals.resize(3);
        for(int j = 0; j < 3; ++j){
            mul(tmp_fp, proof.masked_round_messages[i][j], volepool.Delta);
            add(key_round_msgs[i].evals[j], tmp_fp, volepool.K[volepool.ptrV + 3 * i + j]);
        }
    }
    volepool.ptrV += 3 * log_length;

    SumCheckVerifier verifier(log_length, key_claimed_sum);
    for(int i = 0; i < log_length; ++i){
        verifier.process_round(key_round_msgs[i], challenge[i]);
    }
    return verifier.C;
}


void run_test_zksumcheck_with_eq(int ell, int n_quad, int n_lin, long seed) {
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
            qt[j].left_evals[x]  = RandomBnd(100);
            qt[j].right_evals[x] = RandomBnd(100);
        }
    }

    std::vector<LinTerm> lt(n_lin);
    for (int j = 0; j < n_lin; j++) {
        lt[j].coeff = RandomBnd(10) - 5;
        lt[j].evals.resize(N);
        for (int x = 0; x < N; x++)
            lt[j].evals[x] = RandomBnd(100);
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, w);
    Fp C0 = compute_claimed_sum(ell, w, qt, lt);
    std::cout << "  C_0 = " << C0 << std::endl;

    std::vector<Fp> challenges(ell);
    for (int i = 0; i < ell; i++) challenges[i] = random_zz_pE();

    SumCheckProductWithEqProver prover(precomp);

    Fp Delta = random_zz_pE();
    VolePoolExt volepool = random_vole_ext(3 * ell, Delta);
    Fp key_C0 = random_zz_pE();
    Fp tag_C0 = key_C0 - Delta * C0;
    
    auto proof = zksumcheck_with_eq_prover(qt, lt, challenges, prover, C0, tag_C0, volepool, ell, N); 

    auto vproof = zksumcheck_with_eq_verifier(proof, key_C0, volepool, challenges);

    Fp eq_r = eq_eval_scalar(w, challenges);
    Fp h_r = to_fp(0);
    for (int j = 0; j < n_quad; j++){
        h_r += to_fp(qt[j].coeff) * multilinear_eval_bp(qt[j].left_evals, challenges) * multilinear_eval_bp(qt[j].right_evals, challenges);
    }
    for (int j = 0; j < n_lin; j++){
        h_r += to_fp(lt[j].coeff) * multilinear_eval_bp(lt[j].evals, challenges);
    }
        
    bool pass = (eq_r * h_r * Delta + proof.tag_of_eval == vproof);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}


void test_zksumcheck_with_eq() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_zksumcheck_with_eq(2, 2, 1, 1);
    run_test_zksumcheck_with_eq(4, 2, 2, 42);
    run_test_zksumcheck_with_eq(6, 3, 2, 99);
    run_test_zksumcheck_with_eq(8, 2, 1, 123);
    run_test_zksumcheck_with_eq(10, 1, 1, 7);

    // Odd ell
    run_test_zksumcheck_with_eq(3, 2, 1, 10);
    run_test_zksumcheck_with_eq(5, 2, 2, 20);
    run_test_zksumcheck_with_eq(7, 3, 1, 30);
    run_test_zksumcheck_with_eq(9, 1, 2, 40);
}

// ================================================================
// zk rational sumcheck
// ================================================================
struct ZKRationalSumcheckProof{
	ZKSumcheckProof proofs0, proofs1;

    long length(int ext_deg){
        long res = 0;
        res += proofs0.length(ext_deg);
        res += proofs1.length(ext_deg);

        return res;
    }
};

ZKRationalSumcheckProof zkrational_sumcheck_prover(vector<Fp>& p_eval, vector<Fp>& q_eval, vector<Fp>& q_inv_eval, vector<Fp>& challenge, 
                                                    SumCheckProductWithEqExtProver& eq_prover, Fp H, Fp tag_H, VolePoolExt& volepool,
                                                    const long log_length, const long length){
    ZKRationalSumcheckProof out;
    // check q_inv_eval is computed correctly
	// by performing \sum_x eq(r', x)*(q_eval(x)*q_inv_eval(x) - 1) = 0
    vector<QuadTermExt> qt(1);
    qt[0].coeff = 1;
    qt[0].left_evals = q_eval;
    qt[0].right_evals = q_inv_eval;
    vector<LinTermExt> lt;
	out.proofs0 = zksumcheck_with_eq_prover(qt, lt, challenge, eq_prover, Fp(1), Fp(0), volepool, log_length, length);

	// check \sum_x p_eval(x) * q_inv_eval(x) = H
    vector<vector<Fp>> left_poly(1), right_poly(1), out_poly;
    left_poly[0] = p_eval; right_poly[0] = q_inv_eval;
    vector<long> quad_coeff(1, 1), lin_coeff;
	out.proofs1 = zksumcheck_quad_prover(left_poly, right_poly, quad_coeff, out_poly, lin_coeff, challenge, tag_H, volepool, log_length, length);
    
    return out;
}

vector<Fp> zkrational_sumcheck_verifier(ZKRationalSumcheckProof& proof, vector<Fp>& challenge, Fp key_H, 
                                        VolePoolExt& volepool, const long log_length, const long length){
    vector<Fp> out(2);

    out[0] = zksumcheck_with_eq_verifier(proof.proofs0, volepool.Delta, volepool, challenge);
    out[1] = zksumcheck_product_verifier(proof.proofs1, challenge, key_H, volepool);

    return out;
}


void run_test_zkrsum(int ell, long seed) {
    int N = 1 << ell;

    std::cout << "==========================================" << std::endl;
    std::cout << " ell=" << ell
              << ", N=" << N << ", seed=" << seed
              << (ell % 2 ? " [ODD]" : " [EVEN]")
              << std::endl;
    std::cout << "==========================================" << std::endl;

    SetSeed(to_ZZ(seed));

    vector<Fp> poly0(N), poly1(N), inv_poly1(N);
    Fp C0(0);

    for (int x = 0; x < N; x++) {
        poly0[x] = random_zz_pE();
        poly1[x] = random_zz_pE();
        inv_poly1[x] = inv(poly1[x]);
        C0 += poly0[x]  * inv_poly1[x];
    }

    vector<Fp> challenges(ell), eq_challenge(ell);
    for(int i = 0; i < ell; ++i){
        challenges[i] = random_zz_pE();
        eq_challenge[i] = random_zz_pE();
    }

    auto precomp = std::make_shared<EqPolyPrecomputation>(ell, eq_challenge);
    SumCheckProductWithEqExtProver prover(precomp);

    Fp Delta = random_zz_pE();
    VolePoolExt volepool = random_vole_ext(5 * ell, Delta);
    Fp key_C0 = random_zz_pE();
    Fp tag_C0 = key_C0 - Delta * C0;

    auto proof = zkrational_sumcheck_prover(poly0, poly1, inv_poly1, challenges, prover, C0, tag_C0, volepool, ell, N);

    auto vproof = zkrational_sumcheck_verifier(proof, challenges, key_C0, volepool, ell, N);

    Fp eq_r = eq_eval_scalar(eq_challenge, challenges);
    Fp final_evals0 = eq_r * multilinear_eval_fp(poly1, challenges) * multilinear_eval_fp(inv_poly1, challenges);
    Fp final_evals1 = multilinear_eval_fp(poly0, challenges) * multilinear_eval_fp(inv_poly1, challenges);

    bool pass = ((final_evals0 * Delta + proof.proofs0.tag_of_eval == vproof[0]) and (final_evals1 * Delta + proof.proofs1.tag_of_eval == vproof[1]));

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}


void test_zkrational_sumcheck() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_zkrsum(2, 1);
    run_test_zkrsum(4, 42);
    run_test_zkrsum(6, 99);
    run_test_zkrsum(8, 123);
    run_test_zkrsum(10, 7);

    // Odd ell
    run_test_zkrsum(3, 10);
    run_test_zkrsum(5, 20);
    run_test_zkrsum(7, 30);
    run_test_zkrsum(9, 40);
}

// ================================================================
// zk permutation sumcheck
// ================================================================
struct ZKPermCheckProof{
	ZKRationalSumcheckProof proof;

    long length(int ext_deg){
        long res = 0;
        res += proof.length(ext_deg);

        return res;
    }
};

ZKPermCheckProof zkperm_check_prover(vector<Bp>& eval, vector<Bp>& perm_eval, vector<long>& perm, vector<Fp>& challenge, vector<unsigned char>& prg_seed, 
                            SumCheckProductWithEqExtProver& eq_prover, VolePoolExt& volepool, const long log_length, const long length){
    ZKPermCheckProof out;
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

    out.proof = zkrational_sumcheck_prover(p_eval, q_eval, q_inv_eval, challenge, eq_prover, Fp(0), Fp(0), volepool, log_length, length);
    return out;
}



vector<Fp> zkperm_check_verifier(ZKPermCheckProof& proof, vector<Fp>& challenge, 
                                    VolePoolExt& volepool, const long log_length, const long length){

    return zkrational_sumcheck_verifier(proof.proof, challenge, Fp(0), volepool, log_length, length);
}


void run_test_zkperm(int ell, long seed) {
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

    Fp Delta = random_zz_pE();
    VolePoolExt volepool = random_vole_ext(10 * ell, Delta);

    auto proof = zkperm_check_prover(poly0, poly1, perm, challenges, prg_seed, prover, volepool, ell, N);

    auto vproof = zkperm_check_verifier(proof, challenges, volepool, ell, N);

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

    bool pass = (final_evals0 * Delta + proof.proof.proofs0.tag_of_eval == vproof[0] and final_evals1 * Delta + proof.proof.proofs1.tag_of_eval == vproof[1]);

    std::cout << "  ==> " << (pass ? "PASSED" : "FAILED")
              << std::endl << std::endl;
}


void test_zkpermcheck() {
    zz_p::init(998244353);

    int ext_deg = 2;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    // Even ell
    run_test_zkperm(2, 1);
    run_test_zkperm(4, 42);
    run_test_zkperm(6, 99);
    run_test_zkperm(8, 123);
    run_test_zkperm(10, 7);

    // Odd ell
    run_test_zkperm(3, 10);
    run_test_zkperm(5, 20);
    run_test_zkperm(7, 30);
    run_test_zkperm(9, 40);
}
