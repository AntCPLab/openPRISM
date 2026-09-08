#pragma once

#include "pcs/zk_mfpcs.h"
#include <cstdlib>

using namespace NTL;
using namespace std;
using namespace emp;

static inline Fp rand_fp_full_ext(std::mt19937_64& rng, uint64_t p, long ext_deg) {
    // sample random polynomial of deg < ext_deg over zz_p
    NTL::zz_pX poly;
    poly.rep.SetLength(ext_deg);
    for (long i=0;i<ext_deg;++i) poly.rep[i] = NTL::to_zz_p((long)(rng() % p));
    poly.normalize();
    Fp x; NTL::conv(x, poly);
    return x;
}

// ---------- Scenario parameter structures ----------

struct ScenarioParams {
    string name;
    uint64_t k;                     // polynomial length (= poly_modulus_degree)
    vector<uint64_t> primes;        // small-field primes (indexed 0..n-1)
    vector<uint64_t> roots;         // order-n roots (n = k * num_group)
    vector<long> ext_degs;          // extension degrees per field
    int plain_index;                // index of plain_modulus in primes[], -1 if none (CKKS)
    static constexpr uint32_t num_group = 2;
    uint64_t B;
};

// ---------- Scenario definitions ----------

static ScenarioParams get_scenario(int choice) {
    ScenarioParams s;
    s.plain_index = -1; // default: no plain_modulus (CKKS)
    switch (choice) {
    case 1: { // CKKS CM / MVM: N=8192, 4x48-bit
        s.name = "CKKS CM/MVM (N=8192, 4x48-bit, 4 fields)";
        s.k = 8192;
        s.primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL};
        s.roots  = {232214820005270ULL, 63370160914956ULL, 134282515848375ULL, 179500828356982ULL};
        s.ext_degs = {3, 3, 3, 3};
        s.B = 1L << 8;
        break;
    }
    case 2: { // CKKS NN: N=4096, 3x36-bit
        s.name = "CKKS NN (N=4096, 3x36-bit, 3 fields)";
        s.k = 4096;
        s.primes = {68719403009ULL, 68719206401ULL, 68719230977ULL};
        s.roots  = {38340549562ULL, 42897376026ULL, 724427811ULL};
        s.ext_degs = {4, 4, 4};
        s.B = 1L << 8;
        break;
    }
    case 3: { // CKKS LR: N=16384, 8x48-bit
        s.name = "CKKS LR (N=16384, 8x48-bit, 8 fields)";
        s.k = 16384;
        s.primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL,
                     281474972188673ULL, 281474972418049ULL, 281474974482433ULL, 281474975367169ULL};
        s.roots  = {198539423679044ULL, 181103721846863ULL, 237175812095570ULL, 129163583969281ULL,
                     209975949606825ULL, 111865492101707ULL, 134536147897990ULL, 185081350509600ULL};
        s.ext_degs = {3, 3, 3, 3, 3, 3, 3, 3, 3};
        s.B = 1L << 8;
        break;
    }
    case 4: { // CKKS CA: N=16384, 9x48-bit
        s.name = "CKKS CA (N=16384, 9x48-bit, 9 fields)";
        s.k = 16384;
        s.primes = {281474976546817ULL, 281474972024833ULL, 281474972188673ULL, 281474972418049ULL,
                     281474974482433ULL, 281474975367169ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL};
        s.roots  = {271519179557073ULL, 203777781505624ULL, 64338656454651ULL, 136680679468947ULL,
                     249015075612141ULL, 51114348005044ULL, 262705488891979ULL, 102249999908065ULL, 266335989377920ULL};
        s.ext_degs = {3, 3, 3, 3, 3, 3, 3, 3, 3};
        s.B = 1L << 8;
        break;
    }
    case 5: { // CKKS CM+NF: N=8192, 3x48-bit
        s.name = "CKKS CM+NF (N=8192, 3x48-bit, 3 fields)";
        s.k = 8192;
        s.primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL};
        s.roots  = {232214820005270ULL, 63370160914956ULL, 134282515848375ULL};
        s.ext_degs = {3, 3, 3};
        s.B = 1L << 8;
        break;
    }
    case 6: { // BGV CM/MVM: N=8192, 4x48-bit + plain 32-bit
        s.name = "BGV CM/MVM (N=8192, 4x48-bit + plain 32-bit, 5 fields)";
        s.k = 8192;
        s.primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL,
                     4294475777ULL};
        s.roots  = {232214820005270ULL, 63370160914956ULL, 134282515848375ULL, 179500828356982ULL,
                     1798469174ULL};
        s.ext_degs = {3, 3, 3, 3, 4};  // plain_modulus (~32-bit) needs ext_deg=4
        s.plain_index = 4;
        s.B = 1L << 8;
        break;
    }
    case 7: { // BGV NN: N=4096, 3x36-bit + plain 32-bit
        s.name = "BGV NN (N=4096, 3x36-bit + plain 32-bit, 4 fields)";
        s.k = 4096;
        s.primes = {68719403009ULL, 68719206401ULL, 68719230977ULL,
                     4294828033ULL};
        s.roots  = {38340549562ULL, 42897376026ULL, 724427811ULL,
                     1911691511ULL};
        s.ext_degs = {4, 4, 4, 4};
        s.plain_index = 3;
        s.B = 1L << 8;
        break;
    }
    case 8: { // MF-PCS standalone: N=2^14, 8x48-bit, F=2..8
        s.name = "MF-PCS standalone (N=2^14, k=8192, 8x48-bit, F=2..8)";
        s.k = 16384;
        s.primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL,
                     281474972188673ULL, 281474972418049ULL, 281474974482433ULL, 281474975367169ULL};
        s.roots  = {198539423679044ULL, 181103721846863ULL, 237175812095570ULL, 129163583969281ULL,
                     209975949606825ULL, 111865492101707ULL, 134536147897990ULL, 185081350509600ULL};
        s.ext_degs = {3, 3, 3, 3, 3, 3, 3, 3};
        s.B = 1L << 8;
        break;
    }
    default:
        cerr << "Unknown scenario: " << choice << endl;
        exit(1);
    }
    return s;
}

// ---------- Standard Brakedown PCS benchmark ----------
// Uses the first prime/root from the scenario for the small-field PCS test.

void test_PCS_brakedown(const ScenarioParams& s) {
    std::cout << "-------- Brakedown PCS --------\n";

    const uint64_t p = s.primes[0];
    const uint32_t num_group = ScenarioParams::num_group;
    const uint32_t rows = 256;
    const uint32_t k = (uint32_t)s.k;
    const uint32_t n = k * num_group;
    const uint64_t root_n = s.roots[0];
    const long ext_deg_val = s.ext_degs[0];

    // Build RS
    StandardRS_Encoder64 rs;
    rs.init(p, k, num_group, root_n);

    // Init NTL extension 
    NTL::zz_p::init((long)p);
    NTL::zz_pX irr;
    NTL::BuildIrred(irr, ext_deg_val);
    NTL::zz_pE::init(irr);
    long ext_deg = NTL::deg(irr);

    // random matrix
    std::mt19937_64 rng(12345);
    std::uniform_int_distribution<uint64_t> dist(0, p - 1);

    std::vector<std::vector<uint64_t>> M(rows, std::vector<uint64_t>(k));
    for (uint32_t r=0;r<rows;++r)
        for (uint32_t j=0;j<k;++j)
            M[r][j] = dist(rng);

            
    PCS_Brakedown pcs(p, rs, irr);

    time_mark(commit_t0);
    PCSCommitment com = pcs.commit(M);
    time_mark(commit_t1);
    cout << "amortized commit time: " << time_diff(commit_t0, commit_t1)/rows << " s\n";

    // --- batch_eval test ---
    int logk = 0; while ((1u << logk) < k) ++logk;

    std::vector<Fp> pt_logk(logk);
    for (int i=0;i<logk;++i) pt_logk[i] = rand_fp_full_ext(rng, p, ext_deg);

    time_mark(prover_t0);
    PCSBatchEvalProof bep = pcs.prove_batch_eval(pt_logk);
    time_mark(prover_t1);
    cout << "amortized eval time: " << time_diff(prover_t0, prover_t1)/rows << " s\n";

    time_mark(verifier_t0);
    bool ok_be = pcs.verify_batch_eval(com, pt_logk, bep);
    time_mark(verifier_t1);
    cout << "amortized verifier time: " << time_diff(verifier_t0, verifier_t1)/rows << " s\n";

    auto proof_bytes = pcs_batch_eval_proof_bytes(pcs, bep) + Hash::DIGEST_SIZE;
    cout << "amortized proof size: " << proof_bytes/1024.0/rows << " KB\n";

    std::cout << "batch_eval verify = " << (ok_be ? "OK" : "FAIL") << "\n";
    if (!ok_be) return;


    std::cout << "-------- Brakedown zk-PCS --------\n";
    ZK_PCS_Brakedown zkpcs(p, rs, irr);
    time_mark(ttp_t0);
    size_t num_base = rows * n;
    size_t num_ext = k + rows;
    zkpcs.ttp_init_vole(num_base, num_ext);
    time_mark(ttp_t1);

    cout << "amortized preprocessing time: " << time_diff(ttp_t0, ttp_t1)/rows << " s\n";

    time_mark(zkcommit_t0);
    ZKCommitment zkcom = zkpcs.zk_commit(M);
    time_mark(zkcommit_t1);
    cout << "amortized zk commit time: " << time_diff(zkcommit_t0, zkcommit_t1)/rows << " s\n";

    time_mark(zkprover_t0);
    ZKBatchEvalProof zkbep = zkpcs.zk_batch_eval(pt_logk);
    time_mark(zkprover_t1);
    cout << "amortized zk eval time: " << time_diff(zkprover_t0, zkprover_t1)/rows << " s\n";

    time_mark(zkverifier_t0);
    bool ok_zkbe = zkpcs.zk_verify_batch_eval(zkcom, pt_logk, zkbep);
    time_mark(zkverifier_t1);
    cout << "amortized zk verifier time: " << time_diff(zkverifier_t0, zkverifier_t1)/rows << " s\n";

    proof_bytes = zkpcs_batch_eval_proof_bytes(zkpcs, zkbep) + Hash::DIGEST_SIZE;
    cout << "amortized zk proof size: " << proof_bytes/1024.0/rows << " KB\n";

    std::cout << "zk_batch_eval verify = " << (ok_zkbe ? "OK" : "FAIL") << "\n";
    if (!ok_zkbe) return;
}


static ZZ ZZ_from_dec(const char* s) {
    ZZ x(INIT_VAL, s);  
    return x;
}


// ---------- MF-PCS benchmark ----------
// field_indices: indices into ScenarioParams::primes[].
//   field_indices[0] is the master field; the rest are the "small" fields.
//   The master field's polynomial is committed, then opened mod each small field.
//
// For CKKS, all primes have the same bit-width, so the choice of master field
// does not affect performance. For BGV, the plain_modulus prime is smaller than
// the coeff primes, so master=coeff vs master=plain gives different performance.

void test_MFPCS(const ScenarioParams& s, const vector<int>& field_indices){
    int F = (int)field_indices.size();

    // -------- build the sub-scenario primes/roots/ext_degs --------
    vector<uint64_t> primes(F);
    vector<uint64_t> root_n(F);
    vector<long> ext_deg(F);
    for (int i = 0; i < F; ++i) {
        int idx = field_indices[i];
        primes[i]  = s.primes[idx];
        root_n[i]  = s.roots[idx];
        ext_deg[i] = s.ext_degs[idx];
    }

    const uint64_t k = s.k;
    const uint64_t num_group = ScenarioParams::num_group;
    const uint64_t n = k * num_group;

    ZZ p_big = ZZ_from_dec("21388131746929558457148622524630525578694983681");
    ZZ root_n_big = ZZ_from_dec("2552036513465421659094212886188056247619425437");

    // row numbers
    const size_t R = s.B;

    // Print header
    bool master_is_plain = (s.plain_index >= 0 && field_indices[0] == s.plain_index);
    cout << "-------- MF-PCS (F=" << F
         << ", master=" << (master_is_plain ? "plain" : "coeff") << ") --------" << endl;
    cout << "master prime = " << primes[0] << ", fields: ";
    for (int i = 0; i < F; ++i) cout << primes[i] << " ";
    cout << endl;

    int logk = (int)log2(k);
    int logR = (int)log2(R);

    // -------- RS encoder --------
    vector<StandardRS_Encoder64> rs(F);
    for(int i = 0; i < F; ++i){
        rs[i].init(primes[i], k, num_group, root_n[i]);
    }

    StandardRS_Encoder_ZZp rs_big;
    rs_big.init(p_big, k, num_group, root_n_big);

    // -------- Random matrix R x k --------
    std::mt19937_64 rng(12345);
    std::uniform_int_distribution<uint64_t> dist(0, primes[0] - 1);

    vector<vector<uint64_t>> M(R, std::vector<uint64_t>(k));
    for (size_t r = 0; r < R; ++r) {
        for (size_t i = 0; i < k; ++i) M[r][i] = dist(rng);
    }

    // -------- commit --------
    RangeProofInfo info;
    {
        int p_bits = (int)NTL::NumBits(primes[0]);
        if(master_is_plain) info.B = std::min(16, p_bits / 2);
        else info.B = std::min(16, p_bits / 3);
        if (info.B < 1) info.B = 1;
    }
    info.C = (NTL::NumBits(primes[0]) + info.B - 1)/ info.B;
    info.range = 1L << info.B;

    MFPCS pcs(primes, ext_deg, rs, p_big, rs_big, info);
    MFProverState st;
    time_mark(commit_t0);
    auto com = pcs.commit(st, M);
    time_mark(commit_t1);

    vector<vector<Fp>> r_vec(F);
    for (int i = 0; i < F; ++i) {
        // Restore NTL context for field i so that zz_p modulus and zz_pE
        // irreducible poly match exactly what MFPCS uses internally.
        pcs.small[i].ctx_p.restore();
        pcs.small[i].ctx_pe.restore();
        
        r_vec[i].resize(logk);
        for (int r = 0; r < logk; ++r) {
            r_vec[i][r] = rand_fp_full_ext(rng, primes[i], ext_deg[i]);
        }
    }

    // -------- batch_eval_whole --------
    time_mark(prover_t0);
    auto be_proof = pcs.batch_eval_whole(com, st, r_vec, info);
    time_mark(prover_t1);

    cout << "amortized prover time: " << time_diff(prover_t0, prover_t1)/R + time_diff(commit_t0, commit_t1)/R << " s\n";

    time_mark(verifier_t0);
    auto verify_be_ok = pcs.verify_batch_eval_whole(com, R, r_vec, info, be_proof);
    time_mark(verifier_t1);
    cout << "amortized verifier time: " << time_diff(verifier_t0, verifier_t1)/R << " s\n";
    
    size_t byte_len = (NTL::NumBits(p_big) + 7) / 8;
    cout << "amortized proof size: " << pcs_batch_eval_whole_amortized_proof_KB(pcs, st, be_proof, byte_len) << " KB\n";

    std::cout << "batch_eval verify = " << (verify_be_ok ? "OK" : "FAIL") << "\n";


    cout << "--------ZK MF-PCS (F=" << F
         << ", master=" << (master_is_plain ? "plain" : "coeff") << ") --------" << endl;
    
    ZK_MFPCS zkpcs(primes, ext_deg, rs, p_big, rs_big, info);
    time_mark(ttp_t0);
    vector<size_t> num_base(F), num_ext(F);
    size_t num_big = 0, num_binary = 0;
    for(int i = 0; i < F; ++i){
        if(i == 0){
            num_base[0] = R * n + k * ext_deg[0];
        }
        else{
            num_base[i] = R * (n - k) + k * ext_deg[i] + zkpcs.Q/2 * R + zkpcs.Q/2 * R;
        }

        num_ext[i] = R;
    }

    const size_t lookup_count = info.C + 1;
    const size_t lex_bits = lex_table_bits(info.C);
    const size_t lex_range = size_t(1) << lex_bits;
    num_big = R * (n - k)                           // zk_commit
          + info.C * (1 + info.range + 5 * (logk + logR) + 5 * info.B) // limb lookups
          + 1 + lex_range + 5 * (logk + logR) + 5 * lex_bits           // lex lookup
          + 1 + lookup_count                                            // vole_mult_proof
          + k + zkpcs.Q/2 * R                                           // zk_single_eval_core
          + zkpcs.Q/2 * R + zkpcs.Q/2 * R + zkpcs.Q/2 * R;                                         
    for(int i = 0; i < F; ++i){
        num_big += 4 * k * ext_deg[i];                   // zk_code_test_core
    }

    for(int i = 0; i < F; ++i){
        auto field_bits = int(log2((double)primes[i])) + 1;
        num_binary += k * ext_deg[i] * (field_bits + 2);
        if(i == 0) num_binary += zkpcs.Q * R * (field_bits + 2);
    }

    size_t num_big_for_rp = R * n + k;
    zkpcs.ttp_init_vole(num_base, num_ext, num_big, num_big_for_rp, num_binary, R);
    time_mark(ttp_t1);
    cout << "amortized preprocessing time: " << time_diff(ttp_t0, ttp_t1)/R << " s\n";

    time_mark(zkcommit_t0);
    ZKMFProverState zk_st;
    ZKMFCommitment zkcom = zkpcs.zk_commit(zk_st, M);
    time_mark(zkcommit_t1);


    time_mark(zk_prove0);
    auto proof = zkpcs.zk_batch_eval(zkcom, zk_st, r_vec);
    time_mark(zk_prove1);
    cout << "amortized zk prover time: " << time_diff(zk_prove0, zk_prove1)/R + time_diff(zkcommit_t0, zkcommit_t1)/R << " s\n";

    time_mark(zk_verify0);
    auto zk_verify_ok = zkpcs.verify_zk_batch_eval(zkcom, R, r_vec, proof);
    time_mark(zk_verify1);
    cout << "amortized zk verifier time: " << time_diff(zk_verify0, zk_verify1)/R << " s\n";
    cout << "amortized zk proof size: " << zkmfpcs_batch_eval_proof_KB(zkpcs, R, proof) << " KB\n";

    std::cout << "zk_batch_eval verify = " << (zk_verify_ok ? "OK" : "FAIL") << "\n";
}

// Convenience wrapper: use the first F primes (indices 0..F-1) with index 0 as master.
void test_MFPCS_first_F(const ScenarioParams& s, int F){
    vector<int> indices(F);
    for (int i = 0; i < F; ++i) indices[i] = i;
    test_MFPCS(s, indices);
}


int main(int argc, char* argv[]){
    if (argc != 2) {
        cout << "Usage: ./test_pcs <scenario>\n";
        cout << "  1  CKKS CM/MVM   (N=8192,  4x48-bit,           4 fields)\n";
        cout << "  2  CKKS NN       (N=4096,  3x36-bit,           3 fields)\n";
        cout << "  3  CKKS LR       (N=16384, 8x48-bit,           8 fields)\n";
        cout << "  4  CKKS CA       (N=16384, 9x48-bit,           9 fields)\n";
        cout << "  5  CKKS CM+NF    (N=8192,  3x48-bit,           3 fields)\n";
        cout << "  6  BGV  CM/MVM   (N=8192,  4x48-bit+plain32,   5 fields)\n";
        cout << "  7  BGV  NN       (N=4096,  3x36-bit+plain32,   4 fields)\n";
        cout << "  8  MF-PCS only   (N=2^14,  8x48-bit,            F=2..8)\n";
        return 1;
    }

    int choice = atoi(argv[1]);
    ScenarioParams s = get_scenario(choice);

    cout << "=== Scenario " << choice << ": " << s.name << " ===\n";
    cout << "k = " << s.k << "\n";
    cout << "All primes: ";
    for (auto p : s.primes) cout << p << " ";
    if (s.plain_index >= 0)
        cout << " (index " << s.plain_index << " is plain_modulus)";
    cout << "\n\n";

    // ---- Scenarios 8: MF-PCS standalone sweep F=2..8 ----
    if (choice == 8) {

        cout << "  B = 2^10: \n";
        s.B = 1L << 10;
        for (int F = 2; F <= 8; ++F) {
            cout << "\n========== F = " << F << " ==========\n";
            test_MFPCS_first_F(s, F);
        }

        cout << "  B = 2^8: \n";
        s.B = 1L << 8;
        for (int F = 2; F <= 8; ++F) {
            cout << "\n========== F = " << F << " ==========\n";
            test_MFPCS_first_F(s, F);
        }

        cout << "  B = 2^6: \n";
        s.B = 1L << 6;
        for (int F = 2; F <= 8; ++F) {
            cout << "\n========== F = " << F << " ==========\n";
            test_MFPCS_first_F(s, F);
        }

        cout << "  B = 2^4: \n";
        s.B = 1L << 4;
        for (int F = 2; F <= 8; ++F) {
            cout << "\n========== F = " << F << " ==========\n";
            test_MFPCS_first_F(s, F);
        }
        return 0;
    }

    // ---- Scenarios 1-7: full PCS + MF-PCS benchmarks ----

    // 1. Standard Brakedown PCS (small field, uses first prime)
    test_PCS_brakedown(s);
    cout << "\n";

    // 2. MF-PCS: run all (F, master_type) combinations needed by this scenario.
    //
    // The PIOP outputs "Total #MF-PCS needs to be invoked for k small fields: N"
    // for each distinct field count k. The MF-PCS performance depends on:
    //   (a) the number of fields F,
    //   (b) the master field's prime size (for BGV: coeff ~48-bit vs plain ~32-bit).
    //
    // For CKKS, all primes have the same bit-width, so the choice of master field
    // does not materially affect performance; we test each needed F once.
    //
    // For BGV, we must separately benchmark master=coeff and master=plain for each F.

    int pi = s.plain_index; // -1 for CKKS

    switch (choice) {
    case 1: {
        // CKKS CM/MVM: only F=4 (all 4 coeff primes)
        test_MFPCS_first_F(s, 4);
        break;
    }
    case 2: {
        // CKKS NN: F=2 and F=3
        // (all primes same size, master field choice doesn't matter)
        for (int F : {2, 3}) {
            cout << "\n";
            test_MFPCS_first_F(s, F);
        }
        break;
    }
    case 3: {
        // CKKS LR: F=2,3,...,8
        for (int F = 2; F <= 8; ++F) {
            cout << "\n";
            test_MFPCS_first_F(s, F);
        }
        break;
    }
    case 4: {
        // CKKS CA: F=3,4,...,9
        for (int F = 3; F <= 9; ++F) {
            cout << "\n";
            test_MFPCS_first_F(s, F);
        }
        break;
    }
    case 5: {
        // CKKS CM+NF: F=2 and F=3
        for (int F : {2, 3}) {
            cout << "\n";
            test_MFPCS_first_F(s, F);
        }
        break;
    }
    case 6: {
        // BGV CM/MVM: primes[0..3]=coeff, primes[4]=plain
        // Needed combinations from PIOP output:
        //   F=4, master=coeff: e.g. {0,1,2,3}
        //   F=4, master=plain: e.g. {4,1,2,3}
        //   F=2, master=coeff: e.g. {0,4}
        cout << "\n";
        test_MFPCS(s, {0, 1, 2, 3});       // F=4, master=coeff
        cout << "\n";
        test_MFPCS(s, {pi, 1, 2, 3});      // F=4, master=plain
        cout << "\n";
        test_MFPCS(s, {0, pi});             // F=2, master=coeff
        break;
    }
    case 7: {
        // BGV NN: primes[0..2]=coeff, primes[3]=plain
        // Needed combinations from PIOP output:
        //   F=3, master=coeff: e.g. {0,1,2}
        //   F=3, master=plain: e.g. {3,1,2}
        //   F=2, master=coeff: e.g. {0,1} or {0,3}
        //   F=2, master=plain: e.g. {3,1}
        cout << "\n";
        test_MFPCS(s, {0, 1, 2});          // F=3, master=coeff
        cout << "\n";
        test_MFPCS(s, {pi, 1, 2});         // F=3, master=plain
        cout << "\n";
        test_MFPCS(s, {0, pi});            // F=2, master=coeff
        cout << "\n";
        test_MFPCS(s, {pi, 0});            // F=2, master=plain
        break;
    }
    default:
        break;
    }

    return 0;
}
