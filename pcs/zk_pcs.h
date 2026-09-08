#pragma once
#include "pcs.h"
#include "range_proof.h"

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

VolePoolBase random_vole_base(long length, Fp& Delta_){
    VolePoolBase res;
    res.Delta = Delta_;
    res.U.resize(length);
    res.T.resize(length);
    res.K.resize(length);

    for(int i = 0; i < length; ++i){
        res.U[i] = random_zz_p().LoopHole();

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
// ZK PCS proof types
// ================================================================
struct ZKCommitment {
    hash_digest root;
    uint32_t rows=0, k=0, n=0, ncols_padded=0;
};

struct ZKCodeTestProof {
    std::vector<Fp> dv;                     // masked v: v - Uv, len k
    std::vector<uint32_t> queried_cols;     // Q
    std::vector<uint64_t> opened_cols_flat; // opened masked columns Ctilde[:,c], len Q*rows
    MerkleMultiProof merkle_proof;
    hash_digest hd_p_check;                 // hash over pcheck vector
};

struct ZKBatchEvalProof {
    std::vector<Fp> devals;      // masked evals: eval - Ueval, len rows
    ZKCodeTestProof ct;          // zk code test on r0
    Fp tag_zero;                 // single Fp tag for (t1 - t2)
};

// ================================================================
// ZK PCS core
// ================================================================
struct ZK_PCS_Brakedown {
    uint64_t p;
    StandardRS_Encoder64 rs;

    long ext_deg=0;
    NTL::zz_pX irr;

    // committed state
    uint32_t rows=0, k=0, n=0, Npad=0;
    std::vector<uint64_t> message_flat; // rows*k
    std::vector<uint64_t> encoded_flat; // rows*n
    std::vector<uint64_t> encoded_masked_flat; // rows*n = C - Uc

    std::vector<hash_digest> merkle_tree;
    hash_digest root;

    // Delta in Fp
    Fp Delta;

    VolePoolBase basePool;
    VolePoolExt  extPool;

    // Keep track of which VOLE slices were consumed by the last commit/code_test/batch_eval on each side.
    // In real deployment prover & verifier are separate processes; here we keep both pointers.
    size_t base_commit_start = 0; // start offset of Uc slice in basePool arrays for current commitment

    ZK_PCS_Brakedown(uint64_t p_, const StandardRS_Encoder64& rs_, const NTL::zz_pX& irr_)
        : p(p_), rs(rs_), irr(irr_)
    {
        NTL::zz_p::init((long)p);
        NTL::zz_pE::init(irr);
        ext_deg = NTL::deg(irr);
        if (ext_deg <= 0) throw std::runtime_error("bad irr poly");
    }

    // ---------------- TTP initialize VOLE pools ----------------
    void ttp_init_vole(size_t num_base, size_t num_ext, uint64_t seed=12345) {
        std::mt19937_64 rng(seed);
        std::uniform_int_distribution<uint64_t> dist(0, p-1);

        // Delta random in Fp
        Delta = random_zz_pE();

        basePool = random_vole_base(num_base, Delta);
        extPool = random_vole_ext(num_ext, Delta);
    }

    // ---------------- zk_commit ----------------
    ZKCommitment zk_commit(const std::vector<std::vector<uint64_t>>& M_rows_k) {
        if (M_rows_k.empty()) throw std::runtime_error("zk_commit: empty");
        rows = (uint32_t)M_rows_k.size();
        k = rs.k;
        n = rs.n;
        if (k==0 || n==0) throw std::runtime_error("zk_commit: bad params");

        // build real message + encoded
        message_flat.assign((size_t)rows*k, 0);
        encoded_flat.assign((size_t)rows*n, 0);
        std::vector<uint64_t> parity((size_t)(n-k), 0);
        for (uint32_t r=0;r<rows;++r) {
            if (M_rows_k[r].size() != k) throw std::runtime_error("zk_commit: row size mismatch");
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), message_flat.data() + (size_t)r*k);

            uint64_t* row_ptr = encoded_flat.data() + (size_t)r*n;
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), row_ptr);
            rs.encode_part_packed_inplace(M_rows_k[r].data(), parity.data());
            std::copy(parity.begin(), parity.end(), row_ptr + k);
        }

        // consume Uc slice (rows*n) on both prover and verifier side
        size_t need = (size_t)rows * (size_t)n;
        if (basePool.ptrP + need > basePool.U.size()) throw std::runtime_error("zk_commit: not enough base VOLE");
        if (basePool.ptrV + need > basePool.K.size()) throw std::runtime_error("zk_commit: not enough base VOLE (verifier)");

        base_commit_start = basePool.ptrP; // same as ptrV before increment if in sync

        // masked encoded: Ctilde = C - U
        encoded_masked_flat.resize((size_t)rows*n);
        for (size_t i=0;i<need;++i) {
            uint64_t c = encoded_flat[i] % p;
            uint64_t u = basePool.U[basePool.ptrP + i] % p;
            encoded_masked_flat[i] = (c >= u) ? (c - u) : (c + p - u);
        }

        basePool.ptrP += need;
        basePool.ptrV += need;

        // Merkle commit on masked columns
        Npad = next_pow2_u32(n);
        std::vector<hash_digest> leaves((size_t)Npad);
        std::vector<uint64_t> colbuf(rows);

        for (uint32_t c=0;c<Npad;++c) {
            if (c >= n) { leaves[c] = hash_digest(); continue; }
            for (uint32_t r=0;r<rows;++r) colbuf[r] = encoded_masked_flat[(size_t)r*n + c];
            emp::Hash::hash_once(leaves[c].h, colbuf.data(), (size_t)rows*sizeof(uint64_t));
        }

        merkle_tree.assign(2*(size_t)Npad, hash_digest());
        build_merkle_tree_1based(leaves.data(), Npad, merkle_tree.data());
        root = merkle_tree[1];

        ZKCommitment com;
        com.root = root;
        com.rows=rows; com.k=k; com.n=n; com.ncols_padded=Npad;
        return com;
    }

    // ---------------- zk_code_test (prover) ----------------
    ZKCodeTestProof zk_code_test(const std::vector<Fp>& r_vec) {
        if (rows == 0) throw std::runtime_error("zk_code_test: call zk_commit first");
        if (r_vec.size() != rows) throw std::runtime_error("zk_code_test: r size mismatch");

        // v = r^T M — hoist scalar to improve cache locality
        std::vector<Fp> v(k, Fp(0));
        for (uint32_t rr=0; rr<rows; ++rr) {
            const uint64_t* Mrow = message_flat.data() + (size_t)rr*k;
            const Fp& r_rr = r_vec[rr];
            for (uint32_t j=0;j<k;++j) v[j] += r_rr * Mrow[j];
        }

        // consume Uv slice length k
        if (extPool.ptrP + k > extPool.U.size()) throw std::runtime_error("zk_code_test: not enough ext VOLE (Uv)");
        size_t uv_start = extPool.ptrP;

        // dv = v - Uv (send dv)
        ZKCodeTestProof proof;
        proof.dv.resize(k);
        for (uint32_t j=0;j<k;++j) proof.dv[j] = v[j] - extPool.U[uv_start + j];

        extPool.ptrP += k;

        // FS sample columns from H(dv)
        std::vector<long> dv_ser;
        serialize_fp_vec_coeffs(dv_ser, proof.dv, ext_deg);
        uint64_t seed = hash_to_u64(dv_ser.data(), dv_ser.size()*sizeof(long));
        std::mt19937_64 rng(seed);

        double delta = 0.5 * (1.0 - rs.rate);
        int Q = (int)std::ceil(128.0 / (-std::log2(1.0 - delta)));
        Q = std::max(0, std::min(Q, (int)n));

        std::vector<uint32_t> perm(n);
        for (uint32_t i=0;i<n;++i) perm[i]=i;
        for (int i=0;i<Q;++i) {
            std::uniform_int_distribution<uint32_t> dist((uint32_t)i, n-1);
            uint32_t j = dist(rng);
            std::swap(perm[(size_t)i], perm[j]);
        }
        perm.resize(Q);
        std::sort(perm.begin(), perm.end());

        proof.queried_cols = perm;
        proof.opened_cols_flat.resize((size_t)Q * rows);
        for (int qi=0; qi<Q; ++qi) {
            uint32_t c = perm[(size_t)qi];
            for (uint32_t rr=0; rr<rows; ++rr)
                proof.opened_cols_flat[(size_t)qi*rows + rr] = encoded_masked_flat[(size_t)rr*n + c];
        }
        proof.merkle_proof = merkle_open_multi_1based(merkle_tree.data(), Npad, proof.queried_cols);

        // compute prover pcheck hash:
        // need T_base (tags for Uc) for each queried column, and T_vprime (RS of tags for Uv)
        std::vector<Fp> T_vprime;
        {
            std::vector<Fp> T_uv(k);
            for (uint32_t j=0;j<k;++j) T_uv[j] = extPool.T[uv_start + j];
            rs_encode_fp_vector_coeffwise(rs, p, ext_deg, T_uv, T_vprime);
        }

        std::vector<Fp> pcheck(Q, Fp(0));
        for (int qi=0; qi<Q; ++qi) {
            uint32_t c = perm[(size_t)qi];
            Fp acc = Fp(0);
            for (uint32_t rr=0; rr<rows; ++rr) {
                size_t off = base_commit_start + (size_t)rr*n + c;
                acc += r_vec[rr] * basePool.T[off];
            }
            pcheck[(size_t)qi] = acc - T_vprime[c];
        }

        std::vector<long> pcheck_ser;
        serialize_fp_vec_coeffs(pcheck_ser, pcheck, ext_deg);
        emp::Hash::hash_once(proof.hd_p_check.h, pcheck_ser.data(), pcheck_ser.size()*sizeof(long));

        return proof;
    }

    // ---------------- zk_verify_code_test (verifier) ----------------
    bool zk_verify_code_test(const ZKCommitment& com,
                             const std::vector<Fp>& r_vec,
                             const ZKCodeTestProof& proof)
    {
        if (com.rows != rows || com.k != k || com.n != n || com.ncols_padded != Npad) return false;
        if (r_vec.size() != rows) return false;
        if (proof.dv.size() != k) return false;

        size_t Q = proof.queried_cols.size();
        if (proof.opened_cols_flat.size() != Q * (size_t)rows) return false;

        // 1) Merkle verify on masked columns
        std::vector<hash_digest> leaf_hashes(Q);
        for (size_t qi=0; qi<Q; ++qi) {
            const uint64_t* colptr = proof.opened_cols_flat.data() + qi*rows;
            emp::Hash::hash_once(leaf_hashes[qi].h, colptr, (size_t)rows*sizeof(uint64_t));
        }
        if (!merkle_verify_multi_1based(com.root, com.ncols_padded, proof.queried_cols, leaf_hashes, proof.merkle_proof))
            return false;

        // 2) consume verifier's Uv slice (length k) corresponding to prover's use in this call
        if (extPool.ptrV + k > extPool.K.size()) return false;
        size_t uv_start = extPool.ptrV;
        vector<Fp> K_uv(k);
        for (uint32_t j=0;j<k;++j){
            K_uv[j] = extPool.K[uv_start + j] + proof.dv[j] * extPool.Delta;
        } 
        extPool.ptrV += k;

        // 3) compute K_vprime
        std::vector<Fp> K_vprime;
        {
            rs_encode_fp_vector_coeffwise(rs, p, ext_deg, K_uv, K_vprime);
        }

        // 4) compute vcheck[c] = <r, (K_base + Δ*Ctilde)> - K_vprime
        std::vector<Fp> vcheck(Q, Fp(0));
        for (size_t qi=0; qi<Q; ++qi) {
            uint32_t c = proof.queried_cols[qi];
            const uint64_t* colptr = proof.opened_cols_flat.data() + qi*rows;

            Fp acc = Fp(0);
            for (uint32_t rr=0; rr<rows; ++rr) {
                size_t off = base_commit_start + (size_t)rr*n + c;
                Fp term = basePool.K[off] + Delta * colptr[rr];
                acc += r_vec[rr] * term;
            }
            vcheck[qi] = acc - K_vprime[c];
        }

        std::vector<long> vcheck_ser;
        serialize_fp_vec_coeffs(vcheck_ser, vcheck, ext_deg);
        hash_digest hd_v;
        emp::Hash::hash_once(hd_v.h, vcheck_ser.data(), vcheck_ser.size()*sizeof(long));

        return equals(hd_v, proof.hd_p_check);
    }

    // ---------------- zk_batch_eval (prover) ----------------
    ZKBatchEvalProof zk_batch_eval(const std::vector<Fp>& pt_logk) {
        if (rows == 0) throw std::runtime_error("zk_batch_eval: call zk_commit first");
        int logk=0; while ((1u<<logk) < k) ++logk;
        int logR=0; while ((1u<<logR) < rows) ++logR;
        if ((1u<<logk) != k) throw std::runtime_error("zk_batch_eval: k not power of two");
        if ((1u<<logR) != rows) throw std::runtime_error("zk_batch_eval: rows not power of two");
        if ((int)pt_logk.size() != logk) throw std::runtime_error("zk_batch_eval: pt size mismatch");

        // r1
        std::vector<Fp> r1 = build_r1_msb(pt_logk);

        // evals clear and masked
        if (extPool.ptrP + rows > extPool.U.size()) throw std::runtime_error("zk_batch_eval: not enough ext VOLE (Ueval)");
        size_t ueval_start = extPool.ptrP;

        std::vector<Fp> evals(rows, Fp(0));
        ZKBatchEvalProof out;
        out.devals.resize(rows);

        for (uint32_t rr=0; rr<rows; ++rr) {
            const uint64_t* Mrow = message_flat.data() + (size_t)rr*k;
            Fp acc = Fp(0);
            for (uint32_t j=0;j<k;++j) acc += Mrow[j] * r1[j];
            evals[rr] = acc;
            out.devals[rr] = acc - extPool.U[ueval_start + rr];
        }
        extPool.ptrP += rows;

        // FS from H(devals) -> rprime -> r0 (MSB)
        std::vector<long> devals_ser;
        serialize_fp_vec_coeffs(devals_ser, out.devals, ext_deg);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), devals_ser.data(), devals_ser.size() * sizeof(long));
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<Fp> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_zz_pE();
        }
        std::vector<Fp> r0(rows);
        dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, Fp(1));

        // run zk_code_test on r0 (consumes Uv and uses base tags/keys bound to commitment)
        out.ct = zk_code_test(r0);

        // Final tag check for t1-t2:
        // For this out.ct.dv, the corresponding Uv tags are exactly the extPool.T slice consumed inside zk_code_test call.
        // But zk_code_test advanced extPool.ptrP by k already. So the slice is [extPool.ptrP - k .. extPool.ptrP).
        size_t uv_used_start = extPool.ptrP - (size_t)k;

        // tag(t1)
        Fp tag_t1 = Fp(0);
        for (uint32_t j=0;j<k;++j) {
            tag_t1 += extPool.T[uv_used_start + j] * r1[j];
        }

        // tag(t2) using Ueval slice used above: [ueval_start .. ueval_start+rows)
        Fp tag_t2 = Fp(0);
        for (uint32_t i=0;i<rows;++i) {
            tag_t2 += extPool.T[ueval_start + i] * r0[i];
        }

        out.tag_zero = tag_t1 - tag_t2;
        return out;
    }

    // ---------------- zk_verify_batch_eval (verifier) ----------------
    bool zk_verify_batch_eval(const ZKCommitment& com,
                              const std::vector<Fp>& pt_logk,
                              const ZKBatchEvalProof& proof)
    {
        if (proof.devals.size() != rows) return false;

        int logk=0; while ((1u<<logk) < k) ++logk;
        int logR=0; while ((1u<<logR) < rows) ++logR;
        if ((1u<<logk) != k) return false;
        if ((1u<<logR) != rows) return false;
        if ((int)pt_logk.size() != logk) return false;

        // r1
        std::vector<Fp> r1 = build_r1_msb(pt_logk);

        // FS from H(devals) -> rprime -> r0
        std::vector<long> devals_ser;
        serialize_fp_vec_coeffs(devals_ser, proof.devals, ext_deg);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), devals_ser.data(), devals_ser.size() * sizeof(long));
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<Fp> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_zz_pE();
        }
        std::vector<Fp> r0(rows);
        dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, Fp(1));

        if (extPool.ptrV + rows > extPool.K.size()) return false;
        size_t ueval_start = extPool.ptrV;
        extPool.ptrV += rows;

        // verify zk_code_test(r0) (this consumes Uv slice next)
        size_t uv_start_before = extPool.ptrV; // remember where Uv slice begins
        // verify zk_code_test(r0) (consumes verifier Uv slice internally)
        if (!zk_verify_code_test(com, r0, proof.ct)) return false;

        // Compute key(t1) and key(t2):
        // key(t1) = sum_j K_uv[j]*r1[j]
        // key(t2) = sum_i K_ueval[i]*r0[i]
        const vector<Fp>& dv = proof.ct.dv;
        const vector<Fp>& deval = proof.devals;
        Fp key_t1 = Fp(0);
        for (uint32_t j=0;j<k;++j) {
            Fp tmp_fp = extPool.K[uv_start_before + j] + dv[j] * Delta;
            key_t1 += tmp_fp * r1[j];
        }

        Fp key_t2 = Fp(0);
        for (uint32_t i=0;i<rows;++i){
            Fp tmp_fp = extPool.K[ueval_start + i] + deval[i] * Delta;
            key_t2 += tmp_fp * r0[i];
        } 

        Fp key_zero = key_t1 - key_t2;

        // Check prover's tag_zero == key_zero
        // If tag_zero = key_zero - Δ*(t1-t2), equality implies t1==t2 (since Δ != 0 with overwhelming prob).
        if (proof.tag_zero != key_zero) return false;

        return true;
    }
};



static inline size_t zkpcs_code_test_proof_bytes(const ZK_PCS_Brakedown& pcs,
                                               const ZKCodeTestProof& pf,
                                               bool include_merkle_idx = false)
{
    const size_t FpB = fp_bytes_fixed(pcs.p, pcs.ext_deg);
    const size_t base_bytes = base_field_bytes_from_p(pcs.p);

    size_t bytes = 0;

    // dv: k field elements in extension
    bytes += (size_t)pcs.k * FpB;

    // opened columns data: Q*rows, each element < p, use compact encoding
    bytes += pf.opened_cols_flat.size() * base_bytes;

    // Merkle multiproof siblings
    bytes += merkle_multiproof_bytes(pf.merkle_proof, include_merkle_idx);

    // hd_p_check
    bytes += Hash::DIGEST_SIZE;

    return bytes;
}

static inline size_t zkpcs_batch_eval_proof_bytes(const ZK_PCS_Brakedown& pcs,
                                                const ZKBatchEvalProof& pf,
                                                bool include_merkle_idx = false)
{
    const size_t FpB = fp_bytes_fixed(pcs.p, pcs.ext_deg);

    size_t bytes = 0;
    bytes += (pf.devals.size() + 1) * FpB; // rows Fp, and a single mactag
    bytes += zkpcs_code_test_proof_bytes(pcs, pf.ct, include_merkle_idx);
    return bytes;
}

// ================================================================
// ZK PCS over a big field
// ================================================================

struct ZKPCSCodeTestProof_ZZp {
    vector<ZZ_p> v;                     // length k, this will not be revealed to the verifier
    vector<ZZ_p> d_v;                     // length k
    vector<uint32_t> queried_cols;     // length Q, sorted
    vector<ZZ_p> opened_cols_flat; // length Q*rows, each column stored contiguous
    MerkleMultiProof merkle_proof;
    hash_digest hd_p_check;
};

struct ZKPCSEvalProof_ZZp {
    ZZ_p eval, tag_eval; 
    ZKPCSCodeTestProof_ZZp ct;
};


struct ZK_PCS_Brakedown_ZZp {
    ZZ p;
    StandardRS_Encoder_ZZp rs;

    long ext_deg = 0;
    zz_pX irr;

    // committed state
    uint32_t rows=0, k=0, n=0, Npad=0;
    vector<ZZ_p> message_flat; // rows*k
    //vector<ZZ_p> encoded_flat; // rows*n
    vector<ZZ_p> encoded_masked_flat; // rows*n
    vector<hash_digest> merkle_tree; // 2*Npad
    hash_digest root;

    // VOLE
    ZZ_p Delta;

    mutable VolePoolZZp volepool;

    // Keep track of which VOLE slices were consumed by the last commit/code_test/batch_eval on each side.
    // In real deployment prover & verifier are separate processes; here we keep both pointers.
    size_t base_commit_start = 0; // start offset of Uc slice in basePool arrays for current commitment


    ZK_PCS_Brakedown_ZZp(ZZ& p_, const StandardRS_Encoder_ZZp& rs_)
        : p(p_), rs(rs_)
    {
        NTL::ZZ_p::init(p);
    }

    void ttp_init_vole(size_t num_vole, uint64_t seed=12345) {
        NTL::ZZ_p::init(p);

        // Delta random in Fp
        Delta = random_ZZ_p();

        volepool = random_vole_ZZp(num_vole, Delta);
    }

    void ttp_init_vole(size_t num_vole, ZZ_p& Delta_, uint64_t seed=12345) {
        NTL::ZZ_p::init(p);

        // Delta random in Fp
        Delta = Delta_;

        volepool = random_vole_ZZp(num_vole, Delta);
    }

    void assign_vole(VolePoolZZp& volepool_, ZZ_p& Delta_){
        NTL::ZZ_p::init(p);

        Delta = Delta_;
        volepool = volepool_;
    }


    void init_from_commitment(const ZKCommitment& com) {
        rows = com.rows;
        k = com.k;
        n = com.n;
        Npad = com.ncols_padded;
        root = com.root;
    }


    ZKCommitment zk_commit(const std::vector<ZZ_p>& M_flat_, const long& rows_) {
        if (M_flat_.empty()) throw std::runtime_error("zk_commit: empty");
        rows = rows_;
        k = rs.k;
        n = rs.n;
        if (M_flat_.size() != k * rows) throw std::runtime_error("zk_commit: bad row length");

        // build real message + encoded
        message_flat = M_flat_;
        //encoded_flat.resize((size_t)rows * n);
        encoded_masked_flat.resize((size_t)rows*n);
        std::vector<ZZ_p> parity((size_t)(n - k));

        for (uint32_t r=0;r<rows;++r) {
            ZZ_p* row_ptr = encoded_masked_flat.data() + (size_t)r * n;
            std::copy(M_flat_.data() + r * k, M_flat_.data() + (r + 1) * k, row_ptr);

            rs.encode_part_packed_inplace(M_flat_.data() + r * k, parity.data());
            std::copy(parity.begin(), parity.end(), row_ptr + k);
        }

        // consume Uc slice (rows*n) on both prover and verifier side
        size_t need = (size_t)rows * (size_t)n;
        if (volepool.ptrP + need > volepool.U.size()) throw std::runtime_error("zk_commit: not enough base VOLE");
        
        base_commit_start = volepool.ptrP; // same as ptrV before increment if in sync

        // masked encoded: Ctilde = C - U
        for (size_t i=0;i<need;++i) {
            sub(encoded_masked_flat[i], encoded_masked_flat[i], volepool.U[volepool.ptrP + i]);
        }
        volepool.ptrP += need;
        volepool.ptrV += need;

        // Merkle commit on masked columns
        Npad = next_pow2_u32(n);
        std::vector<hash_digest> leaves((size_t)Npad);
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;

        std::vector<uint8_t> col_bytes;
        col_bytes.reserve(rows * byte_len);

        for (uint32_t c=0;c<Npad;++c) {
            if (c >= n) {
                leaves[c] = hash_digest(); // zero padding leaf
                continue;
            }
            col_bytes.clear();
            for (size_t r = 0; r < rows; ++r) {
                append_ZZp_fixed_bytes(col_bytes, encoded_masked_flat[r * n + (size_t)c], byte_len);
            }
            Hash::hash_once(leaves[c].h, col_bytes.data(), col_bytes.size());
        }

        merkle_tree.assign(2 * (size_t)Npad, hash_digest());
        build_merkle_tree_1based(leaves.data(), Npad, merkle_tree.data());
        root = merkle_tree[1];

        ZKCommitment com;
        com.root = root;
        com.rows = rows;
        com.k = k;
        com.n = n;
        com.ncols_padded = Npad;
        return com;
    }

    ZKPCSCodeTestProof_ZZp zk_prove_code_test(const std::vector<ZZ_p>& r_vec) const {
        if (rows == 0) throw std::runtime_error("zk_prove_code_test: call commit first");
        if (r_vec.size() != rows) throw std::runtime_error("zk_prove_code_test: r size mismatch");

        // v = r^T M — hoist scalar to improve cache locality
        ZKPCSCodeTestProof_ZZp proof;
        proof.v.resize(k, ZZ_p(0));
        for (uint32_t rr=0; rr<rows; ++rr) {
            const ZZ_p* Mrow = message_flat.data() + (size_t)rr * k;
            const ZZ_p& r_rr = r_vec[rr];
            for (uint32_t j=0;j<k;++j)
                proof.v[j] += r_rr * Mrow[j];
        }

        // consume Uv slice length k
        if (volepool.ptrP + k > volepool.U.size()) throw std::runtime_error("zk_code_test: not enough ext VOLE (Uv)");
        size_t uv_start = volepool.ptrP;

        // dv = v - Uv (send dv)
        proof.d_v.resize(k);
        for (uint32_t j=0;j<k;++j) proof.d_v[j] = proof.v[j] - volepool.U[uv_start + j];

        volepool.ptrP += k;

        // FS: sample Q columns from H(d_v)
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;
        std::vector<uint8_t> dv_ser;
        serialize_ZZp_vec_coeffs(dv_ser, proof.d_v, byte_len);
        uint64_t seed = hash_to_u64(dv_ser.data(), dv_ser.size());
        std::mt19937_64 rng(seed);

        double delta = 0.5 * (1.0 - rs.rate);
        int Q = (int)std::ceil(128.0 / (-std::log2(1.0 - delta)));
        Q = std::max(0, std::min(Q, (int)n));

        std::vector<uint32_t> perm(n);
        for (uint32_t i=0;i<n;++i) perm[i]=i;
        for (int i=0;i<Q;++i) {
            std::uniform_int_distribution<uint32_t> dist((uint32_t)i, n-1);
            uint32_t j = dist(rng);
            std::swap(perm[(size_t)i], perm[j]);
        }
        perm.resize(Q);
        std::sort(perm.begin(), perm.end());

        
        proof.queried_cols = perm;
        proof.opened_cols_flat.resize((size_t)Q * rows);

        for (int qi=0; qi<Q; ++qi) {
            uint32_t c = perm[(size_t)qi];
            for (uint32_t rr=0; rr<rows; ++rr) {
                proof.opened_cols_flat[(size_t)qi * rows + rr] = encoded_masked_flat[(size_t)rr * n + c];
            }
        }

        proof.merkle_proof = merkle_open_multi_1based(merkle_tree.data(), Npad, proof.queried_cols);

        // compute prover pcheck hash:
        // need T_base (tags for Uc) for each queried column, and T_vprime (RS of tags for Uv)
        std::vector<ZZ_p> T_vprime(n);
        const size_t parity_len = n - k;
        std::vector<NTL::ZZ_p> parity(parity_len);
        {
            // std::vector<ZZ_p> T_uv(k);
            // for (uint32_t j=0;j<k;++j) T_uv[j] = volepool.T[uv_start + j];
            auto T_uv = & volepool.T[uv_start];
            rs.encode_part_packed_inplace(T_uv, parity.data());
            for (size_t j = 0; j < k; ++j) T_vprime[j] = T_uv[j];
            for (size_t i = 0; i < parity_len; ++i) T_vprime[k + i] = parity[i];
        }

        std::vector<ZZ_p> pcheck(Q, ZZ_p(0));
        for (int qi=0; qi<Q; ++qi) {
            uint32_t c = perm[(size_t)qi];
            ZZ_p acc = ZZ_p(0);
            for (uint32_t rr=0; rr<rows; ++rr) {
                size_t off = base_commit_start + (size_t)rr*n + c;
                acc += r_vec[rr] * volepool.T[off];
            }
            pcheck[(size_t)qi] = acc - T_vprime[c];
        }

        std::vector<uint8_t> pcheck_ser;
        serialize_ZZp_vec_coeffs(pcheck_ser, pcheck, byte_len);
        emp::Hash::hash_once(proof.hd_p_check.h, pcheck_ser.data(), pcheck_ser.size());

        return proof;
    }

    bool zk_verify_code_test(const ZKCommitment& com,
                          const std::vector<ZZ_p>& r_vec,
                          const ZKPCSCodeTestProof_ZZp& proof) const
    {
        if (com.rows != rows || com.k != k || com.n != n || com.ncols_padded != Npad) return false;
        if (r_vec.size() != rows) return false;
        if (proof.d_v.size() != k) return false;

        size_t Q = proof.queried_cols.size();
        if (proof.opened_cols_flat.size() != Q * (size_t)rows) return false;

        // 1) verify Merkle multiproof
        std::vector<hash_digest> leaf_hashes(Q);
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;
        std::vector<uint8_t> col_bytes;
        col_bytes.reserve(rows * byte_len);
        for (size_t qi=0; qi<Q; ++qi) {
            const ZZ_p* colptr = proof.opened_cols_flat.data() + qi * (size_t)rows;
            col_bytes.clear();
            for (size_t rrow = 0; rrow < rows; ++rrow) {
                append_ZZp_fixed_bytes(col_bytes, colptr[rrow], byte_len);
            }

            hash_digest leaf;
            emp::Hash::hash_once(leaf_hashes[qi].h, col_bytes.data(), col_bytes.size());
        }
        if (!merkle_verify_multi_1based(com.root, com.ncols_padded, proof.queried_cols, leaf_hashes, proof.merkle_proof))
            return false;

        // 2) RS encode K_v -> K_vprime over ZZp
        size_t uv_start = volepool.ptrV;
        auto K_uv = &volepool.K[uv_start]; // K_uv is assigned to volepool.K
        for (uint32_t j=0;j<k;++j){
            K_uv[j] = volepool.K[uv_start + j] + proof.d_v[j] * Delta;
        } 
        volepool.ptrV += k;

        std::vector<ZZ_p> K_vprime(n);
        const size_t parity_len = n - k;
        std::vector<NTL::ZZ_p> parity(parity_len);
        rs.encode_part_packed_inplace(K_uv, parity.data());
        // systematic part is msg
        for (size_t j = 0; j < k; ++j) K_vprime[j] = K_uv[j];
        for (size_t i = 0; i < parity_len; ++i) K_vprime[k + i] = parity[i];
        

        // 3) compute vcheck[c] = <r, (K_base + Δ*Ctilde)> - K_vprime
        std::vector<ZZ_p> vcheck(Q, ZZ_p(0));
        for (size_t qi=0; qi<Q; ++qi) {
            uint32_t c = proof.queried_cols[qi];
            if (c >= n) return false;

            const ZZ_p* colptr = proof.opened_cols_flat.data() + qi * (size_t)rows;
            ZZ_p ip;
            for (uint32_t rr=0; rr<rows; ++rr){
                size_t off = base_commit_start + (size_t)rr*n + c;
                ZZ_p term = volepool.K[off] + Delta * colptr[rr];
                ip += r_vec[rr] * term;
            }
                
            vcheck[qi] = ip - K_vprime[c];
        }

        std::vector<uint8_t> vcheck_ser;
        serialize_ZZp_vec_coeffs(vcheck_ser, vcheck, byte_len);
        hash_digest hd_v;
        emp::Hash::hash_once(hd_v.h, vcheck_ser.data(), vcheck_ser.size());

        return equals(hd_v, proof.hd_p_check);
    }

    ZKPCSEvalProof_ZZp zk_prove_eval(const vector<ZZ_p>& s_logkR) const{
        if (rows == 0) throw std::runtime_error("zk_prove_eval: call commit first");
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("zk_prove_eval: k not power of two");
        if ((1u << logR) != rows) throw std::runtime_error("zk_prove_eval: rows not power of two");
        if ((int)s_logkR.size() != logk + logR) throw std::runtime_error("zk_prove_eval: s_logkR size mismatch");

        // (1) dfs -> s1 + s0
        vector<ZZ_p> s0(rows, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            // first logR entries -> s0, next logk entries -> s1
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];

            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)rows);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        // (2) code_test(s0)
        ZKPCSEvalProof_ZZp out;
        out.ct = this->zk_prove_code_test(s0);
        
        // (3) eval and its mactag
        out.eval = ZZ_p(0);
        for (size_t j = 0; j < k; ++j) out.eval += out.ct.v[j] * s1[j];
        // For this out.ct.dv, the corresponding Uv tags are exactly the volepool.T slice consumed inside zk_code_test call.
        // But zk_code_test advanced volepool.ptrP by k already. So the slice is [volepool.ptrP - k .. volepool.ptrP).
        size_t uv_used_start = volepool.ptrP - (size_t)k;
        auto mactag_v = &volepool.T[uv_used_start];
        out.tag_eval = ZZ_p(0);
        for (size_t j = 0; j < k; ++j) out.tag_eval += mactag_v[j] * s1[j];

        return out;
    }

    bool zk_verify_eval(const ZKCommitment& com,
                           const std::vector<ZZ_p>& s_logkR,
                           const ZKPCSEvalProof_ZZp& proof,
                           ZZ_p& key_eval) const
    {
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != rows) return false;
        if ((int)s_logkR.size() != logk + logR) return false;

        // (1) dfs -> s1 + s0
        vector<ZZ_p> s0(rows, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            // first logR entries -> s0, next logk entries -> s1
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];

            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)rows);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        // (2) verify code_test(s0)
        if (!zk_verify_code_test(com, s0, proof.ct)) return false;

        // (3) obtain the mackey of eval
        size_t uv_used_start = volepool.ptrV - (size_t)k;
        auto mackey_v = &volepool.K[uv_used_start];
        key_eval = ZZ_p(0);
        for (size_t j = 0; j < k; ++j) key_eval += mackey_v[j] * s1[j];

        return true;
    }
};
