#pragma once
#include <cstdint>
#include <vector>
#include <stdexcept>
#include <algorithm>

#include <NTL/vec_vec_lzz_pE.h>
#include <NTL/lzz_pXFactoring.h>
#include <NTL/lzz_pX.h>

#include "tools.h" 
#include "emp-tool/emp-tool.h"

using namespace NTL;

#define time_mark(x) auto x = chrono::high_resolution_clock::now()
#define time_diff(start, end) (chrono::duration_cast<chrono::duration<double>>(end - start).count())


using Fp = NTL::zz_pE;

// -------------------- Helpers --------------------
static inline uint64_t hash_to_u64(const void* data, size_t nbytes) {
    unsigned char d[emp::Hash::DIGEST_SIZE];
    emp::Hash::hash_once(d, data, nbytes);
    uint64_t seed = 0;
    std::memcpy(&seed, d, 8);
    return seed;
}

// base uint64 -> Fp
static inline Fp lift_u64_to_Fp(uint64_t a_mod_p) {
    NTL::zz_p aa = NTL::to_zz_p((long)a_mod_p);
    Fp out;
    NTL::conv(out, aa);
    return out;
}

// serialize vector<Fp> deterministically by coefficients (fixed ext_deg)
static inline void serialize_fp_vec_coeffs(std::vector<long>& out,
                                           const std::vector<Fp>& v,
                                           long ext_deg)
{
    out.clear();
    out.reserve(v.size() * (size_t)ext_deg);
    for (auto &x : v) {
        const NTL::zz_pX& rx = NTL::rep(x);
        for (long i = 0; i < ext_deg; ++i) out.push_back(NTL::rep(NTL::coeff(rx, i)));
    }
}

// Fp -> coeff vector (uint64) length ext_deg
static inline void fp_to_coeffs_u64(std::vector<uint64_t>& coeffs, const Fp& x,
                                    long ext_deg, uint64_t p)
{
    coeffs.assign((size_t)ext_deg, 0);
    const NTL::zz_pX& rx = NTL::rep(x);
    for (long i = 0; i < ext_deg; ++i) {
        long ci = NTL::rep(NTL::coeff(rx, i));
        coeffs[(size_t)i] = (uint64_t)ci % p;
    }
}

// coeffs -> Fp
static inline Fp coeffs_u64_to_fp(const uint64_t* c, long ext_deg, uint64_t p) {
    NTL::zz_pX poly;
    poly.rep.SetLength(ext_deg);
    for (long i = 0; i < ext_deg; ++i) poly.rep[i] = NTL::to_zz_p((long)(c[i] % p));
    poly.normalize();
    Fp x; NTL::conv(x, poly);
    return x;
}

static inline size_t base_field_bytes_from_p(uint64_t p) {
    // p fits in uint64, use NTL::ZZ to compute bitlen robustly
    NTL::ZZ P = NTL::ZZ((long)p);
    long bits = NTL::NumBits(P);
    return (size_t)((bits + 7) / 8);
}

static inline size_t fp_bytes_fixed(uint64_t p, long ext_deg) {
    return base_field_bytes_from_p(p) * (size_t)ext_deg;
}

// -------------------------- Generic DFS for multilinear "eq" vector --------------------------
// Computes all 2^logN weights from logN challenges rlog[0..logN-1] using standard MLE basis:
// weights[b] = Π_t (b_t ? r_t : (1-r_t)).
// This matches your dfs_* usage pattern.
template <typename T, typename Add, typename Mul, typename Sub, typename One>
static inline void dfs_mle(
    T* out, const T* rlog, int logN, int N,
    Add add, Mul mul, Sub sub, One one)
{
    // iterative: start with [1], then expand by multiplying by (1-r) and r
    vector<T> cur(1, one());
    for (int t = 0; t < logN; ++t) {
        vector<T> nxt(cur.size() * 2);
        T rt = rlog[t];
        T omt = sub(one(), rt);
        for (size_t i = 0; i < cur.size(); ++i) {
            nxt[2*i]   = mul(cur[i], omt);
            nxt[2*i+1] = mul(cur[i], rt);
        }
        cur.swap(nxt);
    }
    if ((int)cur.size() != N) throw std::runtime_error("dfs_mle: size mismatch");
    for (int i = 0; i < N; ++i) out[i] = cur[(size_t)i];
}

// Convenience wrappers for zz_pE and ZZ_p
static inline void dfs_fpE(Fp* out, const Fp* rlog, int logN, int N) {
    auto add = [](const Fp& a, const Fp& b){ return a + b; };
    auto mul = [](const Fp& a, const Fp& b){ return a * b; };
    auto sub = [](const Fp& a, const Fp& b){ return a - b; };
    auto one = [](){ return NTL::to_zz_pE(1); };
    dfs_mle<Fp>(out, rlog, logN, N, add, mul, sub, one);
}

static inline void dfs_ZZp(ZZ_p* out, const ZZ_p* rlog, int logN, int N) {
    auto add = [](const ZZ_p& a, const ZZ_p& b){ return a + b; };
    auto mul = [](const ZZ_p& a, const ZZ_p& b){ return a * b; };
    auto sub = [](const ZZ_p& a, const ZZ_p& b){ return a - b; };
    auto one = [](){ return ZZ_p(1); };
    dfs_mle<ZZ_p>(out, rlog, logN, N, add, mul, sub, one);
}


// -------------------- MSB fold MLE eval --------------------
static inline Fp multilinear_eval_fp_msb(const std::vector<Fp>& evals,
                                         const std::vector<Fp>& pt_logk)
{
    int ell = (int)pt_logk.size();
    if ((int)evals.size() != (1 << ell)) throw std::runtime_error("multilinear_eval_fp_msb: size mismatch");
    std::vector<Fp> buf = evals;
    for (int i = 0; i < ell; i++) {
        int h = (int)buf.size() / 2;
        for (int j = 0; j < h; j++)
            buf[j] += (buf[h + j] - buf[j]) * pt_logk[i];
        buf.resize(h);
    }
    return buf[0];
}

// -------------------- MSB DFS weights --------------------
// pt[0] controls the first split => MSB
static void dfs_weights_fp_msb(Fp* out,
                               const Fp* pt, int ell,
                               int size, int depth,
                               const Fp& val)
{
    if (size == 1) { *out = val; return; }
    int idx = depth;
    dfs_weights_fp_msb(out, pt, ell, size/2, depth+1, val * (Fp(1) - pt[idx])); // bit=0
    dfs_weights_fp_msb(out + size/2, pt, ell, size/2, depth+1, val * pt[idx]); // bit=1
}

static inline std::vector<Fp> build_r1_msb(const std::vector<Fp>& pt_logk) {
    int ell = (int)pt_logk.size();
    int k = 1 << ell;
    std::vector<Fp> r1(k);
    dfs_weights_fp_msb(r1.data(), pt_logk.data(), ell, k, 0, Fp(1));
    return r1;
}

// -------------------- RS encode over Fp via coefficient-wise RS over base field --------------------
static inline void rs_encode_fp_vector_coeffwise(
    const StandardRS_Encoder64& rs,
    uint64_t p, long ext_deg,
    const std::vector<Fp>& msg_k,
    std::vector<Fp>& out_n)
{
    uint32_t k = rs.k;
    uint32_t n = rs.n;
    if (msg_k.size() != k) throw std::runtime_error("rs_encode_fp_vector_coeffwise: msg size mismatch");
    out_n.assign(n, Fp(0));

    std::vector<uint64_t> coeffs_flat((size_t)n * (size_t)ext_deg, 0);
    std::vector<uint64_t> msg_coeff(k), parity_coeff(n - k);
    std::vector<uint64_t> tmp;

    for (long t = 0; t < ext_deg; ++t) {
        for (uint32_t j = 0; j < k; ++j) {
            fp_to_coeffs_u64(tmp, msg_k[j], ext_deg, p);
            msg_coeff[j] = tmp[(size_t)t];
        }
        rs.encode_part_packed_inplace(msg_coeff.data(), parity_coeff.data());
        for (uint32_t j = 0; j < k; ++j) coeffs_flat[(size_t)j * ext_deg + (size_t)t] = msg_coeff[j];
        for (uint32_t i = 0; i < n - k; ++i) coeffs_flat[(size_t)(k + i) * ext_deg + (size_t)t] = parity_coeff[i];
    }
    for (uint32_t i = 0; i < n; ++i)
        out_n[i] = coeffs_u64_to_fp(&coeffs_flat[(size_t)i * ext_deg], ext_deg, p);
}

// ================================================================
// PCS (Brakedown style, small base field, challenges in zz_pE)
// ================================================================
struct PCSCommitment {
    hash_digest root;
    uint32_t rows=0, k=0, n=0, ncols_padded=0;
};

struct PCSCodeTestProof {
    std::vector<Fp> v;                     // length k
    std::vector<uint32_t> queried_cols;     // length Q, sorted
    std::vector<uint64_t> opened_cols_flat; // length Q*rows, each column stored contiguous
    MerkleMultiProof merkle_proof;
};

struct PCSBatchEvalProof {
    std::vector<Fp> evals; // length rows
    PCSCodeTestProof ct;
};

struct PCS_Brakedown {
    uint64_t p;
    StandardRS_Encoder64 rs;

    long ext_deg = 0;
    NTL::zz_pX irr;

    // committed state
    uint32_t rows=0, k=0, n=0, Npad=0;
    std::vector<uint64_t> message_flat; // rows*k
    std::vector<uint64_t> encoded_flat; // rows*n
    std::vector<hash_digest> merkle_tree; // 2*Npad
    hash_digest root;

    PCS_Brakedown(uint64_t p_, const StandardRS_Encoder64& rs_, const NTL::zz_pX& irr_)
        : p(p_), rs(rs_), irr(irr_)
    {
        NTL::zz_p::init((long)p);
        NTL::zz_pE::init(irr);
        ext_deg = NTL::deg(irr);
        if (ext_deg <= 0) throw std::runtime_error("bad irr poly");
    }

    PCSCommitment commit(const std::vector<std::vector<uint64_t>>& M_rows_k) {
        if (M_rows_k.empty()) throw std::runtime_error("commit: empty");
        rows = (uint32_t)M_rows_k.size();
        k = rs.k;
        n = rs.n;
        if (k == 0 || n == 0) throw std::runtime_error("commit: bad k/n");
        for (uint32_t r=0;r<rows;++r) if (M_rows_k[r].size() != k) throw std::runtime_error("commit: row size mismatch");

        message_flat.assign((size_t)rows * k, 0);
        encoded_flat.assign((size_t)rows * n, 0);
        std::vector<uint64_t> parity((size_t)(n - k), 0);

        for (uint32_t r=0;r<rows;++r) {
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), message_flat.data() + (size_t)r * k);
            uint64_t* row_ptr = encoded_flat.data() + (size_t)r * n;
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), row_ptr);
            rs.encode_part_packed_inplace(M_rows_k[r].data(), parity.data());
            std::copy(parity.begin(), parity.end(), row_ptr + k);

            // for(uint32_t j=0;j<k;++j){
            //     message_fp_flat[r*k+j] = lift_u64_to_Fp(message_flat[r*k+j]);
            // }
        }


        Npad = next_pow2_u32(n);

        std::vector<hash_digest> leaves((size_t)Npad);
        std::vector<uint64_t> colbuf(rows);

        for (uint32_t c=0;c<Npad;++c) {
            if (c >= n) { leaves[c] = hash_digest(); continue; }
            for (uint32_t r=0;r<rows;++r) colbuf[r] = encoded_flat[(size_t)r * n + c];
            emp::Hash::hash_once(leaves[c].h, colbuf.data(), (size_t)rows * sizeof(uint64_t));
        }

        merkle_tree.assign(2 * (size_t)Npad, hash_digest());
        build_merkle_tree_1based(leaves.data(), Npad, merkle_tree.data());
        root = merkle_tree[1];

        PCSCommitment com;
        com.root = root;
        com.rows = rows;
        com.k = k;
        com.n = n;
        com.ncols_padded = Npad;
        return com;
    }

    // ---------------- Prover: code_test(r) ----------------
    PCSCodeTestProof prove_code_test(const std::vector<Fp>& r_vec) const {
        if (rows == 0) throw std::runtime_error("prove_code_test: call commit first");
        if (r_vec.size() != rows) throw std::runtime_error("prove_code_test: r size mismatch");

        // v = r^T M (Fp) — hoist scalar to improve cache locality
        std::vector<Fp> v(k, Fp(0));
        for (uint32_t rr=0; rr<rows; ++rr) {
            const uint64_t* Mrow = message_flat.data() + (size_t)rr * k;
            const Fp& r_rr = r_vec[rr];
            for (uint32_t j=0;j<k;++j)
                v[j] += r_rr * Mrow[j];
        }

        // FS: sample Q columns from H(v)
        std::vector<long> v_ser;
        serialize_fp_vec_coeffs(v_ser, v, ext_deg);
        uint64_t seed = hash_to_u64(v_ser.data(), v_ser.size() * sizeof(long));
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

        PCSCodeTestProof proof;
        proof.v = v;
        proof.queried_cols = perm;
        proof.opened_cols_flat.resize((size_t)Q * rows);

        for (int qi=0; qi<Q; ++qi) {
            uint32_t c = perm[(size_t)qi];
            for (uint32_t rr=0; rr<rows; ++rr) {
                proof.opened_cols_flat[(size_t)qi * rows + rr] = encoded_flat[(size_t)rr * n + c];
            }
        }

        proof.merkle_proof = merkle_open_multi_1based(merkle_tree.data(), Npad, proof.queried_cols);
        return proof;
    }

    // ---------------- Verifier: verify_code_test ----------------
    bool verify_code_test(const PCSCommitment& com,
                          const std::vector<Fp>& r_vec,
                          const PCSCodeTestProof& proof) const
    {
        if (com.rows != rows || com.k != k || com.n != n || com.ncols_padded != Npad) return false;
        if (r_vec.size() != rows) return false;
        if (proof.v.size() != k) return false;

        size_t Q = proof.queried_cols.size();
        if (proof.opened_cols_flat.size() != Q * (size_t)rows) return false;

        // 1) verify Merkle multiproof
        std::vector<hash_digest> leaf_hashes(Q);
        for (size_t qi=0; qi<Q; ++qi) {
            const uint64_t* colptr = proof.opened_cols_flat.data() + qi * (size_t)rows;
            emp::Hash::hash_once(leaf_hashes[qi].h, colptr, (size_t)rows * sizeof(uint64_t));
        }
        if (!merkle_verify_multi_1based(com.root, com.ncols_padded, proof.queried_cols, leaf_hashes, proof.merkle_proof))
            return false;

        // 2) RS encode v -> vprime over Fp using coefficient-wise RS over base
        std::vector<Fp> vprime;
        rs_encode_fp_vector_coeffwise(rs, p, ext_deg, proof.v, vprime);
        if (vprime.size() != n) return false;

        // 3) for each queried col: check <r, col> == vprime[col]
        for (size_t qi=0; qi<Q; ++qi) {
            uint32_t c = proof.queried_cols[qi];
            if (c >= n) return false;

            const uint64_t* colptr = proof.opened_cols_flat.data() + qi * (size_t)rows;
            Fp ip = Fp(0);
            for (uint32_t rr=0; rr<rows; ++rr)
                ip += r_vec[rr] * colptr[rr];

            if (ip != vprime[c]) return false;
        }
        return true;
    }

    // ---------------- Prover: batch_eval(pt_logk) ----------------
    PCSBatchEvalProof prove_batch_eval(const std::vector<Fp>& pt_logk) const {
        if (rows == 0) throw std::runtime_error("prove_batch_eval: call commit first");
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("prove_batch_eval: k not power of two");
        if ((1u << logR) != rows) throw std::runtime_error("prove_batch_eval: rows not power of two");
        if ((int)pt_logk.size() != logk) throw std::runtime_error("prove_batch_eval: pt_logk size mismatch");

        // 1) DFS -> r1 (length k), MSB
        std::vector<Fp> r1 = build_r1_msb(pt_logk);

        // 2) evals[row] = <M[row], r1>
        PCSBatchEvalProof out;
        out.evals.resize(rows);

        for (uint32_t rr=0; rr<rows; ++rr) {
            const uint64_t* Mrow = message_flat.data() + (size_t)rr * k;
            Fp acc = Fp(0);
            for (uint32_t j=0; j<k; ++j)
                acc += Mrow[j] * r1[j];
            out.evals[rr] = acc;
        }

        // 3) FS: sample rprime (length logR) from H(evals), then DFS -> r0 (length rows), MSB
        std::vector<long> eval_ser;
        serialize_fp_vec_coeffs(eval_ser, out.evals, ext_deg);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), eval_ser.data(), eval_ser.size() * sizeof(long));
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<Fp> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_zz_pE();
        }

        std::vector<Fp> r0(rows);
        dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, Fp(1));

        // 4) code_test(r0)
        out.ct = prove_code_test(r0);
        return out;
    }

    // ---------------- Verifier: verify_batch_eval ----------------
    bool verify_batch_eval(const PCSCommitment& com,
                           const std::vector<Fp>& pt_logk,
                           const PCSBatchEvalProof& proof) const
    {
        if (proof.evals.size() != rows) return false;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != rows) return false;
        if ((int)pt_logk.size() != logk) return false;

        // 1) rebuild r1 from pt_logk (MSB)
        std::vector<Fp> r1 = build_r1_msb(pt_logk);

        // 2) FS rebuild rprime from H(evals) then dfs -> r0 (MSB)
        std::vector<long> eval_ser;
        serialize_fp_vec_coeffs(eval_ser, proof.evals, ext_deg);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), eval_ser.data(), eval_ser.size() * sizeof(long));
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<Fp> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_zz_pE();
        }

        std::vector<Fp> r0(rows);
        dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, Fp(1));

        // 3) verify code_test(r0)
        if (!verify_code_test(com, r0, proof.ct)) return false;

        // 4) binding check: <v, r1> == <r0, evals>
        Fp t1 = Fp(0);
        for (uint32_t j=0;j<k;++j) t1 += proof.ct.v[j] * r1[j];

        Fp t2 = Fp(0);
        for (uint32_t rr=0; rr<rows; ++rr) t2 += r0[rr] * proof.evals[rr];

        return (t1 == t2);
    }
};


static inline size_t pcs_code_test_proof_bytes(const PCS_Brakedown& pcs,
                                               const PCSCodeTestProof& pf,
                                               bool include_merkle_idx = false)
{
    const size_t FpB = fp_bytes_fixed(pcs.p, pcs.ext_deg);
    const size_t base_bytes = base_field_bytes_from_p(pcs.p);

    size_t bytes = 0;

    // v: k field elements in extension
    bytes += (size_t)pcs.k * FpB;

    // opened columns data: Q*rows, each element < p, use compact encoding
    bytes += pf.opened_cols_flat.size() * base_bytes;

    // Merkle multiproof siblings
    bytes += merkle_multiproof_bytes(pf.merkle_proof, include_merkle_idx);

    return bytes;
}

// ---- BatchEval proof bytes ----
// Count: evals (rows Fp) + code_test_proof
static inline size_t pcs_batch_eval_proof_bytes(const PCS_Brakedown& pcs,
                                                const PCSBatchEvalProof& pf,
                                                bool include_merkle_idx = false)
{
    const size_t FpB = fp_bytes_fixed(pcs.p, pcs.ext_deg);

    size_t bytes = 0;
    bytes += pf.evals.size() * FpB; // rows Fp
    bytes += pcs_code_test_proof_bytes(pcs, pf.ct, include_merkle_idx);
    return bytes;
}



// ================================================================
//  PCS (over a big field)
// ================================================================

// -------------------------- Helpers: fixed-bytes for ZZ_p --------------------------
static inline void append_ZZp_fixed_bytes(vector<uint8_t>& out, const ZZ_p& x, size_t byte_len) {
    ZZ repx = NTL::rep(x);
    size_t old = out.size();
    out.resize(old + byte_len);
    BytesFromZZ(out.data() + old, repx, (long)byte_len);
}

static inline ZZ_p read_ZZp_fixed_bytes(const uint8_t* in, size_t byte_len) {
    ZZ z = ZZFromBytes(in, (long)byte_len);
    return NTL::conv<ZZ_p>(z);
}

static inline void serialize_ZZp_vec_coeffs(std::vector<uint8_t>& out,
                                           const std::vector<ZZ_p>& v, size_t byte_len)
{
    out.clear();
    for (auto &x : v) {
        append_ZZp_fixed_bytes(out, x, byte_len);
    }
}


static void dfs_weights_ZZp_msb(ZZ_p* out,
                               const ZZ_p* pt, int ell,
                               int size, int depth,
                               const ZZ_p& val)
{
    if (size == 1) { *out = val; return; }
    int idx = depth;
    dfs_weights_ZZp_msb(out, pt, ell, size/2, depth+1, val * (ZZ_p(1) - pt[idx])); // bit=0
    dfs_weights_ZZp_msb(out + size/2, pt, ell, size/2, depth+1, val * pt[idx]); // bit=1
}

static inline std::vector<ZZ_p> build_r1_ZZp_msb(const std::vector<ZZ_p>& pt_logk) {
    int ell = (int)pt_logk.size();
    int k = 1 << ell;
    std::vector<ZZ_p> r1(k);
    dfs_weights_ZZp_msb(r1.data(), pt_logk.data(), ell, k, 0, ZZ_p(1));
    return r1;
}

static inline ZZ_p multilinear_eval_ZZp_msb(const std::vector<ZZ_p>& evals,
                                         const std::vector<ZZ_p>& pt_logk)
{
    int ell = (int)pt_logk.size();
    if ((int)evals.size() != (1 << ell)) throw std::runtime_error("multilinear_eval_ZZp_msb: size mismatch");
    std::vector<ZZ_p> buf = evals;
    for (int i = 0; i < ell; i++) {
        int h = (int)buf.size() / 2;
        for (int j = 0; j < h; j++)
            buf[j] += (buf[h + j] - buf[j]) * pt_logk[i];
        buf.resize(h);
    }
    return buf[0];
}

struct PCSCodeTestProof_ZZp {
    std::vector<ZZ_p> v;                     // length k
    std::vector<uint32_t> queried_cols;     // length Q, sorted
    std::vector<ZZ_p> opened_cols_flat; // length Q*rows, each column stored contiguous
    MerkleMultiProof merkle_proof;
};

struct PCSBatchEvalProof_ZZp {
    std::vector<ZZ_p> evals; // length rows
    PCSCodeTestProof_ZZp ct;
};

struct PCSEvalProof_ZZp {
    ZZ_p eval; 
    PCSCodeTestProof_ZZp ct;
};

struct PCS_Brakedown_ZZp {
    ZZ p;
    StandardRS_Encoder_ZZp rs;

    long ext_deg = 0;
    NTL::zz_pX irr;

    // committed state
    uint32_t rows=0, k=0, n=0, Npad=0;
    std::vector<ZZ_p> message_flat; // rows*k
    std::vector<ZZ_p> encoded_flat; // rows*n
    std::vector<hash_digest> merkle_tree; // 2*Npad
    hash_digest root;

    PCS_Brakedown_ZZp(ZZ& p_, const StandardRS_Encoder_ZZp& rs_)
        : p(p_), rs(rs_)
    {
        NTL::ZZ_p::init(p);
    }

    PCSCommitment commit(const std::vector<std::vector<ZZ_p>>& M_rows_k) {
        if (M_rows_k.empty()) throw std::runtime_error("commit: empty");
        rows = (uint32_t)M_rows_k.size();
        k = rs.k;
        n = rs.n;
        if (k == 0 || n == 0) throw std::runtime_error("commit: bad k/n");

        message_flat.resize((size_t)rows * k);
        encoded_flat.resize((size_t)rows * n);
        // Pre-allocate parity buffer outside the loop to avoid repeated allocation
        std::vector<ZZ_p> parity((size_t)(n - k));

        for (uint32_t r=0;r<rows;++r) {
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), message_flat.data() + (size_t)r * k);
            ZZ_p* row_ptr = encoded_flat.data() + (size_t)r * n;
            std::copy(M_rows_k[r].begin(), M_rows_k[r].end(), row_ptr);
            rs.encode_part_packed_inplace(M_rows_k[r].data(), parity.data());
            std::copy(parity.begin(), parity.end(), row_ptr + k);
        }


        Npad = next_pow2_u32(n);

        std::vector<hash_digest> leaves((size_t)Npad);
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;

        // Pre-allocate column buffer with exact size to avoid reallocations
        std::vector<uint8_t> col_bytes;
        col_bytes.reserve(rows * byte_len);

        for (uint32_t c=0;c<Npad;++c) {
            if (c >= n) {
                leaves[c] = hash_digest(); // zero padding leaf
                continue;
            }
            col_bytes.clear();
            for (size_t r = 0; r < rows; ++r) {
                append_ZZp_fixed_bytes(col_bytes, encoded_flat[r * n + (size_t)c], byte_len);
            }
            Hash::hash_once(leaves[c].h, col_bytes.data(), col_bytes.size());
        }

        merkle_tree.assign(2 * (size_t)Npad, hash_digest());
        build_merkle_tree_1based(leaves.data(), Npad, merkle_tree.data());
        root = merkle_tree[1];

        PCSCommitment com;
        com.root = root;
        com.rows = rows;
        com.k = k;
        com.n = n;
        com.ncols_padded = Npad;
        return com;
    }

    void init_from_commitment(const PCSCommitment& com) {
        rows = com.rows;
        k = com.k;
        n = com.n;
        Npad = com.ncols_padded;
        root = com.root;
    }


    PCSCommitment commit(const std::vector<ZZ_p>& M_flat_, const long& rows_) {
        if (M_flat_.empty()) throw std::runtime_error("commit: empty");
        rows = rows_;
        k = rs.k;
        n = rs.n;
        if (M_flat_.size() != k * rows) throw std::runtime_error("commit: bad row length");

        message_flat = M_flat_;
        encoded_flat.resize((size_t)rows * n);
        // Pre-allocate parity buffer outside the loop to avoid repeated allocation
        std::vector<ZZ_p> parity((size_t)(n - k));

        for (uint32_t r=0;r<rows;++r) {
            ZZ_p* row_ptr = encoded_flat.data() + (size_t)r * n;
            std::copy(M_flat_.data() + r * k, M_flat_.data() + (r + 1) * k, row_ptr);

            rs.encode_part_packed_inplace(M_flat_.data() + r * k, parity.data());
            std::copy(parity.begin(), parity.end(), row_ptr + k);
        }


        Npad = next_pow2_u32(n);

        std::vector<hash_digest> leaves((size_t)Npad);
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;

        // Pre-allocate column buffer to avoid repeated reallocations
        std::vector<uint8_t> col_bytes;
        col_bytes.reserve(rows * byte_len);

        for (uint32_t c=0;c<Npad;++c) {
            if (c >= n) {
                leaves[c] = hash_digest(); // zero padding leaf
                continue;
            }
            col_bytes.clear();
            for (size_t r = 0; r < rows; ++r) {
                append_ZZp_fixed_bytes(col_bytes, encoded_flat[r * n + (size_t)c], byte_len);
            }
            Hash::hash_once(leaves[c].h, col_bytes.data(), col_bytes.size());
        }

        merkle_tree.assign(2 * (size_t)Npad, hash_digest());
        build_merkle_tree_1based(leaves.data(), Npad, merkle_tree.data());
        root = merkle_tree[1];

        PCSCommitment com;
        com.root = root;
        com.rows = rows;
        com.k = k;
        com.n = n;
        com.ncols_padded = Npad;
        return com;
    }

    // ---------------- Prover: code_test(r) ----------------
    PCSCodeTestProof_ZZp prove_code_test(const std::vector<ZZ_p>& r_vec) const {
        if (rows == 0) throw std::runtime_error("prove_code_test: call commit first");
        if (r_vec.size() != rows) throw std::runtime_error("prove_code_test: r size mismatch");

        // v = r^T M 
        PCSCodeTestProof_ZZp proof;
        proof.v.assign(k, ZZ_p(0));
        // Hoist scalar to improve cache locality: process row-by-row with local accumulator
        for (uint32_t rr=0; rr<rows; ++rr) {
            const ZZ_p* Mrow = message_flat.data() + (size_t)rr * k;
            const ZZ_p& r_rr = r_vec[rr];
            for (uint32_t j=0;j<k;++j)
                proof.v[j] += r_rr * Mrow[j];
        }

        // FS: sample Q columns from H(v)
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;
        std::vector<uint8_t> v_ser;
        serialize_ZZp_vec_coeffs(v_ser, proof.v, byte_len);
        uint64_t seed = hash_to_u64(v_ser.data(), v_ser.size());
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
                proof.opened_cols_flat[(size_t)qi * rows + rr] = encoded_flat[(size_t)rr * n + c];
            }
        }

        proof.merkle_proof = merkle_open_multi_1based(merkle_tree.data(), Npad, proof.queried_cols);
        return proof;
    }

    // ---------------- Verifier: verify_code_test ----------------
    bool verify_code_test(const PCSCommitment& com,
                          const std::vector<ZZ_p>& r_vec,
                          const PCSCodeTestProof_ZZp& proof) const
    {
        if (com.rows != rows || com.k != k || com.n != n || com.ncols_padded != Npad) return false;
        if (r_vec.size() != rows) return false;
        if (proof.v.size() != k) return false;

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

        // 2) RS encode v -> vprime over ZZp
        std::vector<ZZ_p> vprime(n);
        const size_t parity_len = n - k;
        std::vector<NTL::ZZ_p> parity(parity_len);
        rs.encode_part_packed_inplace(proof.v.data(), parity.data());
        // systematic part is msg
        for (size_t j = 0; j < k; ++j) vprime[j] = proof.v[j];
        for (size_t i = 0; i < parity_len; ++i) vprime[k + i] = parity[i];
        

        // 3) for each queried col: check <r, col> == vprime[col]
        for (size_t qi=0; qi<Q; ++qi) {
            uint32_t c = proof.queried_cols[qi];
            if (c >= n) return false;

            const ZZ_p* colptr = proof.opened_cols_flat.data() + qi * (size_t)rows;
            ZZ_p ip;
            for (uint32_t rr=0; rr<rows; ++rr)
                ip += r_vec[rr] * colptr[rr];

            if (ip != vprime[c]) return false;
        }
        return true;
    }

    // ---------------- Prover: batch_eval(pt_logk) ----------------
    PCSBatchEvalProof_ZZp prove_batch_eval(const std::vector<ZZ_p>& pt_logk) const {
        if (rows == 0) throw std::runtime_error("prove_batch_eval: call commit first");
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("prove_batch_eval: k not power of two");
        if ((1u << logR) != rows) throw std::runtime_error("prove_batch_eval: rows not power of two");
        if ((int)pt_logk.size() != logk) throw std::runtime_error("prove_batch_eval: pt_logk size mismatch");

        // 1) DFS -> r1 (length k), MSB
        std::vector<ZZ_p> r1 = build_r1_ZZp_msb(pt_logk);

        // 2) evals[row] = <M[row], r1>
        PCSBatchEvalProof_ZZp out;
        out.evals.resize(rows);

        for (uint32_t rr=0; rr<rows; ++rr) {
            const ZZ_p* Mrow = message_flat.data() + (size_t)rr * k;
            ZZ_p acc = ZZ_p(0);
            for (uint32_t j=0; j<k; ++j)
                acc += Mrow[j] * r1[j];
            out.evals[rr] = acc;
        }

        // 3) FS: sample rprime (length logR) from H(evals), then DFS -> r0 (length rows), MSB
        std::vector<uint8_t> eval_ser;
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;
        serialize_ZZp_vec_coeffs(eval_ser, out.evals, byte_len);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), eval_ser.data(), eval_ser.size());
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<ZZ_p> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_ZZ_p();
        }

        std::vector<ZZ_p> r0(rows);
        dfs_weights_ZZp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, ZZ_p(1));

        // 4) code_test(r0)
        out.ct = prove_code_test(r0);
        return out;
    }

    // ---------------- Verifier: verify_batch_eval ----------------
    bool verify_batch_eval(const PCSCommitment& com,
                           const std::vector<ZZ_p>& pt_logk,
                           const PCSBatchEvalProof_ZZp& proof) const
    {
        if (proof.evals.size() != rows) return false;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != rows) return false;
        if ((int)pt_logk.size() != logk) return false;

        // 1) rebuild r1 from pt_logk (MSB)
        std::vector<ZZ_p> r1 = build_r1_ZZp_msb(pt_logk);

        // 2) FS rebuild rprime from H(evals) then dfs -> r0 (MSB)
        std::vector<uint8_t> eval_ser;
        const size_t byte_len = (NTL::NumBits(p) + 7) / 8;
        serialize_ZZp_vec_coeffs(eval_ser, proof.evals, byte_len);
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), eval_ser.data(), eval_ser.size());
        SetSeed(prg_seed.data(), prg_seed.size());

        std::vector<ZZ_p> rprime(logR);
        for (int i=0;i<logR;++i) {
            rprime[i] = random_ZZ_p();
        }

        std::vector<ZZ_p> r0(rows);
        dfs_weights_ZZp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, ZZ_p(1));

        // 3) verify code_test(r0)
        if (!verify_code_test(com, r0, proof.ct)) return false;

        // 4) binding check: <v, r1> == <r0, evals>
        ZZ_p t1 = ZZ_p(0), t2 = ZZ_p(0);
        for (uint32_t j=0;j<k;++j) t1 += proof.ct.v[j] * r1[j];

        for (uint32_t rr=0; rr<rows; ++rr) t2 += r0[rr] * proof.evals[rr];

        return (t1 == t2);
    }

    // ---------------- Prover: eval(pt_logkR) ----------------
    PCSEvalProof_ZZp prove_eval(const vector<ZZ_p>& s_logkR) const{
        if (rows == 0) throw std::runtime_error("prove_eval: call commit first");
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < rows) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("prove_eval: k not power of two");
        if ((1u << logR) != rows) throw std::runtime_error("prove_eval: rows not power of two");
        if ((int)s_logkR.size() != logk + logR) throw std::runtime_error("prove_eval: s_logkR size mismatch");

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
        PCSEvalProof_ZZp out;
        out.ct = this->prove_code_test(s0);

        // (3) eval = <s0, out.ct.v>
        out.eval = NTL::ZZ_p(0);
        for (int j = 0; j < k; ++j) out.eval += out.ct.v[(size_t)j] * s1[(size_t)j];

        return out;
    }

    // ---------------- Verifier: eval(pt_logkR) ----------------
    bool verify_eval(const PCSCommitment& com,
                           const std::vector<ZZ_p>& s_logkR,
                           const PCSEvalProof_ZZp& proof) const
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
        if (!verify_code_test(com, s0, proof.ct)) return false;

        // (3) check the evaluations
        ZZ_p eval = ZZ_p(0);
        for (int j = 0; j < k; ++j) eval += proof.ct.v[(size_t)j] * s1[(size_t)j];

        return (eval == proof.eval);
    }

};



static inline size_t pcs_code_test_proof_bytes(uint32_t k,
                                               const PCSCodeTestProof_ZZp& pf, size_t& byte_len,
                                               bool include_merkle_idx = false)
{
    size_t bytes = 0;

    // v: k field elements
    bytes += k * byte_len;

    // opened columns data: Q*rows
    bytes += pf.opened_cols_flat.size() * byte_len;

    // Merkle multiproof siblings
    bytes += merkle_multiproof_bytes(pf.merkle_proof, include_merkle_idx);

    return bytes;
}

static inline size_t pcs_eval_proof_bytes(uint32_t k,
                                                const PCSEvalProof_ZZp& pf, size_t& byte_len,
                                                bool include_merkle_idx = false)
{
    size_t bytes = 0;
    bytes += byte_len; 
    bytes += pcs_code_test_proof_bytes(k, pf.ct, byte_len, include_merkle_idx);
    return bytes;
}
