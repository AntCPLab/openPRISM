#pragma once
#include "zk_pcs.h"


// -------------------------- Helpers: FS seeding via SetSeed --------------------------
static inline void setseed_from_bytes(const unsigned char* data, size_t n) {
    // NTL expects unsigned char* seed
    NTL::SetSeed(data, (long)n);
}

static inline void setseed_from_hash(const vector<uint8_t>& transcript) {
    vector<unsigned char> seed(32, 0);
    emp::Hash::hash_once(seed.data(), transcript.data(), transcript.size());
    setseed_from_bytes(seed.data(), seed.size());
}

// -------------------------- Helpers: serialize instance for FS --------------------------
static inline void fs_append_u64(vector<uint8_t>& tr, uint64_t x) {
    for (int i = 0; i < 8; ++i) tr.push_back((uint8_t)((x >> (8*i)) & 0xff));
}
static inline void fs_append_u32(vector<uint8_t>& tr, uint32_t x) {
    for (int i = 0; i < 4; ++i) tr.push_back((uint8_t)((x >> (8*i)) & 0xff));
}
static inline void fs_append_hash(vector<uint8_t>& tr, const hash_digest& h) {
    tr.insert(tr.end(), h.h, h.h + emp::Hash::DIGEST_SIZE);
}

// Serialize zz_pE element as coeff vector (u64 mod p) into transcript
static inline void fs_append_fp(vector<uint8_t>& tr, const Fp& x, long r, uint64_t p) {
    vector<uint64_t> coeff;
    fp_to_coeffs_u64(coeff, x, r, p);
    for (long i = 0; i < r; ++i) fs_append_u64(tr, coeff[(size_t)i]);
}

// Serialize ZZ_p element as fixed bytes into transcript
static inline void fs_append_ZZp(vector<uint8_t>& tr, const ZZ_p& x, size_t byte_len) {
    vector<uint8_t> tmp;
    tmp.reserve(byte_len);
    append_ZZp_fixed_bytes(tmp, x, byte_len);
    tr.insert(tr.end(), tmp.begin(), tmp.end());
}

static inline std::vector<Fp> w_coeffs_to_fp_vec(const std::vector<uint64_t>& w_coeffs, long r, uint64_t p, uint32_t k) {
    if (w_coeffs.size() != (size_t)k * (size_t)r) throw std::runtime_error("w_coeffs_to_fp_vec: size mismatch");
    std::vector<Fp> w(k);
    for (uint32_t j = 0; j < k; ++j) {
        w[j] = coeffs_u64_to_fp(&w_coeffs[(size_t)j*(size_t)r], r, p);
    }
    return w;
}

static inline void serialize_fp_vec_coeffs_u64(std::vector<uint64_t>& out,
                                               const std::vector<Fp>& v,
                                               long ext_deg, uint64_t p)
{
    out.clear();
    out.reserve(v.size() * (size_t)ext_deg);
    std::vector<uint64_t> tmp;
    for (auto& x : v) {
        fp_to_coeffs_u64(tmp, x, ext_deg, p);
        out.insert(out.end(), tmp.begin(), tmp.end());
    }
}

static inline void r0_fpE_to_r_all_u64(std::vector<uint64_t>& r_all_i,
                                       const std::vector<Fp>& r0,
                                       long ext_deg, uint64_t p)
{
    r_all_i.assign(r0.size() * (size_t)ext_deg, 0);
    std::vector<uint64_t> coeff;
    for (size_t row = 0; row < r0.size(); ++row) {
        fp_to_coeffs_u64(coeff, r0[row], ext_deg, p);
        for (long t = 0; t < ext_deg; ++t) {
            r_all_i[row*(size_t)ext_deg + (size_t)t] = coeff[(size_t)t];
        }
    }
}

static inline std::vector<ZZ_p> dfs_r0_from_seed_ZZp(int logR, uint32_t rows) {
    std::vector<ZZ_p> rprime(logR);
    for (int t=0; t<logR; ++t) rprime[t] = NTL::random_ZZ_p();
    std::vector<ZZ_p> r0(rows);
    dfs_weights_ZZp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, ZZ_p(1)); 
    return r0;
}


// Codes used by the public per-limb comparison tables.
static constexpr uint64_t RANGE_LT = 0;
static constexpr uint64_t RANGE_EQ = 1;
static constexpr uint64_t RANGE_GT = 2;

static inline uint64_t public_limb_u64(uint64_t value, int B,
                                       int limb_index) {
    if (B <= 0 || B > 32) LogicError("B must be in [1,32]");
    if (limb_index < 0) LogicError("limb index must be non-negative");
    const ZZ mask = (ZZ(1) << B) - 1;
    return conv<unsigned long>((ZZ(value) >> ((long)B * limb_index)) & mask);
}

struct LexRangeWitnessZZp {
    vector<vector<ZZ_p>> limbs;       // C base-2^B limbs of v
    vector<vector<ZZ_p>> comparison;  // C values in {LT, EQ, GT}
    vector<ZZ_p> packed_comparison;   // sum_i comparison[i] * 3^i
};

static inline uint64_t pow3_u64(int exponent) {
    uint64_t result = 1;
    for (int i = 0; i < exponent; ++i) {
        if (result > UINT64_MAX / 3) LogicError("too many comparison limbs");
        result *= 3;
    }
    return result;
}

static inline int lex_table_bits(int limb_count) {
    const uint64_t code_space = pow3_u64(limb_count);
    int bits = 0;
    uint64_t range = 1;
    while (range < code_space) {
        if (range > UINT64_MAX / 2) LogicError("lexicographic table is too large");
        range <<= 1;
        ++bits;
    }
    return bits;
}

static inline bool packed_comparison_is_lt(uint64_t packed, int limb_count) {
    vector<uint64_t> codes(limb_count);
    for (int i = 0; i < limb_count; ++i) {
        codes[i] = packed % 3;
        packed /= 3;
    }
    if (packed != 0) return false;
    for (int i = limb_count - 1; i >= 0; --i) {
        if (codes[i] == RANGE_LT) return true;
        if (codes[i] == RANGE_GT) return false;
    }
    return false; // equality is not accepted by the strict range proof
}

static inline vector<ZZ_p> comparison_table_ZZp(uint64_t p, int B,
                                                 int limb_index, uint64_t range) {
    if (range != (uint64_t(1) << B))
        LogicError("comparison-table range must equal 2^B");
    const uint64_t p_limb = public_limb_u64(p, B, limb_index);
    vector<ZZ_p> table(range);
    for (uint64_t x = 0; x < range; ++x) {
        const uint64_t code = (x < p_limb) ? RANGE_LT
                            : (x == p_limb) ? RANGE_EQ : RANGE_GT;
        table[x] = conv<ZZ_p>(ZZ(code));
    }
    return table;
}

static inline vector<ZZ_p> lexicographic_table_ZZp(int limb_count,
                                                    uint64_t lex_range) {
    vector<ZZ_p> table(lex_range);
    const uint64_t code_space = pow3_u64(limb_count);
    for (uint64_t x = 0; x < lex_range; ++x) {
        const bool valid = x < code_space && packed_comparison_is_lt(x, limb_count);
        // Valid entries use the identity map.  Invalid entries are mapped to
        // a distinct public value, so the functional lookup rejects them.
        table[x] = conv<ZZ_p>(ZZ(valid ? x : x + lex_range));
    }
    return table;
}

static inline LexRangeWitnessZZp decompose_lex_range_ZZp(
                                                       const vector<ZZ_p>& input,
                                                       uint64_t p,
                                                       int B,
                                                       int num_copy,
                                                       uint64_t length){
    if (p == 0) LogicError("range bound must be positive");
    if (B <= 0 || B > 32) LogicError("B must be in [1,32]");
    if (num_copy <= 0) LogicError("num_copy must be positive");
    if (length > input.size()) LogicError("length > input.length()");

    const ZZ bound = ZZ(p);
    if ((long)B * num_copy < NumBits(bound - 1))
        LogicError("not enough limbs for the range bound");

    LexRangeWitnessZZp res;
    res.limbs.assign(num_copy, vector<ZZ_p>(length));
    res.comparison.assign(num_copy, vector<ZZ_p>(length));
    res.packed_comparison.assign(length, ZZ_p(0));
    const ZZ mask = (ZZ(1) << B) - 1;

    for (long i = 0; i < length; ++i) {
        ZZ value = rep(input[i]);
        if (value >= bound)
            throw std::runtime_error("range witness is not smaller than the prime");
        ZZ remaining = value;
        uint64_t packed = 0;
        uint64_t power3 = 1;

        for (int j = 0; j < num_copy; ++j) {
            const uint64_t limb = conv<unsigned long>(remaining & mask);
            const uint64_t p_limb = public_limb_u64(p, B, j);
            const uint64_t code = (limb < p_limb) ? RANGE_LT
                                : (limb == p_limb) ? RANGE_EQ : RANGE_GT;
            res.limbs[j][i] = conv<ZZ_p>(ZZ(limb));
            res.comparison[j][i] = conv<ZZ_p>(ZZ(code));
            packed += code * power3;
            power3 *= 3;
            remaining >>= B;
        }
        res.packed_comparison[i] = conv<ZZ_p>(ZZ(packed));
    }
    return res;
}


// -------------------------- MFPCS struct --------------------------
// small fields
struct SmallField {
    uint64_t p = 0;
    long r = 1;
    StandardRS_Encoder64 rs;

    // NTL contexts for zz_pE
    NTL::zz_pContext ctx_p;
    NTL::zz_pEContext ctx_pe;
    NTL::zz_pX irred_poly;
};

struct MFCommitment {
    hash_digest root_msg;
    hash_digest root_par;
};

struct MFProverState {
    uint32_t rows = 0;
    // witness material
    vector<uint64_t> message_flat;   // rows*k (master field reduced mod p0)
    vector<ZZ_p> message_big_flat;

    // parity: small field-major [f][row][u]
    vector<uint64_t> parity64_flat;  // F_small*rows*(n-k)
    // parity big: [row][u]
    vector<ZZ_p> parity_big_flat;    // rows*(n-k)

    // merkle trees (1-based)
    uint32_t Npad_msg = 0, Npad_par = 0;
    vector<hash_digest> merkle_msg;
    vector<hash_digest> merkle_par;
};

struct RangeProofInfo{
    uint32_t B, C;
    uint64_t range;
};

struct SingleEvalProof {
    // claimed evaluation value in big field
    ZZ_p eval;

    // prover message: v = s0^T * M  (length k, big field)
    vector<ZZ_p> v_coeffs;

    // openings
    vector<uint32_t> Q1_cols; // msg columns in [0..k-1]
    vector<uint32_t> Q2_cols; // parity columns in [0..parity_len-1]

    vector<uint64_t> opened_msg_cols;      // |Q1| * rows
    MerkleMultiProof mp_msg;

    vector<uint8_t> opened_par_cols_bytes; // |Q2| * leaf_bytes
    MerkleMultiProof mp_par;
};

struct MFRangeProof {
    vector<vector<ZZ_p>> multiplicity;
    vector<ZZ_p> RSum_H;
    vector<RSum_Proof_ZZp> RSum_proof0, RSum_proof1;
    vector<PCSCommitment> com;
    vector<PCSEvalProof_ZZp> eval_proof;
    SingleEvalProof single_eval_proof;
};



struct MFCodeTestProof {
    struct PerField {
        // w over F_{p_i^r_i}, stored as coeffs: size k*r_i
        vector<uint64_t> w_coeffs;
        // v over big field, stored as flat coeffs: size k*r_i
        vector<ZZ_p> v_coeffs;
        bool ok = true;
    };
    vector<PerField> per_field;
    bool ok = true;

    // openings
    vector<uint32_t> Q1_cols; // msg columns indices in [0..k-1]
    vector<uint32_t> Q2_cols; // parity columns indices in [0..parity_len-1]

    vector<uint64_t> opened_msg_cols;        // |Q1| * rows
    MerkleMultiProof mp_msg;

    vector<uint8_t> opened_par_cols_bytes;   // |Q2| * leaf_bytes (small+big)
    MerkleMultiProof mp_par;
};

struct MFBatchEvalProof {
    std::vector<std::vector<Fp>> evals_small; // size F_small, each length rows

    MFCodeTestProof ct;
};

// -------------------- Merkle open once (union) --------------------
struct MerkleOpenOnce {
    vector<uint32_t> Q1_cols;   // union message columns
    vector<uint32_t> Q2_cols;   // union parity columns

    vector<uint64_t> opened_msg_cols;        // |Q1| * rows
    MerkleMultiProof mp_msg;

    vector<uint8_t> opened_par_cols_bytes;   // |Q2| * leaf_bytes
    MerkleMultiProof mp_par;
};

// -------------------- CodeTest core (no merkle open) --------------------
struct MFCodeTestCore {
    struct PerField {
        vector<uint64_t> w_coeffs; // size k*r_i
        vector<ZZ_p> v_coeffs;     // size k*r_i
        bool ok = true;
    };
    vector<PerField> per_field;
    bool ok = true;

    vector<uint32_t> Q1_cols; // derived by FS(com)
    vector<uint32_t> Q2_cols;
};

// -------------------- SingleEval core (no merkle open) --------------------
struct SingleEvalCore {
    ZZ_p eval;
    vector<ZZ_p> v_coeffs;        // length k

    vector<uint32_t> Q1_cols;     // derived by FS(com, s_logkR)
    vector<uint32_t> Q2_cols;
};

// -------------------- Well-formedness proof: range_proof + (code_test + single_eval) with one Merkle open --------------------
struct MFWellFormedProof {
    // range proof part (same as MFRangeProof)
    vector<vector<ZZ_p>> multiplicity;
    vector<ZZ_p> RSum_H;
    vector<RSum_Proof_ZZp> RSum_proof0, RSum_proof1;
    vector<PCSCommitment> com;
    vector<PCSEvalProof_ZZp> eval_proof;

    // batch evaluations
    vector<vector<Fp>> evals_small;  
    
    // well-formedness subproofs
    MFCodeTestCore ct;               // code-test core (no merkle)
    SingleEvalCore se;               // single-eval core (no merkle)

    // one Merkle open for both ct and se
    MerkleOpenOnce open;
};


struct MFPCS {
    // ---------- params ----------
    int F_small = 0;     // number of small fields
    int F_total = 0;     // F_small + 1 big field
    uint32_t k = 0, n = 0;
    uint32_t parity_len = 0;

    // repetition / query
    uint32_t Q = 0;      // |Q1|+|Q2|
    vector<SmallField> small;

    // big field
    ZZ prime_big;
    StandardRS_Encoder_ZZp rs_big;
    mutable vector<PCS_Brakedown_ZZp> pcs;

    MFPCS(const vector<uint64_t>& primes_small,
          const vector<long>& ext_deg_small,
          const vector<StandardRS_Encoder64>& rs64_list,
          const ZZ& prime_big_,
          const StandardRS_Encoder_ZZp& rs_big_, RangeProofInfo& info,
          uint32_t lambda_bits = 128)
        : prime_big(prime_big_), rs_big(rs_big_)
    {
        if (primes_small.empty()) throw std::runtime_error("MFPCS: empty primes");
        if (primes_small.size() != ext_deg_small.size()) throw std::runtime_error("MFPCS: ext_deg size mismatch");
        if (primes_small.size() != rs64_list.size()) throw std::runtime_error("MFPCS: rs64 size mismatch");

        F_small = (int)primes_small.size();
        F_total = F_small + 1;

        small.resize(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].p = primes_small[i];
            small[i].r = ext_deg_small[i];
            small[i].rs = rs64_list[i];
            if (small[i].p == 0 || small[i].r <= 0) throw std::runtime_error("MFPCS: bad field params");

            // build contexts for zz_pE
            NTL::zz_p::init(small[i].p);
            small[i].ctx_p.save();
            NTL::zz_pX P;
            NTL::BuildIrred(P, small[i].r);
            small[i].irred_poly = P;
            NTL::zz_pE::init(P);
            small[i].ctx_pe.save();
        }

        // shared k,n
        k = small[0].rs.k;
        n = small[0].rs.n;
        for (int i = 1; i < F_small; ++i) {
            if (small[i].rs.k != k || small[i].rs.n != n)
                throw std::runtime_error("MFPCS: all RS encoders must share (k,n)");
        }
        if (rs_big.k != k || rs_big.n != n)
            throw std::runtime_error("MFPCS: big RS encoder must share (k,n)");
        parity_len = n - k;

        // delta = 0.5*(1-rate), Q = ceil(-lambda/log2(1-delta))
        double rate = rs64_list[0].rate;
        double delta = 0.5 * (1.0 - rate);
        Q = (uint32_t)std::ceil(-(double)lambda_bits / std::log2(1.0 - delta));
        if (Q == 0 || Q > n) throw std::runtime_error("MFPCS: bad Q");

        NTL::ZZ_p::init(prime_big);

        // C limb polynomials, C comparison-output polynomials, C inverse
        // polynomials for the limb lookups, and one inverse polynomial for
        // the final packed lexicographic lookup.
        auto poly_size = 3 * info.C + 1;
        for(int i = 0; i < poly_size; ++i){
            auto pcs_cur = PCS_Brakedown_ZZp(prime_big, rs_big);
            pcs.emplace_back(pcs_cur);
        }
    }

    // ---------- commit ----------
    MFCommitment commit(MFProverState& st, const vector<vector<uint64_t>>& matrix_rows_k) const {
        if (matrix_rows_k.empty()) throw std::runtime_error("MFPCS::commit: empty");
        uint32_t R = (uint32_t)matrix_rows_k.size();
        for (uint32_t r = 0; r < R; ++r)
            if (matrix_rows_k[r].size() != k) throw std::runtime_error("MFPCS::commit: bad row length");

        st.rows = R;
        const uint64_t p0 = small[0].p;

        // message_flat mod p0, p0 is the master field
        st.message_flat.resize((size_t)R * (size_t)k);
        for (uint32_t r = 0; r < R; ++r)
            for (uint32_t j = 0; j < k; ++j)
                st.message_flat[(size_t)r * (size_t)k + (size_t)j] = matrix_rows_k[r][j] % p0;

        // parity small
        st.parity64_flat.resize((size_t)F_small * (size_t)R * (size_t)parity_len);
        vector<uint64_t> msg_mod(k), par(parity_len);
        for (int f = 0; f < F_small; ++f) {
            uint64_t pf = small[f].p;
            const auto& rs = small[f].rs;
            for (uint32_t r = 0; r < R; ++r) {
                for (uint32_t j = 0; j < k; ++j) msg_mod[j] = matrix_rows_k[r][j] % pf;
                rs.encode_part_packed_inplace(msg_mod.data(), par.data());
                uint64_t* dst = st.parity64_flat.data() + ((size_t)f * R + r) * (size_t)parity_len;
                std::copy(par.begin(), par.end(), dst);
            }
        }

        // parity big
        NTL::ZZ_p::init(prime_big);
        st.parity_big_flat.resize((size_t)R * (size_t)parity_len);
        st.message_big_flat.resize((size_t)R * (size_t)k);
        vector<ZZ_p> par_big(parity_len);
        for (uint32_t r = 0; r < R; ++r) {
            for (uint32_t j = 0; j < k; ++j)
                st.message_big_flat[r * k + j] = NTL::conv<ZZ_p>(NTL::ZZ(matrix_rows_k[r][j]));
            
            rs_big.encode_part_packed_inplace(st.message_big_flat.data() + r * k, par_big.data());
            for (uint32_t u = 0; u < parity_len; ++u)
                st.parity_big_flat[(size_t)r * (size_t)parity_len + u] = par_big[u];
        }

        // Merkle msg: leaves are column hashes
        uint32_t real_leaves_msg = k;
        st.Npad_msg = next_pow2_u32(real_leaves_msg);
        vector<hash_digest> leaves_msg(st.Npad_msg);
        vector<uint64_t> colbuf(R);
        for (uint32_t j = 0; j < real_leaves_msg; ++j) {
            for (uint32_t r = 0; r < R; ++r)
                colbuf[r] = st.message_flat[(size_t)r * k + j];
            emp::Hash::hash_once(leaves_msg[j].h, colbuf.data(), (size_t)R * sizeof(uint64_t));
        }
        for (uint32_t j = real_leaves_msg; j < st.Npad_msg; ++j) leaves_msg[j] = hash_digest();
        st.merkle_msg.assign(2 * (size_t)st.Npad_msg, hash_digest());
        build_merkle_tree_1based(leaves_msg.data(), st.Npad_msg, st.merkle_msg.data());
        hash_digest root_msg = st.merkle_msg[1];

        // Merkle par: each parity column leaf hashes concatenation (small par + big par bytes)
        uint32_t real_leaves_par = parity_len;
        st.Npad_par = next_pow2_u32(real_leaves_par);
        vector<hash_digest> leaves_par(st.Npad_par);

        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        vector<uint8_t> col_bytes;
        col_bytes.reserve((size_t)R * (size_t)F_small * sizeof(uint64_t) + (size_t)R * byte_len_big);

        for (uint32_t u = 0; u < real_leaves_par; ++u) {
            col_bytes.clear();
            // small
            for (int f = 0; f < F_small; ++f) {
                for (uint32_t r = 0; r < R; ++r) {
                    uint64_t x = st.parity64_flat[((size_t)f * R + r) * (size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            // big
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes, st.parity_big_flat[(size_t)r * parity_len + u], byte_len_big);
            }
            emp::Hash::hash_once(leaves_par[u].h, col_bytes.data(), col_bytes.size());
        }
        for (uint32_t u = real_leaves_par; u < st.Npad_par; ++u) leaves_par[u] = hash_digest();
        st.merkle_par.assign(2 * (size_t)st.Npad_par, hash_digest());
        build_merkle_tree_1based(leaves_par.data(), st.Npad_par, st.merkle_par.data());
        hash_digest root_par = st.merkle_par[1];

        MFCommitment com{root_msg, root_par};
        return com;
    }

    // ---------- code_test (prover) ----------
    MFCodeTestProof code_test(const MFCommitment& com, const MFProverState& st, const vector<vector<uint64_t>>& r_all) const {
        if (st.rows == 0) throw std::runtime_error("MFPCS::code_test: call commit first");
        if ((int)r_all.size() != F_small)
            throw std::runtime_error("MFPCS::code_test: r size != F_small");

        MFCodeTestProof pi;
        pi.per_field.resize(F_small);
        pi.ok = true;

        const uint32_t R = st.rows;
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;

        // ---- compute w_coeffs (small) and v_coeffs (big) for message part length k ----
        NTL::ZZ_p::init(prime_big);

        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            auto& outi = pi.per_field[i];
            outi.w_coeffs.assign((size_t)k * (size_t)ri, 0);
            outi.v_coeffs.assign((size_t)k * (size_t)ri, ZZ_p(0));

            for (uint32_t row = 0; row < R; ++row) {
                const uint64_t* rrow = &r_all[i][(size_t)row * (size_t)ri];
                const uint64_t* Mrow = &st.message_flat[(size_t)row * (size_t)k];

                // Precompute ZZ_p conversions of rrow to avoid repeated conv() in inner loop
                std::vector<ZZ_p> rrow_ZZp(ri);
                for (long t = 0; t < ri; ++t) {
                    rrow_ZZp[t] = NTL::conv<ZZ_p>(NTL::ZZ(rrow[(size_t)t]));
                }

                for (uint32_t j = 0; j < k; ++j) {
                    uint64_t a = Mrow[j];      // already mod p0
                    uint64_t am = a % p_i;
                    ZZ_p A = NTL::conv<ZZ_p>(NTL::ZZ(a));

                    size_t base = (size_t)j * (size_t)ri;
                    for (long t = 0; t < ri; ++t) {
                        // w += r_t * am mod p_i
                        __uint128_t mul = (__uint128_t)(rrow[(size_t)t] % p_i) * (__uint128_t)am;
                        uint64_t add = (uint64_t)(mul % p_i);
                        uint64_t x = outi.w_coeffs[base + (size_t)t] + add;
                        if (x >= p_i) x -= p_i;
                        outi.w_coeffs[base + (size_t)t] = x;

                        // v += R_t_big * A over ZZ_p, where R_t_big is integer r coefficient lifted
                        outi.v_coeffs[base + (size_t)t] += rrow_ZZp[t] * A;
                    }
                }
            }
        }


        // ---- sample Q1,Q2 from FS ----
        uint64_t seed_q = 0;
        {
            uint8_t buf[2*sizeof(hash_digest)];
            std::memcpy(buf, com.root_msg.h, sizeof(hash_digest));
            std::memcpy(buf + sizeof(hash_digest), com.root_par.h, sizeof(hash_digest));
            emp::Hash::hash_once((unsigned char*)&seed_q, buf, sizeof(buf));
        }
        std::mt19937_64 rng(seed_q);

        uint32_t Q1 = std::min<uint32_t>(k, Q/2);
        uint32_t Q2 = Q - Q1;
        if (Q2 > parity_len) { Q2 = parity_len; Q1 = Q - Q2; if (Q1 > k) Q1 = k; }

        // sample without replacement
        pi.Q1_cols.resize(Q1);
        {
            vector<uint32_t> perm(k);
            for (uint32_t i = 0; i < k; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q1; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, k-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                pi.Q1_cols[t] = perm[t];
            }
            std::sort(pi.Q1_cols.begin(), pi.Q1_cols.end());
        }
        pi.Q2_cols.resize(Q2);
        {
            vector<uint32_t> perm(parity_len);
            for (uint32_t i = 0; i < parity_len; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q2; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, parity_len-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                pi.Q2_cols[t] = perm[t];
            }
            std::sort(pi.Q2_cols.begin(), pi.Q2_cols.end());
        }

        // ---- open message columns with multiproof ----
        pi.opened_msg_cols.assign((size_t)pi.Q1_cols.size() * (size_t)R, 0);
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            for (uint32_t r = 0; r < R; ++r) {
                pi.opened_msg_cols[idx*(size_t)R + r] = st.message_flat[(size_t)r*(size_t)k + c];
            }
        }
        // compute leaf hashes for these cols to verify proof later
        vector<hash_digest> leaf_hashes_msg(pi.Q1_cols.size());
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            emp::Hash::hash_once(leaf_hashes_msg[idx].h,
                                 &pi.opened_msg_cols[idx*(size_t)R],
                                 (size_t)R*sizeof(uint64_t));
        }
        pi.mp_msg = merkle_open_multi_1based(st.merkle_msg.data(), st.Npad_msg, pi.Q1_cols);

        // ---- open parity columns with multiproof ----
        // We provide the *preimage bytes* per parity leaf in the exact same order as commit.
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        pi.opened_par_cols_bytes.clear();
        pi.opened_par_cols_bytes.reserve(pi.Q2_cols.size() * leaf_bytes);

        vector<hash_digest> leaf_hashes_par(pi.Q2_cols.size());
        vector<uint8_t> col_bytes;
        col_bytes.reserve(leaf_bytes);

        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            col_bytes.clear();

            for (int f = 0; f < F_small; ++f) {
                for (uint32_t r = 0; r < R; ++r) {
                    uint64_t x = st.parity64_flat[((size_t)f*R + r)*(size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes, st.parity_big_flat[(size_t)r*(size_t)parity_len + u], byte_len_big);
            }

            // append to proof
            pi.opened_par_cols_bytes.insert(pi.opened_par_cols_bytes.end(), col_bytes.begin(), col_bytes.end());
            emp::Hash::hash_once(leaf_hashes_par[idx].h, col_bytes.data(), col_bytes.size());
        }
        pi.mp_par = merkle_open_multi_1based(st.merkle_par.data(), st.Npad_par, pi.Q2_cols);

        return pi;
    }

    // ---------- verify_code_test (verifier) ----------
    bool verify_code_test(const MFCommitment& com, uint32_t rows, const MFCodeTestProof& pi, const vector<vector<uint64_t>>& r_all) const {
        if (rows == 0) return false;
        if ((int)pi.per_field.size() != F_small) return false;

        const uint32_t R = rows;
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;

        // 1) check Merkle multiproofs for msg
        if (pi.opened_msg_cols.size() != pi.Q1_cols.size() * (size_t)R) return false;
        vector<hash_digest> leaf_hashes_msg(pi.Q1_cols.size());
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            emp::Hash::hash_once(leaf_hashes_msg[idx].h,
                                 &pi.opened_msg_cols[idx*(size_t)R],
                                 (size_t)R*sizeof(uint64_t));
        }
        if (!merkle_verify_multi_1based(com.root_msg,
                                        next_pow2_u32(k),
                                        pi.Q1_cols, leaf_hashes_msg, pi.mp_msg))
            return false;

        // 2) check Merkle multiproofs for parity
        if (pi.opened_par_cols_bytes.size() != pi.Q2_cols.size() * leaf_bytes) return false;
        vector<hash_digest> leaf_hashes_par(pi.Q2_cols.size());
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            const uint8_t* ptr = &pi.opened_par_cols_bytes[idx * leaf_bytes];
            emp::Hash::hash_once(leaf_hashes_par[idx].h, ptr, leaf_bytes);
        }
        if (!merkle_verify_multi_1based(com.root_par,
                                        next_pow2_u32(parity_len),
                                        pi.Q2_cols, leaf_hashes_par, pi.mp_par))
            return false;

        // 3) cross-field consistency: w == v mod p_i
        NTL::ZZ_p::init(prime_big);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            if (pi.per_field[i].w_coeffs.size() != (size_t)k*(size_t)ri) return false;
            if (pi.per_field[i].v_coeffs.size() != (size_t)k*(size_t)ri) return false;

            for (size_t t = 0; t < (size_t)k*(size_t)ri; ++t) {
                // reduce v coeff mod p_i and compare
                ZZ repv = NTL::rep(pi.per_field[i].v_coeffs[t]);
                uint64_t vmod = NTL::conv<ZZ>(repv) % p_i;
                if (vmod != pi.per_field[i].w_coeffs[t] % p_i) return false;
            }
        }

        // 4) RS proximity checks using opened columns:
        //    - reconstruct for each i: w' (length n in coeff form) by RS-encoding each coefficient slice
        //    - reconstruct v' (length n in ZZ_p) similarly by RS-encoding in big field per coefficient slice
        //
        //    then for each opened message col c in Q1:
        //      check <r_row_coeffs, msg_col mod p_i> matches w_coeffs[c,*]
        //      and <r_row_coeffs, msg_col> matches v_coeffs[c,*]  (big)
        //
        //    for each opened parity col u in Q2:
        //      parse per-field parity column, check inner products match w'[k+u] and v'[k+u]

        // Compute wprime_all (small): for each field i, length n*ri coeffs
        vector<vector<uint64_t>> wprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            const auto& rs = small[i].rs;

            wprime_all[i].assign((size_t)n*(size_t)ri, 0);
            vector<uint64_t> msg_k_coeff(k), par_coeff(parity_len);

            for (long t = 0; t < ri; ++t) {
                for (uint32_t j = 0; j < k; ++j) msg_k_coeff[j] = pi.per_field[i].w_coeffs[(size_t)j*(size_t)ri + (size_t)t] % p_i;
                rs.encode_part_packed_inplace(msg_k_coeff.data(), par_coeff.data());
                for (uint32_t j = 0; j < k; ++j) wprime_all[i][(size_t)j*(size_t)ri + (size_t)t] = msg_k_coeff[j];
                for (uint32_t u = 0; u < parity_len; ++u) wprime_all[i][(size_t)(k+u)*(size_t)ri + (size_t)t] = par_coeff[u];
            }
        }

        // Compute vprime_all (big): for each field i, length n*ri ZZ_p coeffs
        vector<vector<ZZ_p>> vprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            long ri = small[i].r;
            vprime_all[i].assign((size_t)n*(size_t)ri, ZZ_p(0));

            vector<ZZ_p> msgk(k), par(parity_len);
            for (long t = 0; t < ri; ++t) {
                for (uint32_t j = 0; j < k; ++j) msgk[j] = pi.per_field[i].v_coeffs[(size_t)j*(size_t)ri + (size_t)t];
                rs_big.encode_part_packed_inplace(msgk.data(), par.data());
                for (uint32_t j = 0; j < k; ++j) vprime_all[i][(size_t)j*(size_t)ri + (size_t)t] = msgk[j];
                for (uint32_t u = 0; u < parity_len; ++u) vprime_all[i][(size_t)(k+u)*(size_t)ri + (size_t)t] = par[u];
            }
        }

        // Check message openings against w/v
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            const uint64_t* msg_col = &pi.opened_msg_cols[idx*(size_t)R];

            for (int i = 0; i < F_small; ++i) {
                uint64_t p_i = small[i].p;
                long ri = small[i].r;
                const uint64_t* rcoeff = r_all[i].data();

                // compute inner products for each coeff t
                for (long t = 0; t < ri; ++t) {
                    uint64_t acc_w = 0;
                    ZZ_p acc_v = ZZ_p(0);

                    for (uint32_t row = 0; row < R; ++row) {
                        uint64_t a = msg_col[row];
                        uint64_t am = a % p_i;
                        uint64_t rt = rcoeff[(size_t)row*(size_t)ri + (size_t)t] % p_i;

                        __uint128_t mul = (__uint128_t)rt * (__uint128_t)am;
                        uint64_t add = (uint64_t)(mul % p_i);
                        acc_w += add; if (acc_w >= p_i) acc_w -= p_i;

                        acc_v += NTL::conv<ZZ_p>(NTL::ZZ(rcoeff[(size_t)row*(size_t)ri + (size_t)t])) *
                                 NTL::conv<ZZ_p>(NTL::ZZ(a));
                    }

                    size_t base = (size_t)c*(size_t)ri + (size_t)t;
                    if (acc_w != (pi.per_field[i].w_coeffs[base] % p_i)) return false;
                    if (acc_v != pi.per_field[i].v_coeffs[base]) return false;
                }
            }
        }

        // Parse parity openings and check against w'/v'
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            const uint8_t* leaf = &pi.opened_par_cols_bytes[idx * leaf_bytes];

            // For each field i, extract parity column (length R) of that field from leaf
            // Layout: for f=0..F_small-1: R uint64, then R big elements
            for (int i = 0; i < F_small; ++i) {
                uint64_t p_i = small[i].p;
                long ri = small[i].r;
                const uint64_t* rcoeff = r_all[i].data();

                const uint8_t* ptr_small = leaf + (size_t)i*(size_t)R*sizeof(uint64_t);
                const uint8_t* ptr_big   = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

                for (long t = 0; t < ri; ++t) {
                    uint64_t acc_w = 0;
                    ZZ_p acc_v = ZZ_p(0);

                    for (uint32_t row = 0; row < R; ++row) {
                        uint64_t par_iu;
                        std::memcpy(&par_iu, ptr_small + (size_t)row*sizeof(uint64_t), sizeof(uint64_t));
                        par_iu %= p_i;

                        uint64_t rt = rcoeff[(size_t)row*(size_t)ri + (size_t)t] % p_i;
                        __uint128_t mul = (__uint128_t)rt * (__uint128_t)par_iu;
                        uint64_t add = (uint64_t)(mul % p_i);
                        acc_w += add; if (acc_w >= p_i) acc_w -= p_i;

                        // big parity element at this row
                        const uint8_t* big_elem = ptr_big + (size_t)row*byte_len_big;
                        ZZ_p Pb = read_ZZp_fixed_bytes(big_elem, byte_len_big);
                        acc_v += NTL::conv<ZZ_p>(NTL::ZZ(rcoeff[(size_t)row*(size_t)ri + (size_t)t])) * Pb;
                    }

                    size_t pos = (size_t)(k + u)*(size_t)ri + (size_t)t;
                    if (acc_w != (wprime_all[i][pos] % p_i)) return false;
                    if (acc_v != vprime_all[i][pos]) return false;
                }
            }
        }

        return true;
    }

    // helper: derive Q1/Q2 from FS(com, s_logkR)
    static inline void derive_queries_from_eval(
        vector<uint32_t>& Q1_cols,
        vector<uint32_t>& Q2_cols,
        uint32_t k, uint32_t parity_len, uint32_t Q,
        const MFCommitment& com,
        const vector<ZZ_p>& s_logkR,
        const ZZ& prime_big)
    {
        // serialize (com, s_logkR) to seed
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        vector<uint8_t> tr;
        tr.reserve(2*emp::Hash::DIGEST_SIZE + s_logkR.size()*byte_len_big + 64);
        tr.insert(tr.end(), com.root_msg.h, com.root_msg.h + emp::Hash::DIGEST_SIZE);
        tr.insert(tr.end(), com.root_par.h, com.root_par.h + emp::Hash::DIGEST_SIZE);
        for (auto& x : s_logkR) append_ZZp_fixed_bytes(tr, x, byte_len_big);

        uint64_t seed_q = 0;
        emp::Hash::hash_once((unsigned char*)&seed_q, tr.data(), tr.size());
        std::mt19937_64 rng(seed_q);

        uint32_t Q1 = std::min<uint32_t>(k, Q/2);
        uint32_t Q2 = Q - Q1;
        if (Q2 > parity_len) { Q2 = parity_len; Q1 = Q - Q2; if (Q1 > k) Q1 = k; }

        Q1_cols.resize(Q1);
        {
            vector<uint32_t> perm(k);
            for (uint32_t i = 0; i < k; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q1; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, k-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                Q1_cols[t] = perm[t];
            }
            std::sort(Q1_cols.begin(), Q1_cols.end());
        }

        Q2_cols.resize(Q2);
        {
            vector<uint32_t> perm(parity_len);
            for (uint32_t i = 0; i < parity_len; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q2; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, parity_len-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                Q2_cols[t] = perm[t];
            }
            std::sort(Q2_cols.begin(), Q2_cols.end());
        }
    }

    // -------------------- single_eval (prover) --------------------
    SingleEvalProof single_eval(const MFCommitment& com,
                                const MFProverState& st,
                                const vector<ZZ_p>& s_logkR) const
    {
        if (st.rows == 0) throw std::runtime_error("MFPCS::single_eval: call commit first");
        if (s_logkR.empty()) throw std::runtime_error("MFPCS::single_eval: empty point");

        const uint32_t R = st.rows;
        // logk, logR must match powers of two
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("MFPCS::single_eval: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("MFPCS::single_eval: rows not power of two");
        if ((int)s_logkR.size() != logk + logR)
            throw std::runtime_error("MFPCS::single_eval: bad s_logkR size");

        NTL::ZZ_p::init(prime_big);

        // (1) compute s0 (len R) and s1 (len k) via DFS
        vector<ZZ_p> s0(R, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            // first logR entries -> s0, next logk entries -> s1
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];

            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)R);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        // (2) compute v_coeffs[j] = sum_row s0[row] * M[row][j]
        SingleEvalProof pi;
        pi.v_coeffs.assign(k, ZZ_p(0));
        for (uint32_t row = 0; row < R; ++row) {
            const uint64_t* Mrow = &st.message_flat[(size_t)row*(size_t)k];
            for (uint32_t j = 0; j < k; ++j) {
                pi.v_coeffs[j] += s0[row] * NTL::conv<ZZ_p>(NTL::ZZ(Mrow[j]));
            }
        }

        // (3) eval = <v, s1>
        pi.eval = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) pi.eval += pi.v_coeffs[j] * s1[j];

        // (4) derive Q1/Q2 from FS(com, s_logkR)
        derive_queries_from_eval(pi.Q1_cols, pi.Q2_cols, k, parity_len, Q, com, s_logkR, prime_big);

        // (5) open message columns (like commit layout)
        pi.opened_msg_cols.assign((size_t)pi.Q1_cols.size() * (size_t)R, 0);
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            for (uint32_t r = 0; r < R; ++r) {
                pi.opened_msg_cols[idx*(size_t)R + r] = st.message_flat[(size_t)r*(size_t)k + c];
            }
        }
        pi.mp_msg = merkle_open_multi_1based(st.merkle_msg.data(), st.Npad_msg, pi.Q1_cols);

        // (6) open parity columns: provide leaf preimage bytes
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;

        pi.opened_par_cols_bytes.clear();
        pi.opened_par_cols_bytes.reserve(pi.Q2_cols.size() * leaf_bytes);

        vector<uint8_t> col_bytes;
        col_bytes.reserve(leaf_bytes);
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            col_bytes.clear();

            for (int f = 0; f < F_small; ++f) {
                for (uint32_t r = 0; r < R; ++r) {
                    uint64_t x = st.parity64_flat[((size_t)f*R + r)*(size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes, st.parity_big_flat[(size_t)r*(size_t)parity_len + u], byte_len_big);
            }
            pi.opened_par_cols_bytes.insert(pi.opened_par_cols_bytes.end(), col_bytes.begin(), col_bytes.end());
        }
        pi.mp_par = merkle_open_multi_1based(st.merkle_par.data(), st.Npad_par, pi.Q2_cols);

        return pi;
    }

    // -------------------- verify_single_eval (verifier) --------------------
    bool verify_single_eval(const MFCommitment& com,
                            uint32_t rows,
                            const vector<ZZ_p>& s_logkR,
                            const SingleEvalProof& pi) const
    {
        if (rows == 0) return false;
        if ((int)pi.v_coeffs.size() != (int)k) return false;
        if (pi.opened_msg_cols.size() != pi.Q1_cols.size() * (size_t)rows) return false;

        const uint32_t R = rows;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != R) return false;
        if ((int)s_logkR.size() != logk + logR) return false;

        NTL::ZZ_p::init(prime_big);

        // recompute queries from FS(com, s_logkR) and compare with proof’s Q1/Q2
        vector<uint32_t> Q1_cols, Q2_cols;
        derive_queries_from_eval(Q1_cols, Q2_cols, k, parity_len, Q, com, s_logkR, prime_big);
        if (Q1_cols != pi.Q1_cols) return false;
        if (Q2_cols != pi.Q2_cols) return false;

        // verify msg multiproof
        vector<hash_digest> leaf_hashes_msg(pi.Q1_cols.size());
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            emp::Hash::hash_once(leaf_hashes_msg[idx].h,
                                &pi.opened_msg_cols[idx*(size_t)R],
                                (size_t)R*sizeof(uint64_t));
        }
        if (!merkle_verify_multi_1based(com.root_msg,
                                        next_pow2_u32(k),
                                        pi.Q1_cols, leaf_hashes_msg, pi.mp_msg))
            return false;

        // verify parity multiproof
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        if (pi.opened_par_cols_bytes.size() != pi.Q2_cols.size() * leaf_bytes) return false;

        vector<hash_digest> leaf_hashes_par(pi.Q2_cols.size());
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            const uint8_t* ptr = &pi.opened_par_cols_bytes[idx * leaf_bytes];
            emp::Hash::hash_once(leaf_hashes_par[idx].h, ptr, leaf_bytes);
        }
        if (!merkle_verify_multi_1based(com.root_par,
                                        next_pow2_u32(parity_len),
                                        pi.Q2_cols, leaf_hashes_par, pi.mp_par))
            return false;

        // compute s0, s1
        vector<ZZ_p> s0(R, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];

            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)R);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        // RS encode v -> vprime (length n)
        vector<ZZ_p> vprime(n, ZZ_p(0));
        {
            vector<ZZ_p> msgk = pi.v_coeffs;
            vector<ZZ_p> par(parity_len);
            rs_big.encode_part_packed_inplace(msgk.data(), par.data());
            for (uint32_t j = 0; j < k; ++j) vprime[j] = msgk[j];
            for (uint32_t u = 0; u < parity_len; ++u) vprime[k+u] = par[u];
        }

        // Check opened message cols: <s0, col> == v[c]
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            const uint64_t* col = &pi.opened_msg_cols[idx*(size_t)R];

            ZZ_p ip = ZZ_p(0);
            for (uint32_t row = 0; row < R; ++row) {
                ip += s0[row] * NTL::conv<ZZ_p>(NTL::ZZ(col[row]));
            }
            if (ip != pi.v_coeffs[c]) return false;
        }

        // Check opened parity cols: <s0, parity_big_col(u)> == vprime[k+u]
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            const uint8_t* leaf = &pi.opened_par_cols_bytes[idx * leaf_bytes];

            // big parity starts after F_small blocks of R uint64
            const uint8_t* ptr_big = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

            ZZ_p ip = ZZ_p(0);
            for (uint32_t row = 0; row < R; ++row) {
                const uint8_t* pbytes = ptr_big + (size_t)row*byte_len_big;
                ZZ_p Pb = read_ZZp_fixed_bytes(pbytes, byte_len_big);
                ip += s0[row] * Pb;
            }
            if (ip != vprime[k+u]) return false;
        }

        // Finally check eval consistency: claimed_eval == <v, s1>
        ZZ_p eval2 = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) eval2 += pi.v_coeffs[j] * s1[j];

        if (eval2 != pi.eval) return false;

        return true;
    }

    static inline std::vector<Fp> build_r1_msb_fpE(const SmallField& sf, const std::vector<Fp>& pt_logk, uint32_t k) {
        // pt_logk length logk, k=2^logk
        int logk = (int)pt_logk.size();
        std::vector<Fp> r1(k);
        sf.ctx_pe.restore();
        dfs_weights_fp_msb(r1.data(), pt_logk.data(), logk, (int)k, 0, Fp(1)); 
        return r1;
    }


    static inline std::vector<Fp> dfs_r0_from_seed_fpE(const SmallField& sf, int logR, uint32_t rows) {
        sf.ctx_pe.restore();
        std::vector<Fp> rprime(logR);
        for (int t=0; t<logR; ++t) rprime[t] = NTL::random_zz_pE();
        std::vector<Fp> r0(rows);
        dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)rows, 0, Fp(1));
        return r0;
    }

    MFBatchEvalProof batch_eval(const MFCommitment& com,
                                const MFProverState& st,
                                const std::vector<std::vector<Fp>>& pt_logk_small // size F_small, each length logk
                                ) const        // length logk
    {
        if (st.rows == 0) throw std::runtime_error("MFPCS::batch_eval: call commit first");
        const uint32_t R = st.rows;

        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("MFPCS::batch_eval: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("MFPCS::batch_eval: rows not power of two");
        if ((int)pt_logk_small.size() != F_small) throw std::runtime_error("MFPCS::batch_eval: pt_logk_small size mismatch");
        for (int i=0;i<F_small;++i)
            if ((int)pt_logk_small[i].size() != logk) throw std::runtime_error("MFPCS::batch_eval: pt_logk_small[i] size mismatch");

        MFBatchEvalProof out;
        out.evals_small.resize(F_small);

        // 1) r1 for each small field, and s1 for big field
        std::vector<std::vector<Fp>> r1_small(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            r1_small[i] = build_r1_msb_fpE(small[i], pt_logk_small[i], k);
        }


        // 2) evals_small[i][row] = <M[row], r1_small[i]>  in zz_pE
        for (uint32_t rr = 0; rr < R; ++rr) {
            const uint64_t* Mrow = st.message_flat.data() + (size_t)rr * (size_t)k;

            // small per field
            for (int i = 0; i < F_small; ++i) {
                small[i].ctx_p.restore();
                small[i].ctx_pe.restore();
                Fp acc = Fp(0);
                uint64_t pi = small[i].p;
                for (uint32_t j = 0; j < k; ++j) {
                    // multiply base-field scalar Mrow[j] (uint64) into zz_pE element
                    // NTL promotes via to_zz_p then to zz_pE
                    NTL::zz_p a = NTL::to_zz_p((long)(Mrow[j] % pi));
                    acc += a * r1_small[i][j];
                }
                out.evals_small[i].push_back(acc);
            }
        }

        // 3) FS: sample rprime(logR) from H(evals_big || evals_small coeffs), then DFS -> r0 per field
        //    seed = H( serialize(all evals) )
        std::vector<uint8_t> tr;
        const size_t byte_len_big = (NTL::NumBits(prime_big)+7)/8;
        tr.insert(tr.end(), com.root_msg.h, com.root_msg.h + emp::Hash::DIGEST_SIZE);
        tr.insert(tr.end(), com.root_par.h, com.root_par.h + emp::Hash::DIGEST_SIZE);

        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<uint64_t> ser;
            serialize_fp_vec_coeffs_u64(ser, out.evals_small[i], small[i].r, small[i].p);
            for (auto w : ser) {
                uint8_t* pw = (uint8_t*)&w;
                tr.insert(tr.end(), pw, pw + sizeof(uint64_t));
            }
        }

        std::vector<unsigned char> seed(32,0);
        emp::Hash::hash_once(seed.data(), tr.data(), tr.size());
        NTL::SetSeed(seed.data(), (long)seed.size());

        // r0 per small field
        std::vector<std::vector<Fp>> r0_small(F_small, std::vector<Fp>(R));
        std::vector<std::vector<uint64_t>> r_all(F_small);
        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<Fp> rprime(logR);
            for (int t=0;t<logR;++t) rprime[t] = NTL::random_zz_pE();
            dfs_weights_fp_msb(r0_small[i].data(), rprime.data(), logR, (int)R, 0, Fp(1));
            r0_fpE_to_r_all_u64(r_all[i], r0_small[i], small[i].r, small[i].p);
        }

        out.ct = code_test(com, st, r_all);

        return out;
    }

    bool verify_batch_eval(const MFCommitment& com,
                        uint32_t rows,
                        const std::vector<std::vector<Fp>>& pt_logk_small,
                        const MFBatchEvalProof& pi) const
    {
        if (rows == 0) return false;
        const uint32_t R = rows;

        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;

        NTL::ZZ_p::init(prime_big);

        std::vector<std::vector<Fp>> r1_small(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            r1_small[i] = build_r1_msb_fpE(small[i], pt_logk_small[i], k);
        }

        // Recompute FS seed exactly like prover from (com, evals)
        std::vector<uint8_t> tr;
        const size_t byte_len_big = (NTL::NumBits(prime_big)+7)/8;
        tr.insert(tr.end(), com.root_msg.h, com.root_msg.h + emp::Hash::DIGEST_SIZE);
        tr.insert(tr.end(), com.root_par.h, com.root_par.h + emp::Hash::DIGEST_SIZE);

        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<uint64_t> ser;
            serialize_fp_vec_coeffs_u64(ser, pi.evals_small[i], small[i].r, small[i].p);
            for (auto w : ser) {
                uint8_t* pw = (uint8_t*)&w;
                tr.insert(tr.end(), pw, pw + sizeof(uint64_t));
            }
        }

        std::vector<unsigned char> seed(32,0);
        emp::Hash::hash_once(seed.data(), tr.data(), tr.size());
        NTL::SetSeed(seed.data(), (long)seed.size());

        // Recompute r0_small and derive r_all, then verify code_test
        std::vector<std::vector<Fp>> r0_small(F_small, std::vector<Fp>(R));
        std::vector<std::vector<uint64_t>> r_all(F_small);
        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<Fp> rprime(logR);
            for (int t=0;t<logR;++t) rprime[t] = NTL::random_zz_pE();
            dfs_weights_fp_msb(r0_small[i].data(), rprime.data(), logR, (int)R, 0, Fp(1));
            r0_fpE_to_r_all_u64(r_all[i], r0_small[i], small[i].r, small[i].p);
        }
        if (!verify_code_test(com, R, pi.ct, r_all)) return false;

        // 4) binding check: <v, r1> == <r0, evals>
        for(int i=0;i<F_small;++i){
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<Fp> w_small = w_coeffs_to_fp_vec(pi.ct.per_field[i].w_coeffs, small[i].r, small[i].p, k);
            Fp acc = Fp(0);
            for (uint32_t j=0; j<k; ++j) acc += w_small[j] * r1_small[i][j];

            Fp t2 = Fp(0);
            for (uint32_t rr=0; rr<rows; ++rr) t2 += r0_small[i][rr] * pi.evals_small[i][rr];
            if (t2 != acc) return false;
        }
        
        return true;
    }

    // -------------------- range proof (prover) --------------------
    MFRangeProof range_proof(const MFCommitment& com, const MFProverState& st, RangeProofInfo& info){
        const uint32_t R  = st.rows;

        int logk = 0; while ((1 << logk) < k) ++logk;
        int logR = 0; while ((1 << logR) < R)  ++logR;
        if ((1 << logk) != k) throw std::runtime_error("MFPCS::range_proof: k not power of two");
        if ((1 << logR) != R)  throw std::runtime_error("MFPCS::range_proof: rows not power of two");
        long log_length = logk + logR;
        uint64_t length = 1L << log_length;

        // (0)  generate some parameters
        auto B = info.B;
        auto C = info.C;
        const uint32_t lookup_count = C + 1;
        auto range = info.range;
        const int lex_B = lex_table_bits(C);
        const uint64_t lex_range = uint64_t(1) << lex_B;
        uint64_t p0 = small[0].p;
        SetSeed(ZZ(p0));
        ZZ_p beta, gamma;
        random(beta); random(gamma);
        vector<ZZ_p> challenge(log_length), challenge_B(B), challenge_lex(lex_B);
        vector<ZZ_p> eq_challenge(log_length), eq_challenge_B(B), eq_challenge_lex(lex_B);
        for(int i = 0; i < log_length; ++i){
            challenge[i] = random_ZZ_p();
            eq_challenge[i] = random_ZZ_p();
        }
        for(int i = 0; i < B; ++i){
            challenge_B[i] = random_ZZ_p();
            eq_challenge_B[i] = random_ZZ_p();
        }
        for(int i = 0; i < lex_B; ++i){
            challenge_lex[i] = random_ZZ_p();
            eq_challenge_lex[i] = random_ZZ_p();
        }
        auto precomp = std::make_shared<EqPolyPrecomputationZZp>(log_length, eq_challenge);
        auto precomp_B = std::make_shared<EqPolyPrecomputationZZp>(B, eq_challenge_B);
        auto precomp_lex = std::make_shared<EqPolyPrecomputationZZp>(lex_B, eq_challenge_lex);
        SumCheckProductWithEqZZpProver prover(precomp), prover_B(precomp_B), prover_lex(precomp_lex);

        // (1) Decompose v and compute the public-table comparison outputs.
        auto witness = decompose_lex_range_ZZp(st.message_big_flat, p0, B, C, length);

        // (2) C functional limb lookups plus one packed lexicographic lookup.
        MFRangeProof out;
        out.multiplicity.resize(lookup_count);
        vector<vector<ZZ_p>> f_inv_eval(lookup_count);
        vector<ZZ_p> one_eval(length, ZZ_p(1));
        out.RSum_H.resize(lookup_count);
        out.RSum_proof0.resize(lookup_count);
        out.RSum_proof1.resize(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const vector<ZZ_p>& lookup_input = is_lex_lookup
                ? witness.packed_comparison : witness.limbs[i];
            const vector<ZZ_p>& lookup_output = is_lex_lookup
                ? witness.packed_comparison : witness.comparison[i];

            out.multiplicity[i].resize(table_range);
            for(size_t j = 0; j < length; ++j){
				long tmp_val = conv<long>(rep(lookup_input[j]));
				out.multiplicity[i][tmp_val]++;
			}

            vector<ZZ_p> f_eval(length);
            f_inv_eval[i].resize(length);
            for(size_t j = 0; j < length; ++j){
                f_eval[j] = lookup_input[j] + gamma * lookup_output[j] + beta;
            }

            // Batch inversion: compute all f_inv_eval[i][j] = 1/f_eval[j] at once
            batch_inv_ZZp(f_eval.data(), f_inv_eval[i].data(), length);
            for(size_t j = 0; j < length; ++j){
                add(out.RSum_H[i], out.RSum_H[i], f_inv_eval[i][j]);
            }

            vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_eval(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j){
                g_eval[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            }
            batch_inv_ZZp(g_eval.data(), g_inv.data(), table_range);

            // perform two rational_sumchecks
            out.RSum_proof0[i] = rational_sumcheck_prover(one_eval, f_eval, f_inv_eval[i], challenge, prover, out.RSum_H[i], log_length);
            out.RSum_proof1[i] = is_lex_lookup
                ? rational_sumcheck_prover(out.multiplicity[i], g_eval, g_inv, challenge_lex, prover_lex, out.RSum_H[i], lex_B)
                : rational_sumcheck_prover(out.multiplicity[i], g_eval, g_inv, challenge_B, prover_B, out.RSum_H[i], B);
		}
    
        // (3) Commit and open the limb, comparison-output, and inverse
        // polynomials.  Multiplicity vectors are sent explicitly.
        auto poly_size = 3 * C + 1;

        vector<PCS_Brakedown_ZZp> pcs(poly_size, PCS_Brakedown_ZZp(prime_big, rs_big));

        out.com.resize(poly_size);
        for(int i = 0; i < C; ++i){
            out.com[i] = pcs[i].commit(witness.limbs[i], R);
            out.com[C + i] = pcs[C + i].commit(witness.comparison[i], R);
        }
        for(int i = 0; i < (int)lookup_count; ++i){
            out.com[2 * C + i] = pcs[2 * C + i].commit(f_inv_eval[i], R);
        }

        out.eval_proof.resize(poly_size);
        for(int i = 0; i < poly_size; ++i){
            out.eval_proof[i] = pcs[i].prove_eval(challenge);
        }

        out.single_eval_proof = single_eval(com, st, challenge);


        return out;
    }

    // -------------------- range proof (verifier) --------------------
    bool verify_range_proof(const MFCommitment& com, const uint32_t& R, const RangeProofInfo& info, MFRangeProof& proof){
        int logk = 0; while ((1 << logk) < k) ++logk;
        int logR = 0; while ((1 << logR) < R)  ++logR;
        if ((1 << logk) != k) throw std::runtime_error("MFPCS::range_proof: k not power of two");
        if ((1 << logR) != R)  throw std::runtime_error("MFPCS::range_proof: rows not power of two");
        long log_length = logk + logR;
        uint64_t length = 1L << log_length;

        // (0)  generate some parameters
        auto B = info.B;
        auto C = info.C;
        const uint32_t lookup_count = C + 1;
        auto range = info.range;
        const int lex_B = lex_table_bits(C);
        const uint64_t lex_range = uint64_t(1) << lex_B;
        uint64_t p0 = small[0].p;
        SetSeed(ZZ(p0));
        ZZ_p beta, gamma;
        random(beta); random(gamma);
        vector<ZZ_p> challenge(log_length), challenge_B(B), challenge_lex(lex_B);
        vector<ZZ_p> eq_challenge(log_length), eq_challenge_B(B), eq_challenge_lex(lex_B);
        for(int i = 0; i < log_length; ++i){
            challenge[i] = random_ZZ_p();
            eq_challenge[i] = random_ZZ_p();
        }
        for(int i = 0; i < B; ++i){
            challenge_B[i] = random_ZZ_p();
            eq_challenge_B[i] = random_ZZ_p();
        }
        for(int i = 0; i < lex_B; ++i){
            challenge_lex[i] = random_ZZ_p();
            eq_challenge_lex[i] = random_ZZ_p();
        }
        
        auto poly_size = 3 * C + 1;
        if (proof.multiplicity.size() != lookup_count ||
            proof.RSum_H.size() != lookup_count ||
            proof.RSum_proof0.size() != lookup_count ||
            proof.RSum_proof1.size() != lookup_count ||
            proof.com.size() != poly_size ||
            proof.eval_proof.size() != poly_size)
            return false;

        // (1) Verify C limb lookups and the packed lexicographic lookup.
        vector<vec_ZZ_p> vproof_rsum0(lookup_count), vproof_rsum1(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            if (proof.multiplicity[i].size() != table_range) return false;
            vproof_rsum0[i] = rational_sumcheck_verifier(proof.RSum_proof0[i], proof.RSum_H[i], challenge, log_length);
            vproof_rsum1[i] = is_lex_lookup
                ? rational_sumcheck_verifier(proof.RSum_proof1[i], proof.RSum_H[i], challenge_lex, lex_B)
                : rational_sumcheck_verifier(proof.RSum_proof1[i], proof.RSum_H[i], challenge_B, B);
        }

        // (2) verify the opened evaluations

        vector<PCS_Brakedown_ZZp> pcs(poly_size, PCS_Brakedown_ZZp(prime_big, rs_big));
        for(int i = 0; i < poly_size; ++i){
            pcs[i].init_from_commitment(proof.com[i]);
            if(!pcs[i].verify_eval(proof.com[i], challenge, proof.eval_proof[i])){
                cout << "The " << i << "-th pcs' evaluation proof fails\n";
                return false;
            } 
        }

        if(!verify_single_eval(com, R, challenge, proof.single_eval_proof)){
            cout << "The pcs's evaluation proof fails\n";
            return false;
        } 

        // (3)  check the relation

        // Bind the limb decomposition of v to the original MF-PCS commitment.
        vector<ZZ_p> coef_decomp;
		ZZ_p tmp_coef = ZZ_p(1);
		for(int i = 0; i < C; ++i){
			coef_decomp.emplace_back(tmp_coef);
			tmp_coef *= conv<ZZ_p>(ZZ(1) << B);
		}
        ZZ_p comb_decomp;
        for(int i = 0; i < C; ++i){
            comb_decomp += coef_decomp[i] * proof.eval_proof[i].eval;
        }
        if(comb_decomp != proof.single_eval_proof.eval){
            cout << "decomposition check fails\n";
            return false;
        }
        // check rational sumchecks
        ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenge);
        ZZ_p packed_eval;
        ZZ_p power3(1);
        for(int i = 0; i < C; ++i){
            packed_eval += power3 * proof.eval_proof[C + i].eval;
            power3 *= 3;
        }

        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_poly(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j)
                g_poly[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            batch_inv_ZZp(g_poly.data(), g_inv.data(), table_range);

            const vector<ZZ_p>& table_challenge = is_lex_lookup ? challenge_lex : challenge_B;
            const vector<ZZ_p>& table_eq_challenge = is_lex_lookup ? eq_challenge_lex : eq_challenge_B;
            const ZZ_p eq_r_table = eq_eval_scalar(table_eq_challenge, table_challenge);
            const ZZ_p g_eval = multilinear_eval_ZZp(g_poly, table_challenge);
            const ZZ_p g_inv_eval = multilinear_eval_ZZp(g_inv, table_challenge);

            const ZZ_p input_eval = is_lex_lookup ? packed_eval : proof.eval_proof[i].eval;
            const ZZ_p output_eval = is_lex_lookup ? packed_eval : proof.eval_proof[C + i].eval;
            ZZ_p tmp = input_eval + gamma * output_eval + beta;
            ZZ_p tmp0 = eq_r * tmp * proof.eval_proof[2 * C + i].eval;
            ZZ_p tmp1 = proof.eval_proof[2 * C + i].eval;
            if(tmp0 != vproof_rsum0[i][0] or  tmp1 != vproof_rsum0[i][1]){
                cout << "RationSumcheck0 fails at " << i << endl;
                return false;
            }

            ZZ_p mul_eval = multilinear_eval_ZZp(proof.multiplicity[i], table_challenge);
            tmp1 = mul_eval * g_inv_eval;
            if(vproof_rsum1[i][0] != (eq_r_table * g_eval * g_inv_eval)  or tmp1 != vproof_rsum1[i][1]){
                cout << "RationSumcheck1 fails at " << i << endl;
                return false;
            }
        }

        return true;
    }

    // helper functions:
    MerkleOpenOnce open_columns_union_once(const MFProverState& st,
                                        const vector<uint32_t>& Q1_union,
                                        const vector<uint32_t>& Q2_union) const
    {
        if (st.rows == 0) throw std::runtime_error("open_columns_union_once: call commit first");
        const uint32_t R = st.rows;

        MerkleOpenOnce out;
        out.Q1_cols = Q1_union;
        out.Q2_cols = Q2_union;

        // msg open
        out.opened_msg_cols.assign((size_t)Q1_union.size() * (size_t)R, 0);
        for (size_t idx = 0; idx < Q1_union.size(); ++idx) {
            uint32_t c = Q1_union[idx];
            for (uint32_t r = 0; r < R; ++r)
                out.opened_msg_cols[idx*(size_t)R + r] = st.message_flat[(size_t)r*(size_t)k + c];
        }
        out.mp_msg = merkle_open_multi_1based(st.merkle_msg.data(), st.Npad_msg, Q1_union);

        // parity open (preimage bytes exactly like commit)
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;

        out.opened_par_cols_bytes.clear();
        out.opened_par_cols_bytes.reserve(Q2_union.size() * leaf_bytes);

        vector<uint8_t> col_bytes;
        col_bytes.reserve(leaf_bytes);

        for (size_t idx = 0; idx < Q2_union.size(); ++idx) {
            uint32_t u = Q2_union[idx];
            col_bytes.clear();

            for (int f = 0; f < F_small; ++f) {
                for (uint32_t r = 0; r < R; ++r) {
                    uint64_t x = st.parity64_flat[((size_t)f*R + r)*(size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes,
                                    st.parity_big_flat[(size_t)r*(size_t)parity_len + u],
                                    byte_len_big);
            }
            out.opened_par_cols_bytes.insert(out.opened_par_cols_bytes.end(), col_bytes.begin(), col_bytes.end());
        }
        out.mp_par = merkle_open_multi_1based(st.merkle_par.data(), st.Npad_par, Q2_union);

        return out;
    }

    bool verify_merkle_open_once(const MFCommitment& com,
                                uint32_t rows,
                                const MerkleOpenOnce& open) const
    {
        if (rows == 0) return false;
        const uint32_t R = rows;

        // msg multiproof
        if (open.opened_msg_cols.size() != open.Q1_cols.size() * (size_t)R) return false;
        vector<hash_digest> leaf_hashes_msg(open.Q1_cols.size());
        for (size_t idx = 0; idx < open.Q1_cols.size(); ++idx) {
            emp::Hash::hash_once(leaf_hashes_msg[idx].h,
                                &open.opened_msg_cols[idx*(size_t)R],
                                (size_t)R*sizeof(uint64_t));
        }
        if (!merkle_verify_multi_1based(com.root_msg,
                                        next_pow2_u32(k),
                                        open.Q1_cols, leaf_hashes_msg, open.mp_msg))
            return false;

        // parity multiproof
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        if (open.opened_par_cols_bytes.size() != open.Q2_cols.size() * leaf_bytes) return false;

        vector<hash_digest> leaf_hashes_par(open.Q2_cols.size());
        for (size_t idx = 0; idx < open.Q2_cols.size(); ++idx) {
            const uint8_t* ptr = &open.opened_par_cols_bytes[idx * leaf_bytes];
            emp::Hash::hash_once(leaf_hashes_par[idx].h, ptr, leaf_bytes);
        }
        if (!merkle_verify_multi_1based(com.root_par,
                                        next_pow2_u32(parity_len),
                                        open.Q2_cols, leaf_hashes_par, open.mp_par))
            return false;

        return true;
    }

    static inline void project_opened_msg_cols(vector<uint64_t>& out,
                                            const MerkleOpenOnce& open,
                                            const vector<uint32_t>& sub_cols,
                                            uint32_t rows)
    {
        out.assign((size_t)sub_cols.size() * (size_t)rows, 0);

        for (size_t i = 0; i < sub_cols.size(); ++i) {
            uint32_t c = sub_cols[i];
            auto it = std::lower_bound(open.Q1_cols.begin(), open.Q1_cols.end(), c);
            if (it == open.Q1_cols.end() || *it != c) throw std::runtime_error("project_opened_msg_cols: missing col");
            size_t uidx = (size_t)std::distance(open.Q1_cols.begin(), it);

            std::memcpy(&out[i*(size_t)rows],
                        &open.opened_msg_cols[uidx*(size_t)rows],
                        (size_t)rows*sizeof(uint64_t));
        }
    }

    static inline void project_opened_par_cols_bytes(vector<uint8_t>& out,
                                                    const MerkleOpenOnce& open,
                                                    const vector<uint32_t>& sub_cols,
                                                    size_t leaf_bytes)
    {
        out.assign(sub_cols.size() * leaf_bytes, 0);

        for (size_t i = 0; i < sub_cols.size(); ++i) {
            uint32_t u = sub_cols[i];
            auto it = std::lower_bound(open.Q2_cols.begin(), open.Q2_cols.end(), u);
            if (it == open.Q2_cols.end() || *it != u) throw std::runtime_error("project_opened_par_cols_bytes: missing col");
            size_t uidx = (size_t)std::distance(open.Q2_cols.begin(), it);

            std::memcpy(&out[i*leaf_bytes],
                        &open.opened_par_cols_bytes[uidx*leaf_bytes],
                        leaf_bytes);
        }
    }

    // combined prover:
    MFCodeTestCore code_test_core(const MFCommitment& com,
                                const MFProverState& st,
                                const vector<vector<uint64_t>>& r_all) const
    {
        if (st.rows == 0) throw std::runtime_error("MFPCS::code_test_core: call commit first");
        if ((int)r_all.size() != F_small) throw std::runtime_error("MFPCS::code_test_core: r size != F_small");

        MFCodeTestCore pi;
        pi.per_field.resize(F_small);
        pi.ok = true;

        const uint32_t R = st.rows;

        NTL::ZZ_p::init(prime_big);

        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            auto& outi = pi.per_field[i];
            outi.w_coeffs.assign((size_t)k * (size_t)ri, 0);
            outi.v_coeffs.assign((size_t)k * (size_t)ri, ZZ_p(0));

            for (uint32_t row = 0; row < R; ++row) {
                const uint64_t* rrow = &r_all[i][(size_t)row * (size_t)ri];
                const uint64_t* Mrow = &st.message_flat[(size_t)row * (size_t)k];

                // Precompute ZZ_p conversions of rrow to avoid repeated conv() in inner loop
                std::vector<ZZ_p> rrow_ZZp(ri);
                for (long t = 0; t < ri; ++t) {
                    rrow_ZZp[t] = NTL::conv<ZZ_p>(NTL::ZZ(rrow[(size_t)t]));
                }

                for (uint32_t j = 0; j < k; ++j) {
                    uint64_t a = Mrow[j];
                    uint64_t am = a % p_i;
                    ZZ_p A = NTL::conv<ZZ_p>(NTL::ZZ(a));

                    size_t base = (size_t)j * (size_t)ri;
                    for (long t = 0; t < ri; ++t) {
                        __uint128_t mul = (__uint128_t)(rrow[(size_t)t] % p_i) * (__uint128_t)am;
                        uint64_t add = (uint64_t)(mul % p_i);
                        uint64_t x = outi.w_coeffs[base + (size_t)t] + add;
                        if (x >= p_i) x -= p_i;
                        outi.w_coeffs[base + (size_t)t] = x;

                        outi.v_coeffs[base + (size_t)t] += rrow_ZZp[t] * A;
                    }
                }
            }
        }

        // sample Q1,Q2 from FS(com) 
        uint64_t seed_q = 0;
        {
            uint8_t buf[2*sizeof(hash_digest)];
            std::memcpy(buf, com.root_msg.h, sizeof(hash_digest));
            std::memcpy(buf + sizeof(hash_digest), com.root_par.h, sizeof(hash_digest));
            emp::Hash::hash_once((unsigned char*)&seed_q, buf, sizeof(buf));
        }
        std::mt19937_64 rng(seed_q);

        uint32_t Q1 = std::min<uint32_t>(k, Q/2);
        uint32_t Q2 = Q - Q1;
        if (Q2 > parity_len) { Q2 = parity_len; Q1 = Q - Q2; if (Q1 > k) Q1 = k; }

        pi.Q1_cols.resize(Q1);
        {
            vector<uint32_t> perm(k);
            for (uint32_t i = 0; i < k; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q1; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, k-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                pi.Q1_cols[t] = perm[t];
            }
            std::sort(pi.Q1_cols.begin(), pi.Q1_cols.end());
        }

        pi.Q2_cols.resize(Q2);
        {
            vector<uint32_t> perm(parity_len);
            for (uint32_t i = 0; i < parity_len; ++i) perm[i] = i;
            for (uint32_t t = 0; t < Q2; ++t) {
                std::uniform_int_distribution<uint32_t> dist(t, parity_len-1);
                uint32_t j = dist(rng);
                std::swap(perm[t], perm[j]);
                pi.Q2_cols[t] = perm[t];
            }
            std::sort(pi.Q2_cols.begin(), pi.Q2_cols.end());
        }

        return pi;
    }

    SingleEvalCore single_eval_core(const MFCommitment& com,
                                    const MFProverState& st,
                                    const vector<ZZ_p>& s_logkR) const
    {
        if (st.rows == 0) throw std::runtime_error("MFPCS::single_eval_core: call commit first");
        if (s_logkR.empty()) throw std::runtime_error("MFPCS::single_eval_core: empty point");

        const uint32_t R = st.rows;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("MFPCS::single_eval_core: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("MFPCS::single_eval_core: rows not power of two");
        if ((int)s_logkR.size() != logk + logR) throw std::runtime_error("MFPCS::single_eval_core: bad s_logkR size");

        NTL::ZZ_p::init(prime_big);

        vector<ZZ_p> s0(R, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];
            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)R);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        SingleEvalCore pi;
        pi.v_coeffs.assign(k, ZZ_p(0));

        for (uint32_t row = 0; row < R; ++row) {
            const uint64_t* Mrow = &st.message_flat[(size_t)row*(size_t)k];
            for (uint32_t j = 0; j < k; ++j)
                pi.v_coeffs[j] += s0[row] * NTL::conv<ZZ_p>(NTL::ZZ(Mrow[j]));
        }

        pi.eval = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) pi.eval += pi.v_coeffs[j] * s1[j];

        derive_queries_from_eval(pi.Q1_cols, pi.Q2_cols, k, parity_len, Q, com, s_logkR, prime_big);
        return pi;
    }

    void derive_r_all_from_com_evals_small(vector<vector<uint64_t>>& r_all,
                                        vector<vector<Fp>>* r0_small_out, // optional
                                        const MFCommitment& com,
                                        uint32_t rows,
                                        const vector<vector<Fp>>& evals_small) const
    {
        const uint32_t R = rows;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logR) != R) throw std::runtime_error("derive_r_all_from_com_evals_small: rows not power of two");
        if ((int)evals_small.size() != F_small) throw std::runtime_error("derive_r_all_from_com_evals_small: evals_small size mismatch");

        // transcript = com || serialize(evals_small coeffs u64)
        vector<uint8_t> tr;
        tr.insert(tr.end(), com.root_msg.h, com.root_msg.h + emp::Hash::DIGEST_SIZE);
        tr.insert(tr.end(), com.root_par.h, com.root_par.h + emp::Hash::DIGEST_SIZE);

        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            vector<uint64_t> ser;
            serialize_fp_vec_coeffs_u64(ser, evals_small[i], small[i].r, small[i].p);
            for (auto w : ser) {
                uint8_t* pw = (uint8_t*)&w;
                tr.insert(tr.end(), pw, pw + sizeof(uint64_t));
            }
        }

        vector<unsigned char> seed(32,0);
        emp::Hash::hash_once(seed.data(), tr.data(), tr.size());
        NTL::SetSeed(seed.data(), (long)seed.size());

        r_all.assign(F_small, {});
        if (r0_small_out) r0_small_out->assign(F_small, vector<Fp>(R));

        for (int i=0;i<F_small;++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();

            vector<Fp> rprime(logR);
            for (int t=0;t<logR;++t) rprime[t] = NTL::random_zz_pE();

            vector<Fp> r0(R);
            dfs_weights_fp_msb(r0.data(), rprime.data(), logR, (int)R, 0, Fp(1));
            r0_fpE_to_r_all_u64(r_all[i], r0, small[i].r, small[i].p);

            if (r0_small_out) (*r0_small_out)[i] = std::move(r0);
        }
    }

    MFWellFormedProof batch_eval_whole(const MFCommitment& com,
                                            const MFProverState& st,
                                            const vector<vector<Fp>>& pt_logk_small,
                                            RangeProofInfo& info)
    {
        if (st.rows == 0) throw std::runtime_error("batch_eval_whole: call commit first");
        const uint32_t R = st.rows;

        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("batch_eval_whole: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("batch_eval_whole: rows not power of two");
        if ((int)pt_logk_small.size() != F_small) throw std::runtime_error("batch_eval_whole: pt_logk_small size mismatch");
        for (int i=0;i<F_small;++i)
            if ((int)pt_logk_small[i].size() != logk) throw std::runtime_error("batch_eval_whole: pt_logk_small[i] size mismatch");

        // ---------- (A) range_proof  ----------
        long log_length = logk + logR;
        uint64_t length = 1ULL << log_length;

        auto B = info.B;
        auto C = info.C;
        const uint32_t lookup_count = C + 1;
        auto range = info.range;
        const int lex_B = lex_table_bits(C);
        const uint64_t lex_range = uint64_t(1) << lex_B;
        uint64_t p0 = small[0].p;

        SetSeed(ZZ(p0));
        ZZ_p beta, gamma;
        random(beta); random(gamma);

        vector<ZZ_p> challenge(log_length), challenge_B(B), challenge_lex(lex_B);
        vector<ZZ_p> eq_challenge(log_length), eq_challenge_B(B), eq_challenge_lex(lex_B);
        for(int i = 0; i < log_length; ++i){
            challenge[i] = random_ZZ_p();
            eq_challenge[i] = random_ZZ_p();
        }
        for(int i = 0; i < B; ++i){
            challenge_B[i] = random_ZZ_p();
            eq_challenge_B[i] = random_ZZ_p();
        }
        for(int i = 0; i < lex_B; ++i){
            challenge_lex[i] = random_ZZ_p();
            eq_challenge_lex[i] = random_ZZ_p();
        }
        auto precomp = std::make_shared<EqPolyPrecomputationZZp>(log_length, eq_challenge);
        auto precomp_B = std::make_shared<EqPolyPrecomputationZZp>(B, eq_challenge_B);
        auto precomp_lex = std::make_shared<EqPolyPrecomputationZZp>(lex_B, eq_challenge_lex);
        SumCheckProductWithEqZZpProver prover(precomp), prover_B(precomp_B), prover_lex(precomp_lex);

        auto witness = decompose_lex_range_ZZp(st.message_big_flat, p0, B, C, length);

        MFWellFormedProof out;
        out.multiplicity.resize(lookup_count);
        vector<vector<ZZ_p>> f_inv_eval(lookup_count);
        vector<ZZ_p> one_eval(length, ZZ_p(1));
        out.RSum_H.resize(lookup_count);
        out.RSum_proof0.resize(lookup_count);
        out.RSum_proof1.resize(lookup_count);

        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const vector<ZZ_p>& lookup_input = is_lex_lookup
                ? witness.packed_comparison : witness.limbs[i];
            const vector<ZZ_p>& lookup_output = is_lex_lookup
                ? witness.packed_comparison : witness.comparison[i];

            out.multiplicity[i].resize(table_range);
            for(size_t j = 0; j < length; ++j){
                long tmp_val = conv<long>(rep(lookup_input[j]));
                out.multiplicity[i][tmp_val]++;
            }

            vector<ZZ_p> f_eval(length);
            f_inv_eval[i].resize(length);
            for(size_t j = 0; j < length; ++j){
                f_eval[j] = lookup_input[j] + gamma * lookup_output[j] + beta;
            }

            // Batch inversion: compute all f_inv_eval[i][j] = 1/f_eval[j] at once
            batch_inv_ZZp(f_eval.data(), f_inv_eval[i].data(), length);
            for(size_t j = 0; j < length; ++j){
                add(out.RSum_H[i], out.RSum_H[i], f_inv_eval[i][j]);
            }

            vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_eval(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j){
                g_eval[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            }
            batch_inv_ZZp(g_eval.data(), g_inv.data(), table_range);

            out.RSum_proof0[i] = rational_sumcheck_prover(one_eval, f_eval, f_inv_eval[i], challenge, prover, out.RSum_H[i], log_length);
            out.RSum_proof1[i] = is_lex_lookup
                ? rational_sumcheck_prover(out.multiplicity[i], g_eval, g_inv, challenge_lex, prover_lex, out.RSum_H[i], lex_B)
                : rational_sumcheck_prover(out.multiplicity[i], g_eval, g_inv, challenge_B, prover_B, out.RSum_H[i], B);
        }

        // PCS commits
        auto poly_size = 3 * C + 1;
        out.com.resize(poly_size);
        for(int i = 0; i < C; ++i){
            out.com[i] = pcs[i].commit(witness.limbs[i], R);
            out.com[C + i] = pcs[C + i].commit(witness.comparison[i], R);
        }
        for(int i = 0; i < (int)lookup_count; ++i){
            out.com[2 * C + i] = pcs[2 * C + i].commit(f_inv_eval[i], R);
        }
        out.eval_proof.resize(poly_size);
        for(int i = 0; i < poly_size; ++i){
            out.eval_proof[i] = pcs[i].prove_eval(challenge);
        }
        
        // ---------- (B) compute evals_small ----------
        out.evals_small.resize(F_small);
        vector<vector<Fp>> r1_small(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            r1_small[i] = build_r1_msb_fpE(small[i], pt_logk_small[i], k);
        }

        for (uint32_t rr = 0; rr < R; ++rr) {
            const uint64_t* Mrow = st.message_flat.data() + (size_t)rr * (size_t)k;
            for (int i = 0; i < F_small; ++i) {
                small[i].ctx_p.restore();
                small[i].ctx_pe.restore();
                Fp acc = Fp(0);
                uint64_t pi = small[i].p;
                for (uint32_t j = 0; j < k; ++j) {
                    NTL::zz_p a = NTL::to_zz_p((long)(Mrow[j] % pi));
                    acc += a * r1_small[i][j];
                }
                out.evals_small[i].push_back(acc);
            }
        }

        // ---------- (C) derive r_all = H(com||evals_small) ----------
        vector<vector<uint64_t>> r_all;
        derive_r_all_from_com_evals_small(r_all, nullptr, com, R, out.evals_small);

        // ---------- (D) build code_test core and single_eval core ----------
        out.ct = code_test_core(com, st, r_all);
        out.se = single_eval_core(com, st, challenge);

        // ---------- (E) union queries and open Merkle once ----------
        vector<uint32_t> Q1_union, Q2_union;
        Q1_union.reserve(out.ct.Q1_cols.size() + out.se.Q1_cols.size());
        std::set_union(out.ct.Q1_cols.begin(), out.ct.Q1_cols.end(),
                    out.se.Q1_cols.begin(), out.se.Q1_cols.end(),
                    std::back_inserter(Q1_union));
        Q2_union.reserve(out.ct.Q2_cols.size() + out.se.Q2_cols.size());
        std::set_union(out.ct.Q2_cols.begin(), out.ct.Q2_cols.end(),
                    out.se.Q2_cols.begin(), out.se.Q2_cols.end(),
                    std::back_inserter(Q2_union));

        out.open = open_columns_union_once(st, Q1_union, Q2_union);

        return out;
    }


    // combined verifier:
    bool verify_code_test_algebra_only(uint32_t rows,
                                    const MFCodeTestCore& pi,
                                    const vector<vector<uint64_t>>& r_all,
                                    const vector<uint64_t>& opened_msg_cols,     // |Q1|*rows, order matches pi.Q1_cols
                                    const vector<uint8_t>& opened_par_cols_bytes // |Q2|*leaf_bytes, order matches pi.Q2_cols
                                    ) const
    {
        if (rows == 0) return false;
        if ((int)pi.per_field.size() != F_small) return false;
        if ((int)r_all.size() != F_small) return false;

        const uint32_t R = rows;
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;

        if (opened_msg_cols.size() != pi.Q1_cols.size() * (size_t)R) return false;
        if (opened_par_cols_bytes.size() != pi.Q2_cols.size() * leaf_bytes) return false;

        // 3) cross-field consistency: w == v mod p_i
        NTL::ZZ_p::init(prime_big);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            if (pi.per_field[i].w_coeffs.size() != (size_t)k*(size_t)ri) return false;
            if (pi.per_field[i].v_coeffs.size() != (size_t)k*(size_t)ri) return false;

            for (size_t t = 0; t < (size_t)k*(size_t)ri; ++t) {
                ZZ repv = NTL::rep(pi.per_field[i].v_coeffs[t]);
                uint64_t vmod = NTL::conv<ZZ>(repv) % p_i;
                if (vmod != (pi.per_field[i].w_coeffs[t] % p_i)) return false;
            }
        }

        // 4) RS proximity checks using opened columns
        vector<vector<uint64_t>> wprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            const auto& rs = small[i].rs;

            wprime_all[i].assign((size_t)n*(size_t)ri, 0);
            vector<uint64_t> msg_k_coeff(k), par_coeff(parity_len);

            for (long t = 0; t < ri; ++t) {
                for (uint32_t j = 0; j < k; ++j) msg_k_coeff[j] = pi.per_field[i].w_coeffs[(size_t)j*(size_t)ri + (size_t)t] % p_i;
                rs.encode_part_packed_inplace(msg_k_coeff.data(), par_coeff.data());
                for (uint32_t j = 0; j < k; ++j) wprime_all[i][(size_t)j*(size_t)ri + (size_t)t] = msg_k_coeff[j];
                for (uint32_t u = 0; u < parity_len; ++u) wprime_all[i][(size_t)(k+u)*(size_t)ri + (size_t)t] = par_coeff[u];
            }
        }

        vector<vector<ZZ_p>> vprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            long ri = small[i].r;
            vprime_all[i].assign((size_t)n*(size_t)ri, ZZ_p(0));

            vector<ZZ_p> msgk(k), par(parity_len);
            for (long t = 0; t < ri; ++t) {
                for (uint32_t j = 0; j < k; ++j) msgk[j] = pi.per_field[i].v_coeffs[(size_t)j*(size_t)ri + (size_t)t];
                rs_big.encode_part_packed_inplace(msgk.data(), par.data());
                for (uint32_t j = 0; j < k; ++j) vprime_all[i][(size_t)j*(size_t)ri + (size_t)t] = msgk[j];
                for (uint32_t u = 0; u < parity_len; ++u) vprime_all[i][(size_t)(k+u)*(size_t)ri + (size_t)t] = par[u];
            }
        }

        // Check message openings against w/v
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            const uint64_t* msg_col = &opened_msg_cols[idx*(size_t)R];

            for (int i = 0; i < F_small; ++i) {
                uint64_t p_i = small[i].p;
                long ri = small[i].r;
                const uint64_t* rcoeff = r_all[i].data();

                for (long t = 0; t < ri; ++t) {
                    uint64_t acc_w = 0;
                    ZZ_p acc_v = ZZ_p(0);

                    for (uint32_t row = 0; row < R; ++row) {
                        uint64_t a = msg_col[row];
                        uint64_t am = a % p_i;
                        uint64_t rt = rcoeff[(size_t)row*(size_t)ri + (size_t)t] % p_i;

                        __uint128_t mul = (__uint128_t)rt * (__uint128_t)am;
                        uint64_t add = (uint64_t)(mul % p_i);
                        acc_w += add; if (acc_w >= p_i) acc_w -= p_i;

                        acc_v += NTL::conv<ZZ_p>(NTL::ZZ(rcoeff[(size_t)row*(size_t)ri + (size_t)t])) *
                                NTL::conv<ZZ_p>(NTL::ZZ(a));
                    }

                    size_t base = (size_t)c*(size_t)ri + (size_t)t;
                    if (acc_w != (pi.per_field[i].w_coeffs[base] % p_i)) return false;
                    if (acc_v != pi.per_field[i].v_coeffs[base]) return false;
                }
            }
        }

        // Parse parity openings and check against w'/v'
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            const uint8_t* leaf = &opened_par_cols_bytes[idx * leaf_bytes];
            const uint8_t* ptr_big   = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

            for (int i = 0; i < F_small; ++i) {
                uint64_t p_i = small[i].p;
                long ri = small[i].r;
                const uint64_t* rcoeff = r_all[i].data();

                const uint8_t* ptr_small = leaf + (size_t)i*(size_t)R*sizeof(uint64_t);
                
                for (long t = 0; t < ri; ++t) {
                    uint64_t acc_w = 0;
                    ZZ_p acc_v = ZZ_p(0);

                    for (uint32_t row = 0; row < R; ++row) {
                        uint64_t par_iu;
                        std::memcpy(&par_iu, ptr_small + (size_t)row*sizeof(uint64_t), sizeof(uint64_t));
                        par_iu %= p_i;

                        uint64_t rt = rcoeff[(size_t)row*(size_t)ri + (size_t)t] % p_i;
                        __uint128_t mul = (__uint128_t)rt * (__uint128_t)par_iu;
                        uint64_t add = (uint64_t)(mul % p_i);
                        acc_w += add; if (acc_w >= p_i) acc_w -= p_i;

                        const uint8_t* big_elem = ptr_big + (size_t)row*byte_len_big;
                        ZZ_p Pb = read_ZZp_fixed_bytes(big_elem, byte_len_big);
                        acc_v += NTL::conv<ZZ_p>(NTL::ZZ(rcoeff[(size_t)row*(size_t)ri + (size_t)t])) * Pb;
                    }

                    size_t pos = (size_t)(k + u)*(size_t)ri + (size_t)t;
                    if (acc_w != (wprime_all[i][pos] % p_i)) return false;
                    if (acc_v != vprime_all[i][pos]) return false;
                }
            }
        }

        return true;
    }

    bool verify_single_eval_algebra_only(uint32_t rows,
                                        const vector<ZZ_p>& s_logkR,
                                        const SingleEvalCore& pi,
                                        const vector<uint64_t>& opened_msg_cols,     // |Q1|*rows, order matches pi.Q1_cols
                                        const vector<uint8_t>& opened_par_cols_bytes // |Q2|*leaf_bytes, order matches pi.Q2_cols
                                        ) const
    {
        if (rows == 0) return false;
        if ((int)pi.v_coeffs.size() != (int)k) return false;
        if (opened_msg_cols.size() != pi.Q1_cols.size() * (size_t)rows) return false;

        const uint32_t R = rows;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != R) return false;
        if ((int)s_logkR.size() != logk + logR) return false;

        NTL::ZZ_p::init(prime_big);

        // compute s0, s1
        vector<ZZ_p> s0(R, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];

            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)R);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        // RS encode v -> vprime (length n)
        vector<ZZ_p> vprime(n, ZZ_p(0));
        {
            vector<ZZ_p> msgk = pi.v_coeffs;
            vector<ZZ_p> par(parity_len);
            rs_big.encode_part_packed_inplace(msgk.data(), par.data());
            for (uint32_t j = 0; j < k; ++j) vprime[j] = msgk[j];
            for (uint32_t u = 0; u < parity_len; ++u) vprime[k+u] = par[u];
        }

        // Check opened message cols: <s0, col> == v[c]
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            uint32_t c = pi.Q1_cols[idx];
            const uint64_t* col = &opened_msg_cols[idx*(size_t)R];

            ZZ_p ip = ZZ_p(0);
            for (uint32_t row = 0; row < R; ++row)
                ip += s0[row] * NTL::conv<ZZ_p>(NTL::ZZ(col[row]));
            if (ip != pi.v_coeffs[c]) return false;
        }

        // Check opened parity cols: <s0, parity_big_col(u)> == vprime[k+u]
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        if (opened_par_cols_bytes.size() != pi.Q2_cols.size() * leaf_bytes) return false;

        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            uint32_t u = pi.Q2_cols[idx];
            const uint8_t* leaf = &opened_par_cols_bytes[idx * leaf_bytes];

            const uint8_t* ptr_big = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

            ZZ_p ip = ZZ_p(0);
            for (uint32_t row = 0; row < R; ++row) {
                const uint8_t* pbytes = ptr_big + (size_t)row*byte_len_big;
                ZZ_p Pb = read_ZZp_fixed_bytes(pbytes, byte_len_big);
                ip += s0[row] * Pb;
            }
            if (ip != vprime[k+u]) return false;
        }

        // Finally check eval consistency: claimed_eval == <v, s1>
        ZZ_p eval2 = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) eval2 += pi.v_coeffs[j] * s1[j];
        if (eval2 != pi.eval) return false;

        return true;
    }

    bool verify_batch_eval_whole(const MFCommitment& com,
                                uint32_t R,
                                const vector<vector<Fp>>& pt_logk_small,
                                const RangeProofInfo& info,
                                MFWellFormedProof& proof)
    {
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) return false;
        if ((1u << logR) != R) return false;

        // -------- (0) recompute range-proof challenges exactly like prover --------
        long log_length = logk + logR;
        uint64_t length = 1ULL << log_length;

        auto B = info.B;
        auto C = info.C;
        const uint32_t lookup_count = C + 1;
        auto range = info.range;
        const int lex_B = lex_table_bits(C);
        const uint64_t lex_range = uint64_t(1) << lex_B;
        uint64_t p0 = small[0].p;

        SetSeed(ZZ(p0));
        ZZ_p beta, gamma;
        random(beta); random(gamma);

        vector<ZZ_p> challenge(log_length), challenge_B(B), challenge_lex(lex_B);
        vector<ZZ_p> eq_challenge(log_length), eq_challenge_B(B), eq_challenge_lex(lex_B);
        for(int i = 0; i < log_length; ++i){
            challenge[i] = random_ZZ_p();
            eq_challenge[i] = random_ZZ_p();
        }
        for(int i = 0; i < B; ++i){
            challenge_B[i] = random_ZZ_p();
            eq_challenge_B[i] = random_ZZ_p();
        }
        for(int i = 0; i < lex_B; ++i){
            challenge_lex[i] = random_ZZ_p();
            eq_challenge_lex[i] = random_ZZ_p();
        }

        // -------- (1) verify union Merkle open once --------
        // verifier recompute expected union query sets from FS rules:
        //   ct queries: FS(com)
        //   se queries: FS(com, challenge)
        // but ct queries are already present in proof.ct.Q1/Q2; we must check they are correct.
        // We check correctness by re-deriving ct Q1/Q2 and se Q1/Q2, then union equals proof.open.Q1/Q2.

        // 1a) re-derive ct queries from FS(com) exactly (same as code_test_core)
        MFCodeTestCore ct_rederived;
        {
            uint64_t seed_q = 0;
            uint8_t buf[2*sizeof(hash_digest)];
            std::memcpy(buf, com.root_msg.h, sizeof(hash_digest));
            std::memcpy(buf + sizeof(hash_digest), com.root_par.h, sizeof(hash_digest));
            emp::Hash::hash_once((unsigned char*)&seed_q, buf, sizeof(buf));
            std::mt19937_64 rng(seed_q);

            uint32_t Q1 = std::min<uint32_t>(k, Q/2);
            uint32_t Q2 = Q - Q1;
            if (Q2 > parity_len) { Q2 = parity_len; Q1 = Q - Q2; if (Q1 > k) Q1 = k; }

            ct_rederived.Q1_cols.resize(Q1);
            {
                vector<uint32_t> perm(k);
                for (uint32_t i = 0; i < k; ++i) perm[i] = i;
                for (uint32_t t = 0; t < Q1; ++t) {
                    std::uniform_int_distribution<uint32_t> dist(t, k-1);
                    uint32_t j = dist(rng);
                    std::swap(perm[t], perm[j]);
                    ct_rederived.Q1_cols[t] = perm[t];
                }
                std::sort(ct_rederived.Q1_cols.begin(), ct_rederived.Q1_cols.end());
            }

            ct_rederived.Q2_cols.resize(Q2);
            {
                vector<uint32_t> perm(parity_len);
                for (uint32_t i = 0; i < parity_len; ++i) perm[i] = i;
                for (uint32_t t = 0; t < Q2; ++t) {
                    std::uniform_int_distribution<uint32_t> dist(t, parity_len-1);
                    uint32_t j = dist(rng);
                    std::swap(perm[t], perm[j]);
                    ct_rederived.Q2_cols[t] = perm[t];
                }
                std::sort(ct_rederived.Q2_cols.begin(), ct_rederived.Q2_cols.end());
            }
        }
        if (ct_rederived.Q1_cols != proof.ct.Q1_cols) return false;
        if (ct_rederived.Q2_cols != proof.ct.Q2_cols) return false;

        // 1b) re-derive se queries from FS(com, challenge)
        vector<uint32_t> se_Q1, se_Q2;
        derive_queries_from_eval(se_Q1, se_Q2, k, parity_len, Q, com, challenge, prime_big);
        if (se_Q1 != proof.se.Q1_cols) return false;
        if (se_Q2 != proof.se.Q2_cols) return false;

        // 1c) union check
        vector<uint32_t> Q1_union, Q2_union;
        std::set_union(ct_rederived.Q1_cols.begin(), ct_rederived.Q1_cols.end(),
                    se_Q1.begin(), se_Q1.end(),
                    std::back_inserter(Q1_union));
        std::set_union(ct_rederived.Q2_cols.begin(), ct_rederived.Q2_cols.end(),
                    se_Q2.begin(), se_Q2.end(),
                    std::back_inserter(Q2_union));
        if (Q1_union != proof.open.Q1_cols) return false;
        if (Q2_union != proof.open.Q2_cols) return false;

        if (!verify_merkle_open_once(com, R, proof.open)) return false;

        // -------- (2) verify range-proof parts --------
        auto poly_size = 3 * C + 1;
        if (proof.multiplicity.size() != lookup_count ||
            proof.RSum_H.size() != lookup_count ||
            proof.RSum_proof0.size() != lookup_count ||
            proof.RSum_proof1.size() != lookup_count ||
            proof.com.size() != poly_size ||
            proof.eval_proof.size() != poly_size)
            return false;

        // 2a) verify C limb lookups and the packed lexicographic lookup
        vector<vec_ZZ_p> vproof_rsum0(lookup_count), vproof_rsum1(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            if (proof.multiplicity[i].size() != table_range) return false;
            vproof_rsum0[i] = rational_sumcheck_verifier(proof.RSum_proof0[i], proof.RSum_H[i], challenge, log_length);
            vproof_rsum1[i] = is_lex_lookup
                ? rational_sumcheck_verifier(proof.RSum_proof1[i], proof.RSum_H[i], challenge_lex, lex_B)
                : rational_sumcheck_verifier(proof.RSum_proof1[i], proof.RSum_H[i], challenge_B, B);
        }

        // 2b) verify PCS opened evaluations
        vector<PCS_Brakedown_ZZp> pcs(poly_size, PCS_Brakedown_ZZp(prime_big, rs_big));
        for(int i = 0; i < poly_size; ++i){
            pcs[i].init_from_commitment(proof.com[i]);
            if(!pcs[i].verify_eval(proof.com[i], challenge, proof.eval_proof[i])) return false;
        }

        // 2c) relation checks
        vector<ZZ_p> coef_decomp;
        ZZ_p tmp_coef = ZZ_p(1);
        for(int i = 0; i < C; ++i){
            coef_decomp.emplace_back(tmp_coef);
            tmp_coef *= conv<ZZ_p>(ZZ(1) << B);
        }
        ZZ_p comb_decomp;
        for(int i = 0; i < C; ++i){
            comb_decomp += coef_decomp[i] * proof.eval_proof[i].eval;
        }
        // compare with single-eval claimed eval (from merged proof.se.eval)
        if(comb_decomp != proof.se.eval) return false;

        ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenge);
        ZZ_p packed_eval;
        ZZ_p power3(1);
        for(int i = 0; i < C; ++i){
            packed_eval += power3 * proof.eval_proof[C + i].eval;
            power3 *= 3;
        }

        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_poly(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j)
                g_poly[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            batch_inv_ZZp(g_poly.data(), g_inv.data(), table_range);

            const vector<ZZ_p>& table_challenge = is_lex_lookup ? challenge_lex : challenge_B;
            const vector<ZZ_p>& table_eq_challenge = is_lex_lookup ? eq_challenge_lex : eq_challenge_B;
            const ZZ_p eq_r_table = eq_eval_scalar(table_eq_challenge, table_challenge);
            const ZZ_p g_eval = multilinear_eval_ZZp(g_poly, table_challenge);
            const ZZ_p g_inv_eval = multilinear_eval_ZZp(g_inv, table_challenge);

            const ZZ_p input_eval = is_lex_lookup ? packed_eval : proof.eval_proof[i].eval;
            const ZZ_p output_eval = is_lex_lookup ? packed_eval : proof.eval_proof[C + i].eval;
            ZZ_p tmp = input_eval + gamma * output_eval + beta;
            ZZ_p tmp0 = eq_r * tmp * proof.eval_proof[2 * C + i].eval;
            ZZ_p tmp1 = proof.eval_proof[2 * C + i].eval;
            if(tmp0 != vproof_rsum0[i][0] || tmp1 != vproof_rsum0[i][1]) return false;

            ZZ_p mul_eval = multilinear_eval_ZZp(proof.multiplicity[i], table_challenge);
            tmp1 = mul_eval * g_inv_eval;
            if(vproof_rsum1[i][0] != (eq_r_table * g_eval * g_inv_eval) || tmp1 != vproof_rsum1[i][1]) return false;
        }
       
        // -------- (3) derive r_all = H(com||evals_small) and verify code_test algebra --------
        std::vector<std::vector<Fp>> r0_small;
        vector<vector<uint64_t>> r_all;
        derive_r_all_from_com_evals_small(r_all, &r0_small, com, R, proof.evals_small);

        // project union opened -> ct opened
        vector<uint64_t> ct_open_msg;
        vector<uint8_t>  ct_open_par;
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        project_opened_msg_cols(ct_open_msg, proof.open, proof.ct.Q1_cols, R);
        project_opened_par_cols_bytes(ct_open_par, proof.open, proof.ct.Q2_cols, leaf_bytes);

        if (!verify_code_test_algebra_only(R, proof.ct, r_all, ct_open_msg, ct_open_par)) return false;

        // -------- (4) verify single_eval algebra (using same union open) --------
        vector<uint64_t> se_open_msg;
        vector<uint8_t>  se_open_par;
        project_opened_msg_cols(se_open_msg, proof.open, proof.se.Q1_cols, R);
        project_opened_par_cols_bytes(se_open_par, proof.open, proof.se.Q2_cols, leaf_bytes);

        if (!verify_single_eval_algebra_only(R, challenge, proof.se, se_open_msg, se_open_par)) return false;

        // -------- (5) binding check from batch_eval  --------
        std::vector<std::vector<Fp>> r1_small(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            r1_small[i] = build_r1_msb_fpE(small[i], pt_logk_small[i], k);
        }

       
        for(int i=0;i<F_small;++i){
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            std::vector<Fp> w_small = w_coeffs_to_fp_vec(proof.ct.per_field[i].w_coeffs, small[i].r, small[i].p, k);
            Fp acc = Fp(0);
            for (uint32_t j=0; j<k; ++j) acc += w_small[j] * r1_small[i][j];

            Fp t2 = Fp(0);
            for (uint32_t rr=0; rr<R; ++rr) t2 += r0_small[i][rr] * proof.evals_small[i][rr];
            if (t2 != acc) return false;
        }

        return true;
    }



};



static inline double pcs_code_test_amrotized_proof_KB(const MFPCS& pcs, const MFProverState& st,
                                               const MFCodeTestProof& pf, size_t& byte_len,
                                               bool include_merkle_idx = false)
{
    double res = 0;

    for(int i = 0; i < pf.per_field.size(); ++i){
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);

        auto ri = pcs.small[i].r;

        // w: k extension field elements
        res += (size_t)pcs.k * FpB;

        // v: k * r_i field elements over big field
        res += (size_t)pcs.k * ri * byte_len;
    }

    res = res/(1024.0 * st.rows);
    
    // // opened columns data
    // bytes += pf.opened_msg_cols.size() * sizeof(uint64_t);
    // bytes += pf.opened_par_cols_bytes.size();

    // // Merkle multiproof siblings
    // bytes += merkle_multiproof_bytes(pf.mp_msg, include_merkle_idx);
    // bytes += merkle_multiproof_bytes(pf.mp_par, include_merkle_idx);

    return res;
}

static inline double pcs_batch_eval_amrotized_proof_KB(const MFPCS& pcs, const MFProverState& st,
                                                const MFBatchEvalProof& pf, size_t& byte_len,
                                                bool include_merkle_idx = false)
{
    size_t bytes = 0;
    for(int i = 0; i < pf.ct.per_field.size(); ++i){
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);

        bytes += pf.evals_small[i].size() * FpB; 
    }

    double res = bytes/(1024.0 * st.rows);
    
    res += pcs_code_test_amrotized_proof_KB(pcs, st, pf.ct, byte_len, include_merkle_idx);
    return res;
}


static inline double pcs_range_amrotized_proof_KB(const MFPCS& pcs, const MFProverState& st,
                                                MFRangeProof& pf, size_t& byte_len,
                                                bool include_merkle_idx = false)
{
    size_t bytes = 0;
    
    for (const auto& multiplicity : pf.multiplicity)
        bytes += multiplicity.size() * byte_len;

    bytes += pf.RSum_H.size() * byte_len;

    bytes += pf.RSum_proof0.size() * pf.RSum_proof0[0].byte_size();

    bytes += pf.RSum_proof1.size() * pf.RSum_proof1[0].byte_size();

    bytes += pf.com.size() * Hash::DIGEST_SIZE;

    for(int i = 0; i < pf.eval_proof.size(); ++i){
        bytes += pcs_eval_proof_bytes(pcs.k, pf.eval_proof[i], byte_len);
    }

    // single_eval
    bytes += byte_len;
    bytes += pf.single_eval_proof.v_coeffs.size() * byte_len;
    
    double res = bytes/(1024.0 * st.rows);
    
    return res;
}


static inline double pcs_merkle_amrotized_proof_KB(const MFPCS& pcs, const MFProverState& st, const MFCodeTestProof& ct, const SingleEvalProof& se, 
                                    size_t byte_len, bool include_merkle_idx = false){
    auto ct_Q1 = ct.Q1_cols;
    auto ct_Q2 = ct.Q2_cols;

    auto se_Q1 = se.Q1_cols;
    auto se_Q2 = se.Q2_cols;

    vector<uint32_t> new_Q1, new_Q2;
    new_Q1.reserve(ct_Q1.size() + se_Q1.size());
    set_union(ct_Q1.begin(), ct_Q1.end(), se_Q1.begin(), se_Q1.end(), std::back_inserter(new_Q1));
    new_Q2.reserve(ct_Q2.size() + se_Q2.size());
    set_union(ct_Q2.begin(), ct_Q2.end(), se_Q2.begin(), se_Q2.end(), std::back_inserter(new_Q2));

    auto mp_msg = merkle_open_multi_1based(st.merkle_msg.data(), st.Npad_msg, new_Q1);
    auto mp_par = merkle_open_multi_1based(st.merkle_par.data(), st.Npad_par, new_Q2);

    // opened columns data
    double res = 0;
    res += new_Q1.size() * sizeof(uint64_t);
    res += new_Q2.size() * (pcs.F_small * sizeof(uint64_t) + byte_len);
    res = res/1024.0;

    // Merkle multiproof siblings
    size_t bytes = 0;
    bytes += merkle_multiproof_bytes(mp_msg, include_merkle_idx);
    bytes += merkle_multiproof_bytes(mp_par, include_merkle_idx);
    res += bytes/(1024.0 * st.rows);

    return res;
}



// Compute the amortized proof size (in KBytes) of an MFWellFormedProof returned by batch_eval_whole.
static inline double pcs_batch_eval_whole_amortized_proof_KB(const MFPCS& pcs, const MFProverState& st,
                                                              const MFWellFormedProof& pf, size_t byte_len,
                                                              bool include_merkle_idx = false)
{
    size_t bytes = 0;

    // ---- (A) Range proof part ----

    // multiplicity: C limb lookup vectors plus one small lex lookup vector
    for (size_t i = 0; i < pf.multiplicity.size(); ++i)
        bytes += pf.multiplicity[i].size() * byte_len;

    // RSum_H: C+1 big field elements
    bytes += pf.RSum_H.size() * byte_len;

    // RSum_proof0, RSum_proof1: C+1 RSum_Proof_ZZp each
    for (size_t i = 0; i < pf.RSum_proof0.size(); ++i)
        bytes += const_cast<RSum_Proof_ZZp&>(pf.RSum_proof0[i]).byte_size();
    for (size_t i = 0; i < pf.RSum_proof1.size(); ++i)
        bytes += const_cast<RSum_Proof_ZZp&>(pf.RSum_proof1[i]).byte_size();

    // com: 3C+1 PCS commitments (limbs, comparison outputs, and inverses)
    bytes += pf.com.size() * Hash::DIGEST_SIZE;

    // eval_proof: 3C+1 PCS evaluation proofs
    for (size_t i = 0; i < pf.eval_proof.size(); ++i)
        bytes += pcs_eval_proof_bytes(pcs.k, pf.eval_proof[i], byte_len);
    
    // ---- (B) Batch eval: evals_small ----
    for (int i = 0; i < pcs.F_small; ++i) {
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);
        bytes += pf.evals_small[i].size() * FpB;
    }

    // ---- (C) Code test core ----
    for (int i = 0; i < pcs.F_small; ++i) {
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);
        long ri = pcs.small[i].r;

        // w_coeffs: k extension field elements
        bytes += (size_t)pcs.k * FpB;
        // v_coeffs: k * r_i big field elements
        bytes += (size_t)pcs.k * ri * byte_len;
    }

    // ---- (D) Single eval core ----
    // eval: 1 big field element
    bytes += byte_len;
    // v_coeffs: k big field elements
    bytes += pf.se.v_coeffs.size() * byte_len;

    // ---- (E) Merkle open once ----
    // Compute the tight byte width for each small field element
    // (use ceil(log2(p))/8 instead of sizeof(uint64_t))
    size_t master_field_bytes = ((size_t)NTL::NumBits(pcs.small[0].p) + 7) / 8;

    // opened_msg_cols: |Q1_union| * rows elements, each stored with tight byte width
    bytes += pf.open.opened_msg_cols.size() * master_field_bytes;

    // opened_par_cols_bytes: |Q2_union| columns, each column has
    //   F_small small-field elements per row + 1 big-field element per row, times rows
    size_t Q2_size = pf.open.Q2_cols.size();
    uint32_t R = st.rows;
    size_t tight_par_col_bytes = 0;
    for (int f = 0; f < pcs.F_small; ++f) {
        size_t field_bytes_f = ((size_t)NTL::NumBits(pcs.small[f].p) + 7) / 8;
        tight_par_col_bytes += (size_t)R * field_bytes_f;
    }
    tight_par_col_bytes += (size_t)R * byte_len; // big field
    bytes += Q2_size * tight_par_col_bytes;

    // Merkle multiproof siblings
    bytes += merkle_multiproof_bytes(pf.open.mp_msg, include_merkle_idx);
    bytes += merkle_multiproof_bytes(pf.open.mp_par, include_merkle_idx);

    // ---- (F) Two commitment hashes ----
    bytes += 2 * Hash::DIGEST_SIZE;

    double amortized_KB = bytes / (1024.0 * st.rows);
    return amortized_KB;
}


// Compute the amortized proof size (in KBytes) of range proof component
static inline double rangeproof_amortized_proof_KB(const MFPCS& pcs, const MFProverState& st,
                                                              const MFWellFormedProof& pf, size_t byte_len,
                                                              bool include_merkle_idx = false)
{
    size_t bytes = 0;

    // ---- (A) Range proof part ----

    // multiplicity: C limb lookup vectors plus one small lex lookup vector
    for (size_t i = 0; i < pf.multiplicity.size(); ++i)
        bytes += pf.multiplicity[i].size() * byte_len;

    // RSum_H: C+1 big field elements
    bytes += pf.RSum_H.size() * byte_len;

    // RSum_proof0, RSum_proof1: C+1 RSum_Proof_ZZp each
    for (size_t i = 0; i < pf.RSum_proof0.size(); ++i)
        bytes += const_cast<RSum_Proof_ZZp&>(pf.RSum_proof0[i]).byte_size();
    for (size_t i = 0; i < pf.RSum_proof1.size(); ++i)
        bytes += const_cast<RSum_Proof_ZZp&>(pf.RSum_proof1[i]).byte_size();

    // com: 3C+1 PCS commitments (limbs, comparison outputs, and inverses)
    bytes += pf.com.size() * Hash::DIGEST_SIZE;

    // eval_proof: 3C+1 PCS evaluation proofs
    for (size_t i = 0; i < pf.eval_proof.size(); ++i)
        bytes += pcs_eval_proof_bytes(pcs.k, pf.eval_proof[i], byte_len);

    double amortized_KB = bytes / (1024.0 * st.rows);
    return amortized_KB;
}
