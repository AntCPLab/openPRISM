#pragma once
#include "vole_zk.h"

struct ZKMFCommitment {
    hash_digest root_msg;
    hash_digest root_par;
};

struct ZKMFProverState {
    uint32_t rows = 0;
    // witness material
    vector<uint64_t> message_flat;   // rows*k (master field reduced mod p0)
    vector<ZZ_p> message_big_flat;
    vector<uint64_t> masked_message_flat; // over master field p0

    // parity: small field-major [f][row][u]
    vector<uint64_t> parity64_flat;  // F_small*rows*(n-k)
    vector<uint64_t> masked_parity64_flat; 
    // parity big: [row][u]
    vector<ZZ_p> parity_big_flat;    // rows*(n-k)
    vector<ZZ_p> masked_parity_big_flat;

    // merkle trees (1-based)
    uint32_t Npad_msg = 0, Npad_par = 0;
    vector<hash_digest> merkle_msg;
    vector<hash_digest> merkle_par;
};

struct ZKMFCodeTestCore {
    struct PerField {
        vector<uint64_t> d_w_coeffs; // masked w_coeffs, size k*r_i
        vector<ZZ_p> d_v_coeffs;     // masked v_coeffs, size k*r_i
        vector<ZZ_p> d_w_coeffs_big; // masked w_coeffs_big, w_coeffs_big = w_coeffs over big field, size k*r_i
        MOD_proof_simple proof_w_coeffs_big;
        vector<ZZ_p> d_fold_diff; // masked fold_diff, fold_diff = (v_coeffs - w_coeffs_big)/pi
        hash_digest tag_h_digest;
        bool ok = true;

        // RS proximity check
        hash_digest hd_p_check;
        vector<uint64_t> d_msg_opened;
    };
    vector<PerField> per_field;
    bool ok = true;

    vector<ZZ_p> d_msg_opened_big;
    hash_digest hd_p_check_big;
    MOD_proof proof_msg_opened;

    vector<uint32_t> Q1_cols; // derived by FS(com)
    vector<uint32_t> Q2_cols;
};

struct ZKSingleEvalCore {
    vector<ZZ_p> d_v_coeffs;        // masked_v_coeffs, length k
    ZZ_p tag_eval, eval;

    vector<ZZ_p> d_msg_opened_big;
    MOD_proof_simple proof_msg_opened_big;
    hash_digest hd_p_check_big;

    // for check
    vector<uint64_t> msg_open;
    vector<ZZ_p> mactag_msg_open_big;

    vector<uint32_t> Q1_cols;     // derived by FS(com, s_logkR)
    vector<uint32_t> Q2_cols;
};

struct ZKMFWellFormedProof {
    // range proof part
    vector<vector<ZZ_p>> d_multiplicity;
    vector<ZZ_p> d_RSum_H;
    vector<ZKRationalSumcheckProofZZp> RSum_proof0, RSum_proof1;
    vector<ZZ_p> tag_Rsum_proof1;
    vector<ZKCommitment> com;
    vector<ZKPCSEvalProof_ZZp> eval_proof;
    vector<ZZ_p> vole_mult_proof;
    vector<ZZ_p> d_mul_res;
    vector<ZZ_p> tag_Rsum_proof0;

    // batch evaluations
    vector<vector<Fp>> evals_small; // Unless required, this will not be revealed to verifier
    vector<vector<Fp>> d_evals_small; 
    vector<Fp> tag_zero; 
    
    // well-formedness subproofs
    ZKMFCodeTestCore ct;               // code-test core (no merkle)
    ZKSingleEvalCore se;               // single-eval core (no merkle)

    // one Merkle open for both ct and se
    MerkleOpenOnce open;
};


struct ZK_MFPCS {
    // ---------- params ----------
    int F_small = 0;     // number of small fields
    int F_total = 0;     // F_small + 1 big field
    size_t k = 0, n = 0;
    size_t parity_len = 0;

    mutable vector<Fp> Delta;
    mutable vector<VolePoolBase> basePool;
    mutable vector<VolePoolExt> extPool;

    // repetition / query
    size_t Q = 0;      // |Q1|+|Q2|
    mutable vector<SmallField> small;

    // big field
    mutable ZZ prime_big;
    StandardRS_Encoder_ZZp rs_big;

    mutable ZZ_p Delta_big;
    mutable VolePoolZZp bigPool;

    // binary
    mutable VolePoolBinary binaryPool;
    mutable block Delta_binary;

    // range_proof info
    RangeProofInfo info;
    mutable vector<ZK_PCS_Brakedown_ZZp> zkpcs_rp;

    // Keep track of which VOLE slices were consumed by the last commit/code_test/batch_eval on each side.
    // In real deployment prover & verifier are separate processes; here we keep both pointers.
    mutable vector<size_t> base_commit_start; // start offset of Uc slice in basePool arrays for current commitment

    mutable vector<Mod_pre_data_simple> pre_info_ct;
    mutable Mod_pre_data_simple pre_info_se;
    mutable Mod_pre_data pre_info_mod_ct;
    mutable Mod_pre_data pre_info_mod_se;

    ZK_MFPCS(const vector<uint64_t>& primes_small,
          const vector<long>& ext_deg_small,
          const vector<StandardRS_Encoder64>& rs64_list,
          const ZZ& prime_big_,
          const StandardRS_Encoder_ZZp& rs_big_,
          const RangeProofInfo& info_,
          uint32_t lambda_bits = 128)
        : prime_big(prime_big_), rs_big(rs_big_), info(info_)
    {
        if (primes_small.empty()) throw std::runtime_error("ZK_MFPCS: empty primes");
        if (primes_small.size() != ext_deg_small.size()) throw std::runtime_error("ZK_MFPCS: ext_deg size mismatch");
        if (primes_small.size() != rs64_list.size()) throw std::runtime_error("ZK_MFPCS: rs64 size mismatch");

        F_small = (int)primes_small.size();
        F_total = F_small + 1;

        small.resize(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].p = primes_small[i];
            small[i].r = ext_deg_small[i];
            small[i].rs = rs64_list[i];
            if (small[i].p == 0 || small[i].r <= 0) throw std::runtime_error("ZK_MFPCS: bad field params");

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
                throw std::runtime_error("ZK_MFPCS: all RS encoders must share (k,n)");
        }
        if (rs_big.k != k || rs_big.n != n)
            throw std::runtime_error("ZK_MFPCS: big RS encoder must share (k,n)");
        parity_len = n - k;

        // delta = 0.5*(1-rate), Q = ceil(-lambda/log2(1-delta))
        double rate = rs64_list[0].rate;
        double delta = 0.5 * (1.0 - rate);
        Q = (uint32_t)std::ceil(-(double)lambda_bits / std::log2(1.0 - delta));
        if (Q == 0 || Q > n) throw std::runtime_error("ZK_MFPCS: bad Q");

        NTL::ZZ_p::init(prime_big);
    }

    // ---------------- TTP initialize VOLE pools ----------------
    void ttp_init_vole(vector<size_t>& num_base, vector<size_t>& num_ext, size_t num_big, size_t num_big_for_rp, size_t num_binary, size_t R, uint64_t seed=12345) {
        assert(num_base.size() == F_small);
        assert(num_base.size() == F_small);
        
        SetSeed(to_ZZ((unsigned long)seed));

        Delta.resize(F_small);
        basePool.resize(F_small);
        extPool.resize(F_small);
        for(int i = 0; i < F_small; ++i){
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            Delta[i] = random_zz_pE();

            basePool[i] = random_vole_base(num_base[i], Delta[i]);
            extPool[i] = random_vole_ext(num_ext[i], Delta[i]);
        }

        ZZ_p::init(prime_big);
        Delta_big = random_ZZ_p();
        
        bigPool = random_vole_ZZp(num_big, Delta_big);
        bigPool.ptrP = bigPool.ptrV = 0;

        base_commit_start.resize(F_total, 0);

        PRG prg;
        prg.random_block(&Delta_binary);
        binaryPool = random_vole_binary(num_binary, Delta_binary);

        // generate preprocessing values that will be used in zk_code_test_core
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            long ri = small[i].r;
            size_t needed_length = (size_t)k * (size_t)ri;
            auto predata = ttp_init_mod_pre_data_simple(small[i], prime_big, Delta[i], Delta_big, Delta_binary, needed_length);
            pre_info_ct.emplace_back(predata);
        }

        pre_info_mod_ct = ttp_init_mod_pre_data(small, prime_big, Delta, Delta_big, Delta_binary, Q/2 * R);
        pre_info_mod_se = ttp_init_mod_pre_data(small, prime_big, Delta, Delta_big, Delta_binary, Q/2 * R);

        pre_info_se = ttp_init_mod_pre_data_simple(small[0], prime_big, Delta[0], Delta_big, Delta_binary, Q/2 * R);

        // generate random vole that will be used in zkpcs
        // C limbs, C comparison outputs, C limb-lookup inverses, and one
        // inverse for the packed lexicographic lookup.
        auto poly_size = 3 * info.C + 1;
        for(int i = 0; i < poly_size; ++i){
            auto pcs_cur = ZK_PCS_Brakedown_ZZp(prime_big, rs_big);
            pcs_cur.ttp_init_vole(num_big_for_rp, Delta_big);
            zkpcs_rp.emplace_back(pcs_cur);
        }
    }

    ZKMFCommitment zk_commit(ZKMFProverState& st, const vector<vector<uint64_t>>& matrix_rows_k) const {
        if (matrix_rows_k.empty()) throw std::runtime_error("ZK_MFPCS::zk_commit: empty");
        uint32_t R = (uint32_t)matrix_rows_k.size();
        for (uint32_t r = 0; r < R; ++r)
            if (matrix_rows_k[r].size() != k) throw std::runtime_error("ZK_MFPCS::zk_commit: bad row length");
        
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

        // masked message_flat and parity_flat
        size_t need_p0 = (size_t)R * (size_t)n;
        size_t need_msg = (size_t)R * (size_t)k;
        size_t need_others = (size_t)R * (size_t)parity_len;
        for(int i = 0; i < F_small; ++i){
            if(i == 0){
                if (basePool[i].ptrP + need_p0 > basePool[i].U.size()) throw std::runtime_error("zk_commit: not enough base VOLE");
                if (basePool[i].ptrV + need_p0 > basePool[i].K.size()) throw std::runtime_error("zk_commit: not enough base VOLE (verifier)");
                base_commit_start[0] = basePool[0].ptrP; // same as ptrV before increment if in sync
                continue;
            } 
            if (basePool[i].ptrP + need_others > basePool[i].U.size()) throw std::runtime_error("zk_commit: not enough base VOLE");
            if (basePool[i].ptrV + need_others > basePool[i].K.size()) throw std::runtime_error("zk_commit: not enough base VOLE (verifier)");
            base_commit_start[i] = basePool[i].ptrP; // same as ptrV before increment if in sync
        }
        if (bigPool.ptrP + need_others > bigPool.U.size()) throw std::runtime_error("zk_commit: not enough big VOLE");
        if (bigPool.ptrV + need_others > bigPool.K.size()) throw std::runtime_error("zk_commit: not enough big VOLE (verifier)");
        base_commit_start[F_small] = bigPool.ptrP;

        st.masked_message_flat.resize((size_t)R * (size_t)k);
        st.masked_parity64_flat.resize((size_t)F_small * (size_t)R * (size_t)parity_len);
        st.masked_parity_big_flat.resize((size_t)R * (size_t)parity_len);

        // dealing with p0
        for(int i = 0; i < need_msg; ++i){
            uint64_t u = basePool[0].U[basePool[0].ptrP + i] % small[0].p;
            st.masked_message_flat[i] = (st.message_flat[i] >= u) ? (st.message_flat[i] - u) : (st.message_flat[i] + small[0].p - u);
        }
        for(int i = 0; i < need_others; ++i){
            uint64_t u = basePool[0].U[basePool[0].ptrP + need_msg + i] % small[0].p;
            st.masked_parity64_flat[i] = (st.parity64_flat[i] >= u) ? (st.parity64_flat[i] - u) : (st.parity64_flat[i] + small[0].p - u);
        }
        basePool[0].ptrP += need_p0;
        basePool[0].ptrV += need_p0;

        // dealing with the rest small fields
        for(int i = 1; i < F_small; ++i){
            uint64_t pi = small[i].p;
            for(int j = 0; j < need_others; ++j){
                size_t index = i * need_others + j;
                uint64_t u = basePool[i].U[basePool[i].ptrP + j] % pi;
                st.masked_parity64_flat[index] = (st.parity64_flat[index] >= u) ? (st.parity64_flat[index] - u) : (st.parity64_flat[index] + pi - u);
            }
            basePool[i].ptrP += need_others;
            basePool[i].ptrV += need_others;
        }

        // dealing with the big field
        for(int i = 0; i < need_others; ++i){
            ZZ_p u = bigPool.U[bigPool.ptrP + i];
            st.masked_parity_big_flat[i] = st.parity_big_flat[i] - u;
        }
        bigPool.ptrP += need_others;
        bigPool.ptrV += need_others;

        // Merkle commit on masked columns
        // Merkle msg: leaves are column hashes
        uint32_t real_leaves_msg = k;
        st.Npad_msg = next_pow2_u32(real_leaves_msg);
        vector<hash_digest> leaves_msg(st.Npad_msg);
        vector<uint64_t> colbuf(R);
        for (uint32_t j = 0; j < real_leaves_msg; ++j) {
            for (uint32_t r = 0; r < R; ++r)
                colbuf[r] = st.masked_message_flat[(size_t)r * k + j];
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
                    uint64_t x = st.masked_parity64_flat[((size_t)f * R + r) * (size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            // big
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes, st.masked_parity_big_flat[(size_t)r * parity_len + u], byte_len_big);
            }
            emp::Hash::hash_once(leaves_par[u].h, col_bytes.data(), col_bytes.size());
        }
        for (uint32_t u = real_leaves_par; u < st.Npad_par; ++u) leaves_par[u] = hash_digest();
        st.merkle_par.assign(2 * (size_t)st.Npad_par, hash_digest());
        build_merkle_tree_1based(leaves_par.data(), st.Npad_par, st.merkle_par.data());
        hash_digest root_par = st.merkle_par[1];

        ZKMFCommitment com{root_msg, root_par};
        return com;
    }

    ZKMFCodeTestCore zk_code_test_core(const ZKMFCommitment& com,
                                const ZKMFProverState& st,
                                const vector<vector<uint64_t>>& r_all) const
    {
        if (st.rows == 0) throw std::runtime_error("ZK_MFPCS::zk_code_test_core: call commit first");
        if ((int)r_all.size() != F_small) throw std::runtime_error("ZK_MFPCS::zk_code_test_core: r size != F_small");
        ZKMFCodeTestCore pi;
        pi.per_field.resize(F_small);
        pi.ok = true;

        const uint32_t R = st.rows;

        NTL::ZZ_p::init(prime_big);
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;

        vector<unsigned char> prg_seed(32);
        vector<vector<Fp>> mactag_wprime_all(F_small);
        vector<vector<ZZ_p>> mactag_vprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            size_t ri = small[i].r;
            const auto& rs = small[i].rs;
            auto& outi = pi.per_field[i];
            size_t needed_length = k * ri;
            vector<uint64_t> w_coeffs(needed_length);
            vector<ZZ_p> v_coeffs(needed_length);

            for (size_t row = 0; row < R; ++row) {
                const uint64_t* rrow = &r_all[i][row * ri];
                const uint64_t* Mrow = &st.message_flat[row * k];

                // Precompute ZZ_p conversions of rrow to avoid repeated conv() in inner loop
                std::vector<ZZ_p> rrow_ZZp(ri);
                for (long t = 0; t < ri; ++t) {
                    rrow_ZZp[t] = NTL::conv<ZZ_p>(NTL::ZZ(rrow[t]));
                }

                for (uint32_t j = 0; j < k; ++j) {
                    uint64_t a = Mrow[j];
                    uint64_t am = a % p_i;
                    ZZ_p A = NTL::conv<ZZ_p>(NTL::ZZ(a));

                    size_t base = j * ri;
                    for (size_t t = 0; t < ri; ++t) {
                        __uint128_t mul = (__uint128_t)(rrow[t] % p_i) * (__uint128_t)am;
                        uint64_t add = (uint64_t)(mul % p_i);
                        uint64_t x = w_coeffs[base + t] + add;
                        if (x >= p_i) x -= p_i;
                        w_coeffs[base + t] = x;

                        // Use precomputed rrow_ZZp instead of converting in inner loop
                        v_coeffs[base + t] += rrow_ZZp[t] * A;
                    }
                }
            }

            // using vole to mask the vectors
            outi.d_w_coeffs.resize(needed_length, 0);
            outi.d_v_coeffs.resize(needed_length, ZZ_p(0));
            if (basePool[i].ptrP + needed_length > basePool[i].U.size()) throw std::runtime_error("zk_code_test_core: not enough ext VOLE");
            size_t ptr_start = basePool[i].ptrP;
            for(size_t j = 0; j < needed_length; ++j){
                outi.d_w_coeffs[j] = (w_coeffs[j] + p_i - (basePool[i].U[ptr_start + j] % p_i)) % p_i;
            }
            auto mactag_w_coeffs = &basePool[i].T[ptr_start];
            basePool[i].ptrP += needed_length;

            if (bigPool.ptrP + 4 * needed_length > bigPool.U.size()) throw std::runtime_error("zk_code_test_core: not enough big VOLE");
            ptr_start = bigPool.ptrP;
            for(size_t j = 0; j < needed_length; ++j){
                outi.d_v_coeffs[j] = v_coeffs[j] - bigPool.U[ptr_start + j];
            }
            auto mactag_v_coeffs = &bigPool.T[ptr_start];
            bigPool.ptrP += needed_length;

            // prove w_coeffs = v_coeffs % p_i
            // a) obtain [w_coeffs_big] over the big field
            vector<ZZ_p> w_coeffs_big(needed_length);
            outi.d_w_coeffs_big.resize(needed_length);
            ptr_start = bigPool.ptrP;
            for(size_t j = 0; j < needed_length; ++j){
                w_coeffs_big[j] = to_ZZ_p(w_coeffs[j]);
                outi.d_w_coeffs_big[j] = w_coeffs_big[j] - bigPool.U[ptr_start + j];
            }
            auto mactag_w_coeffs_big = &bigPool.T[ptr_start];
            bigPool.ptrP += needed_length;
            // b) prove [w_coeffs_big] is correctly computed
            outi.proof_w_coeffs_big = volezk_mod_prover_simple(small[i], prime_big, w_coeffs, mactag_w_coeffs, mactag_w_coeffs_big, 
                prg_seed, pre_info_ct[i], binaryPool, bigPool, needed_length);

            // c) obtain [fold_diff] over the big field
            vector<ZZ_p> fold_diff(needed_length);
            outi.d_fold_diff.resize(needed_length);
            ptr_start = bigPool.ptrP;
            for(size_t j = 0; j < needed_length; ++j){
                fold_diff[j] = (v_coeffs[j] - w_coeffs_big[j])/p_i;
                outi.d_fold_diff[j] = fold_diff[j] - bigPool.U[ptr_start + j];
            }
            auto mactag_fold_diff = &bigPool.T[ptr_start];
            bigPool.ptrP += needed_length;

            // d) compute [h] = [v_coeffs] - [w_coeffs_big] - [fold_diff] * pi, where h shuld be 0
            vector<ZZ_p> mactag_h(needed_length);
            vector<uint8_t> tr;
            for(int j = 0; j < needed_length; ++j){
                mactag_h[j] = mactag_v_coeffs[j] - mactag_w_coeffs_big[j] - mactag_fold_diff[j] * p_i;
                fs_append_ZZp(tr, mactag_h[j], byte_len_big);
            }
            emp::Hash::hash_once(outi.tag_h_digest.h, tr.data(), tr.size());

            // for RS proximity check
            mactag_wprime_all[i].resize(n * ri);
            vector<Fp> msg_coeff(k);
            for(long t = 0; t < ri; ++t){
                vector<Fp> code_coeff;
                for (size_t j = 0; j < k; ++j) msg_coeff[j] = mactag_w_coeffs[j* ri + t];
                rs_encode_fp_vector_coeffwise(rs, p_i, ri, msg_coeff, code_coeff);
                for (size_t j = 0; j < n; ++j) mactag_wprime_all[i][j* ri + t] = code_coeff[j];
            }
            mactag_vprime_all[i].resize(n * ri);
            vector<ZZ_p> msg_zzp(k), par_zzp(parity_len);
            for (long t = 0; t < ri; ++t) {
                for (size_t j = 0; j < k; ++j) msg_zzp[j] = mactag_v_coeffs[j* ri + t];
                rs_big.encode_part_packed_inplace(msg_zzp.data(), par_zzp.data());
                for (size_t j = 0; j < k; ++j) mactag_vprime_all[i][j* ri + t] = msg_zzp[j];
                for (size_t u = 0; u < parity_len; ++u) mactag_vprime_all[i][(k+u)*ri + t] = par_zzp[u];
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

        uint32_t Q1 = Q/2;
        uint32_t Q2 = Q/2;
        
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

        // for RS proximity check
        long num_opened = pi.Q1_cols.size() * R;
        vector<vector<uint64_t>> msg_opened(F_small);
        vector<Fp*> mactag_msg_opened(F_small);
        ZZ_p* mactag_msg_opened_big = new ZZ_p[num_opened];
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            size_t ri = small[i].r;
            auto& outi = pi.per_field[i];
            auto p_i = small[i].p;

            vector<Fp> pcheck;
            vector<long> pcheck_ser;

            msg_opened[i].resize(num_opened);
            mactag_msg_opened[i] = new Fp[num_opened];

            // Check message columns (Q1)
            if(i == 0){
                // Message columns are stored in basePool[0] (master field)
                pi.d_msg_opened_big.resize(num_opened);
                for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                    size_t c = pi.Q1_cols[idx];
                    Fp acc = Fp(0);
                    for (size_t row = 0; row < R; ++row) {
                        size_t msg_off = base_commit_start[0] + row * k + c;
                        Fp tag_col = basePool[0].T[msg_off];
                        msg_opened[i][idx * R + row] = st.message_flat[row * k + c];
                        mactag_msg_opened[i][idx * R + row] = tag_col;
                        // r_all[i][row * ri + t] for each coefficient t
                        for (long t = 0; t < ri; ++t) {
                            //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                            acc += to_zz_p(r_all[i][row * ri + t]) * tag_col;
                        }

                        pi.d_msg_opened_big[idx * R + row] = msg_opened[i][idx * R + row] - bigPool.U[bigPool.ptrP];
                        mactag_msg_opened_big[idx * R + row] = bigPool.T[bigPool.ptrP++];
                    }

                    // Subtract mactag_wprime for column c
                    for (long t = 0; t < ri; ++t) {
                        acc -= mactag_wprime_all[i][c * ri + t];
                    }
                    pcheck.push_back(acc);
                }
            }
            else{
                outi.d_msg_opened.resize(num_opened);
                assert(basePool[i].ptrP + num_opened <= basePool[i].U.size());
                for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                    size_t c = pi.Q1_cols[idx];
                    Fp acc = Fp(0);
                    for (size_t row = 0; row < R; ++row) {
                        size_t off = idx * R + row;
                        msg_opened[i][off] = msg_opened[0][off] % p_i;
                        auto uu = basePool[i].U[basePool[i].ptrP];
                        if(msg_opened[i][off] >= uu) outi.d_msg_opened[off] = msg_opened[i][off] - uu;
                        else outi.d_msg_opened[off] = msg_opened[i][off] + p_i - uu;
                        mactag_msg_opened[i][off] = basePool[i].T[basePool[i].ptrP++];

                        for (long t = 0; t < ri; ++t) {
                            //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                            acc += to_zz_p(r_all[i][row * ri + t]) * mactag_msg_opened[i][off];
                        }
                    }
                    // Subtract mactag_wprime for column c
                    for (long t = 0; t < ri; ++t) {
                        acc -= mactag_wprime_all[i][c * ri + t];
                    }
                    pcheck.push_back(acc);
                }
            }
            
            // Check parity columns (Q2)
            // Parity columns for field i are stored in basePool[i]
            for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
                size_t u = pi.Q2_cols[idx];
                Fp acc = Fp(0);
                for (size_t row = 0; row < R; ++row) {
                    // Get the MAC tag for masked parity column element
                    size_t par_off = base_commit_start[i] + row * parity_len + u;
                    if(i == 0) par_off += R * k; // R * k VOLE are consumed for masking the message
                    Fp tag_par = basePool[i].T[par_off];
                    // r_all[i][row * ri + t] for each coefficient t
                    
                    for (long t = 0; t < ri; ++t) {
                        //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                        acc += to_zz_p(r_all[i][row * ri + t]) * tag_par;
                    }
                }
                // Subtract mactag_wprime for column k+u
                for (long t = 0; t < ri; ++t) {
                    acc -= mactag_wprime_all[i][(k + u) * ri + t];
                }
                pcheck.push_back(acc);
            }

            // Serialize and hash pcheck
            serialize_fp_vec_coeffs(pcheck_ser, pcheck, ri);
            emp::Hash::hash_once(outi.hd_p_check.h, pcheck_ser.data(), pcheck_ser.size() * sizeof(long));
        }

        // using vole-zk to prove the correctness of msg_opened
        pi.proof_msg_opened = volezk_mod_prover(small, prime_big, msg_opened, mactag_msg_opened, mactag_msg_opened_big, prg_seed, pre_info_mod_ct, basePool, binaryPool, bigPool, num_opened);

        vector<ZZ_p> pcheck_big;
        vector<uint8_t> pcheck_ser;
        // dealing with the big prime field
        for(int i = 0; i < F_small; ++i){
            size_t ri = small[i].r;

            // Check message columns (Q1)
            for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                size_t c = pi.Q1_cols[idx];
                ZZ_p acc;
                for (size_t row = 0; row < R; ++row) {
                    size_t off = idx * R + row;
                    for (long t = 0; t < ri; ++t) {
                        acc += r_all[i][row * ri + t] * mactag_msg_opened_big[off];
                    }
                }

                // Subtract mactag_vprime for column c
                for (long t = 0; t < ri; ++t) {
                    acc -= mactag_vprime_all[i][c * ri + t];
                }
                pcheck_big.push_back(acc);
            }

            // Check parity columns (Q2)
            for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
                size_t u = pi.Q2_cols[idx];
                ZZ_p acc;
                for (size_t row = 0; row < R; ++row) {
                    size_t par_off = base_commit_start[F_small]  + row * parity_len + u;
                    ZZ_p tag_par = bigPool.T[par_off];
                    // r_all[i][row * ri + t] for each coefficient t
                    for (long t = 0; t < ri; ++t) {
                        //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                        acc += r_all[i][row * ri + t] * tag_par;
                    }
                }
                // Subtract mactag_vprime for column k+u
                for (long t = 0; t < ri; ++t) {
                    acc -= mactag_vprime_all[i][(size_t)(k + u) * (size_t)ri + (size_t)t];
                }
                pcheck_big.push_back(acc);
            }
        }
        serialize_ZZp_vec_coeffs(pcheck_ser, pcheck_big, byte_len_big);
        emp::Hash::hash_once(pi.hd_p_check_big.h, pcheck_ser.data(), pcheck_ser.size());

        return pi;
    }

    bool verify_zk_code_test_algebra_only(uint32_t rows,
                                    ZKMFCodeTestCore& pi,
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

        // if (opened_msg_cols.size() != pi.Q1_cols.size() * (size_t)R) return false;
        // if (opened_par_cols_bytes.size() != pi.Q2_cols.size() * leaf_bytes) return false;

        // 3) cross-field consistency: w == v mod p_i
        NTL::ZZ_p::init(prime_big);
        vector<unsigned char> prg_seed(32);
        vector<vector<Fp>> mackey_w_coeffs(F_small); 
        vector<vector<ZZ_p>> mackey_v_coeffs(F_small);
        for (int i = 0; i < F_small; ++i) {
            uint64_t p_i = small[i].p;
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            long ri = small[i].r;
            size_t needed_length = (size_t)k*(size_t)ri;
           
            // compute the mackey_w_coeffs
            size_t ptr_start = basePool[i].ptrV;
            mackey_w_coeffs[i].resize(needed_length);
            Fp tmp_fp;
            auto& pi_i = pi.per_field[i];
            for (size_t t = 0; t < needed_length; ++t) {
                mul(tmp_fp,  pi_i.d_w_coeffs[t], Delta[i]);
                add(mackey_w_coeffs[i][t], tmp_fp, basePool[i].K[ptr_start + t]);
            }
            basePool[i].ptrV += needed_length;

            // compute the mackey_v_coeffs
            ptr_start = bigPool.ptrV;
            mackey_v_coeffs[i].resize(needed_length);
            ZZ_p tmp_zzp;
            for (size_t t = 0; t < needed_length; ++t) {
                mul(tmp_zzp,  pi_i.d_v_coeffs[t], Delta_big);
                add(mackey_v_coeffs[i][t], tmp_zzp, bigPool.K[ptr_start + t]);
            }
            bigPool.ptrV += needed_length;

            // verify w_coeffs = v_coeffs % p_i
            // a) obtain [w_coeffs_big] over the big field
            vector<ZZ_p> mackey_w_coeffs_big(needed_length);
            ptr_start = bigPool.ptrV;
            for (size_t t = 0; t < needed_length; ++t) {
                mul(tmp_zzp,  pi_i.d_w_coeffs_big[t], Delta_big);
                add(mackey_w_coeffs_big[t], tmp_zzp, bigPool.K[ptr_start + t]);
            }
            bigPool.ptrV += needed_length;

            // b) prove [w_coeffs_big] is correctly computed
            if(!volezk_mod_verifier_simple(small[i], prime_big, Delta[i], Delta_big, Delta_binary,
                        mackey_w_coeffs[i].data(), mackey_w_coeffs_big.data(),  pi_i.proof_w_coeffs_big, prg_seed, 
                        pre_info_ct[i], binaryPool, bigPool, needed_length)){
                cout << "vole-zk for mod (w_coeffs) fails\n";
                return false;
            }
            
            // c) obtain [fold_diff] over the big field
            vector<ZZ_p> mackey_fold_diff(needed_length);
            ptr_start = bigPool.ptrV;
            for (size_t t = 0; t < needed_length; ++t) {
                mul(tmp_zzp,  pi_i.d_fold_diff[t], Delta_big);
                add(mackey_fold_diff[t], tmp_zzp, bigPool.K[ptr_start + t]);
            }
            bigPool.ptrV += needed_length;

            // d) compute [h] = [v_coeffs] - [w_coeffs_big] - [fold_diff] * pi, where h shuld be 0
            vector<ZZ_p> mackey_h(needed_length);
            vector<uint8_t> tr;
            for(int j = 0; j < needed_length; ++j){
                mackey_h[j] = mackey_v_coeffs[i][j] - mackey_w_coeffs_big[j] - mackey_fold_diff[j] * p_i;
                fs_append_ZZp(tr, mackey_h[j], byte_len_big);
            }
            hash_digest key_h_digest;
            emp::Hash::hash_once(key_h_digest.h, tr.data(), tr.size());
            if(!equals(pi_i.tag_h_digest, key_h_digest)){
                cout << "VOLE checks for h fails\n";
                return false;
            }
        }

        // 4) RS proximity checks using opened columns
        vector<vector<Fp>> mackey_wprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            uint64_t p_i = small[i].p;
            size_t ri = small[i].r;
            const auto& rs = small[i].rs;
            vector<Fp> msg_coeff(k);
            mackey_wprime_all[i].resize(n * ri);

            for (size_t t = 0; t < ri; ++t) {
                vector<Fp> code_coeff;
                for (size_t j = 0; j < k; ++j) msg_coeff[j] = mackey_w_coeffs[i][j*ri + t];
                rs_encode_fp_vector_coeffwise(rs, p_i, ri, msg_coeff, code_coeff);
                for (size_t j = 0; j < n; ++j) mackey_wprime_all[i][j*ri + t] = code_coeff[j];
            }
        }

        vector<vector<ZZ_p>> mackey_vprime_all(F_small);
        for (int i = 0; i < F_small; ++i) {
            size_t ri = small[i].r;
            mackey_vprime_all[i].resize(n*ri);

            vector<ZZ_p> msgk(k), par(parity_len);
            for (size_t t = 0; t < ri; ++t) {
                for (size_t j = 0; j < k; ++j) msgk[j] = mackey_v_coeffs[i][j*ri + t];
                rs_big.encode_part_packed_inplace(msgk.data(), par.data());
                for (size_t j = 0; j < k; ++j) mackey_vprime_all[i][j*ri + t] = msgk[j];
                for (size_t u = 0; u < parity_len; ++u) mackey_vprime_all[i][(k+u)*ri + t] = par[u];
            }
        }

        long num_opened = pi.Q1_cols.size() * R;
        vector<Fp*> mackey_msg_opened(F_small);
        ZZ_p* mackey_msg_opened_big = new ZZ_p[num_opened];
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            size_t ri = small[i].r;
            auto& in_i = pi.per_field[i];
            auto p_i = small[i].p;

            vector<Fp> pcheck;
            vector<long> pcheck_ser;

            mackey_msg_opened[i] = new Fp[num_opened];

            // Check message columns (Q1)
            if(i == 0){
                // Message columns are stored in basePool[0] (master field)
                for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                    size_t c = pi.Q1_cols[idx];
                    Fp acc = Fp(0);
                    const uint64_t* msg_col = &opened_msg_cols[idx*(size_t)R];

                    for (size_t row = 0; row < R; ++row) {
                        size_t msg_off = base_commit_start[0] + row * k + c;
                        Fp key_col = basePool[0].K[msg_off] + msg_col[row] * Delta[0];
                        // r_all[i][row * ri + t] for each coefficient t
                        for (long t = 0; t < ri; ++t) {
                            //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                            acc += r_all[i][row * ri + t] * key_col;
                        }

                        mackey_msg_opened[i][idx * R + row] = key_col;
                        mackey_msg_opened_big[idx * R + row] = bigPool.K[bigPool.ptrV++] + pi.d_msg_opened_big[idx * R + row] * Delta_big;
                    }

                    // Subtract mactag_wprime for column c
                    for (long t = 0; t < ri; ++t) {
                        acc -= mackey_wprime_all[i][c * ri + t];
                    }
                    pcheck.push_back(acc);
                }
            }
            else{
                for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                    size_t c = pi.Q1_cols[idx];
                    Fp acc = Fp(0);
                    for (size_t row = 0; row < R; ++row) {
                        size_t off = idx * R + row;
                        mackey_msg_opened[i][off] = basePool[i].K[basePool[i].ptrV++] + in_i.d_msg_opened[off] * Delta[i];

                        for (long t = 0; t < ri; ++t) {
                            //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                            acc += to_zz_p(r_all[i][row * ri + t]) * mackey_msg_opened[i][off];
                        }
                    }
                    // Subtract mactag_wprime for column c
                    for (long t = 0; t < ri; ++t) {
                        acc -= mackey_wprime_all[i][c * ri + t];
                    }
                    pcheck.push_back(acc);
                }
            }

            // Check parity columns (Q2)
            // Parity columns for field i are stored in basePool[i]
            for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
                size_t u = pi.Q2_cols[idx];
                const uint8_t* leaf = &opened_par_cols_bytes[idx * leaf_bytes];
                const uint8_t* ptr_small = leaf + (size_t)i*(size_t)R*sizeof(uint64_t);
                Fp acc = Fp(0);
                for (size_t row = 0; row < R; ++row) {
                    uint64_t par_iu;
                    std::memcpy(&par_iu, ptr_small + (size_t)row*sizeof(uint64_t), sizeof(uint64_t));
                    par_iu %= p_i;
                    
                    size_t par_off = base_commit_start[i] + row * parity_len + u;
                    if(i == 0) par_off += R * k; // R * k VOLE are consumed for masking the message
                    Fp key_par = basePool[i].K[par_off] + par_iu * Delta[i];
                    // r_all[i][row * ri + t] for each coefficient t
                    for (long t = 0; t < ri; ++t) {
                        //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                        acc += to_zz_p(r_all[i][row * ri + t]) * key_par;
                    }
                }
                // Subtract mactag_wprime for column k+u
                for (long t = 0; t < ri; ++t) {
                    acc -= mackey_wprime_all[i][(k + u) * ri + t];
                }
                pcheck.push_back(acc);
            }

            // Serialize and hash pcheck
            serialize_fp_vec_coeffs(pcheck_ser, pcheck, ri);
            hash_digest pd_v_check;
            emp::Hash::hash_once(pd_v_check.h, pcheck_ser.data(), pcheck_ser.size() * sizeof(long));
            if(!equals(in_i.hd_p_check, pd_v_check)) return false;
        }

        // using vole-zk to prove the correctness of msg_opened
        if(!volezk_mod_verifier(small, prime_big, Delta, Delta_big, Delta_binary,
                    mackey_msg_opened, mackey_msg_opened_big,  pi.proof_msg_opened, prg_seed, 
                    pre_info_mod_ct, basePool, binaryPool, bigPool, num_opened)){
            cout << "vole-zk for mod (msg_opened) fails\n";
            return false;
        }

        vector<ZZ_p> pcheck_big;
        vector<uint8_t> pcheck_ser;
        // dealing with the big prime field
        for(int i = 0; i < F_small; ++i){
            size_t ri = small[i].r;

            // Check message columns (Q1)
            for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
                size_t c = pi.Q1_cols[idx];
                ZZ_p acc;
                for (size_t row = 0; row < R; ++row) {
                    size_t off = idx * R + row;
                    for (long t = 0; t < ri; ++t) {
                        acc += r_all[i][row * ri + t] * mackey_msg_opened_big[off];
                    }
                }

                // Subtract mactag_vprime for column c
                for (long t = 0; t < ri; ++t) {
                    acc -= mackey_vprime_all[i][c * ri + t];
                }
                pcheck_big.push_back(acc);
            }

            // Check parity columns (Q2)
            for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
                size_t u = pi.Q2_cols[idx];
                const uint8_t* leaf = &opened_par_cols_bytes[idx * leaf_bytes];
                const uint8_t* ptr_big   = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

                ZZ_p acc;
                for (size_t row = 0; row < R; ++row) {
                    size_t par_off = base_commit_start[F_small]  + row * parity_len + u;
                    const uint8_t* big_elem = ptr_big + (size_t)row*byte_len_big;
                    ZZ_p Pb = read_ZZp_fixed_bytes(big_elem, byte_len_big);
                    ZZ_p key_par = bigPool.K[par_off] + Pb * Delta_big;
                    // r_all[i][row * ri + t] for each coefficient t
                    for (long t = 0; t < ri; ++t) {
                        //Fp r_t = coeffs_u64_to_fp(&r_all[i][row * ri + t], 1, small[i].p);
                        acc += r_all[i][row * ri + t] * key_par;
                    }
                }
                // Subtract mactag_vprime for column k+u
                for (long t = 0; t < ri; ++t) {
                    acc -= mackey_vprime_all[i][(size_t)(k + u) * (size_t)ri + (size_t)t];
                }
                pcheck_big.push_back(acc);
            }
        }
        serialize_ZZp_vec_coeffs(pcheck_ser, pcheck_big, byte_len_big);
        hash_digest hd_v_check_big;
        emp::Hash::hash_once(hd_v_check_big.h, pcheck_ser.data(), pcheck_ser.size());
        if(!equals(pi.hd_p_check_big, hd_v_check_big)) return false;
        
        return true;
    }

    ZKSingleEvalCore zk_single_eval_core(const ZKMFCommitment& com,
                                    const ZKMFProverState& st,
                                    const vector<ZZ_p>& s_logkR) const
    {
        if (st.rows == 0) throw std::runtime_error("ZK_MFPCS::zk_single_eval_core: call commit first");
        const uint32_t R = st.rows;
        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("ZK_MFPCS::zk_single_eval_core: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("ZK_MFPCS::zk_single_eval_core: rows not power of two");
        if ((int)s_logkR.size() != logk + logR) throw std::runtime_error("ZK_MFPCS::zk_single_eval_core: bad s_logkR size");

        NTL::ZZ_p::init(prime_big);

        vector<ZZ_p> s0(R, ZZ_p(0)), s1(k, ZZ_p(0));
        {
            vector<ZZ_p> rlog0(logR), rlog1(logk);
            for (int i = 0; i < logR; ++i) rlog0[i] = s_logkR[i];
            for (int i = 0; i < logk; ++i) rlog1[i] = s_logkR[logR + i];
            dfs_ZZp(s0.data(), rlog0.data(), logR, (int)R);
            dfs_ZZp(s1.data(), rlog1.data(), logk, (int)k);
        }

        ZKSingleEvalCore pi;
        pi.d_v_coeffs.assign(k, ZZ_p(0));
        vector<ZZ_p> v_coeffs(k);
        for (uint32_t row = 0; row < R; ++row) {
            const uint64_t* Mrow = &st.message_flat[(size_t)row*(size_t)k];
            for (uint32_t j = 0; j < k; ++j)
                v_coeffs[j] += s0[row] * NTL::conv<ZZ_p>(NTL::ZZ(Mrow[j]));
        }

        size_t ptr_start = bigPool.ptrP;
        if (bigPool.ptrP + k > bigPool.U.size()) throw std::runtime_error("zk_single_eval_core: not enough big VOLE");
        for (uint32_t j = 0; j < k; ++j)
            sub(pi.d_v_coeffs[j], v_coeffs[j], bigPool.U[ptr_start + j]);
        auto mactag_v_coeffs = &bigPool.T[ptr_start];
        bigPool.ptrP += k;
        
        // // eval can be obtained from v_coeffs:
        pi.eval = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) pi.eval += v_coeffs[j] * s1[j];
        pi.tag_eval = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) pi.tag_eval += mactag_v_coeffs[j] * s1[j];

        derive_queries_from_eval(pi.Q1_cols, pi.Q2_cols, k, parity_len, Q, com, s_logkR, prime_big);

        // RS proximity checks
        vector<ZZ_p> mactag_vprime(n), par_big(parity_len);
        rs_big.encode_part_packed_inplace(mactag_v_coeffs, par_big.data());
        for(size_t i = 0; i < k; ++i) mactag_vprime[i] = mactag_v_coeffs[i];
        for(size_t i = 0; i < parity_len; ++i) mactag_vprime[i + k] = par_big[i];

        // Check message columns (Q1)
        size_t num_opened = pi.Q1_cols.size() * R;
        vector<uint64_t> msg_opened(num_opened);
        vector<Fp> mactag_msg_opened(num_opened);
        vector<ZZ_p> mactag_msg_opened_big(num_opened);
        vector<ZZ_p> pcheck_big;
        vector<uint8_t> pcheck_ser;
        pi.d_msg_opened_big.resize(num_opened);
        small[0].ctx_p.restore();
        small[0].ctx_pe.restore();
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            size_t c = pi.Q1_cols[idx];
            ZZ_p acc;
            for (size_t row = 0; row < R; ++row) {
                size_t msg_off = base_commit_start[0] + row * k + c;
                msg_opened[idx * R + row] = st.message_flat[row * k + c];
                mactag_msg_opened[idx * R + row] = basePool[0].T[msg_off];

                pi.d_msg_opened_big[idx * R + row] = msg_opened[idx * R + row] - bigPool.U[bigPool.ptrP];
                mactag_msg_opened_big[idx * R + row] = bigPool.T[bigPool.ptrP++];        
                acc += s0[row] * mactag_msg_opened_big[idx * R + row];
            }
            acc -= mactag_vprime[c];

            pcheck_big.push_back(acc);
        }
        // use vole-zk to prove msg_opened_big
        vector<unsigned char> prg_seed(32);
        assert(bigPool.ptrP + num_opened <= bigPool.U.size());
        assert(binaryPool.ptrP + num_opened <= binaryPool.U.size());
        pi.proof_msg_opened_big = volezk_mod_prover_simple(small[0], prime_big, msg_opened, mactag_msg_opened.data(), mactag_msg_opened_big.data(),
                                                            prg_seed, pre_info_se, binaryPool, bigPool, num_opened);

                                                         
        // Check parity columns (Q2)
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            size_t u = pi.Q2_cols[idx];
            ZZ_p acc;
            for (size_t row = 0; row < R; ++row) {
                size_t par_off = base_commit_start[F_small]  + row * parity_len + u;
                ZZ_p tag_par = bigPool.T[par_off];

                acc += s0[row] * tag_par;
            }
            acc -= mactag_vprime[k + u];
            pcheck_big.push_back(acc);
        }
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        serialize_ZZp_vec_coeffs(pcheck_ser, pcheck_big, byte_len_big);
        emp::Hash::hash_once(pi.hd_p_check_big.h, pcheck_ser.data(), pcheck_ser.size());

        return pi;
    }

    bool verify_zk_single_eval_algebra_only(uint32_t rows,
                                        const vector<ZZ_p>& s_logkR,
                                        ZKSingleEvalCore& pi,
                                        const vector<uint64_t>& opened_msg_cols,     // |Q1|*rows, order matches pi.Q1_cols
                                        const vector<uint8_t>& opened_par_cols_bytes, // |Q2|*leaf_bytes, order matches pi.Q2_cols
                                        ZZ_p& key_eval
                                        ) const
    {
        if (rows == 0) return false;
        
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

        // RS encode K -> K_prime (length n)
        size_t uv_start = bigPool.ptrV;
        bigPool.ptrV += k;
        vector<ZZ_p> K_v_coeffs(k);
        for (uint32_t j=0;j<k;++j){
            K_v_coeffs[j] = bigPool.K[uv_start + j] + pi.d_v_coeffs[j] * Delta_big;
        }
        vector<ZZ_p> K_vprime(n);
        {
            vector<ZZ_p> par(parity_len);
            rs_big.encode_part_packed_inplace(K_v_coeffs.data(), par.data());
            for (uint32_t j = 0; j < k; ++j) K_vprime[j] = K_v_coeffs[j];
            for (uint32_t u = 0; u < parity_len; ++u) K_vprime[k+u] = par[u];
        }

        // obtain the key_eval
        key_eval = ZZ_p(0);
        for (uint32_t j = 0; j < k; ++j) key_eval += K_v_coeffs[j] * s1[j];

        // Check message columns (Q1)
        size_t num_opened = pi.Q1_cols.size() * R;
        vector<Fp> mackey_msg_opened(num_opened);
        vector<ZZ_p> mackey_msg_opened_big(num_opened);
        vector<ZZ_p> pcheck_big;
        vector<uint8_t> pcheck_ser;
        small[0].ctx_p.restore();
        small[0].ctx_pe.restore();
        for (size_t idx = 0; idx < pi.Q1_cols.size(); ++idx) {
            size_t c = pi.Q1_cols[idx];
            const uint64_t* msg_col = &opened_msg_cols[idx*(size_t)R];

            ZZ_p acc;
            for (size_t row = 0; row < R; ++row) {
                size_t msg_off = base_commit_start[0] + row * k + c;
                mackey_msg_opened[idx * R + row] = basePool[0].K[msg_off] + msg_col[row] * Delta[0];

                mackey_msg_opened_big[idx * R + row] = bigPool.K[bigPool.ptrV++] + pi.d_msg_opened_big[idx * R + row] * Delta_big;        
                
                acc += s0[row] * mackey_msg_opened_big[idx * R + row];
            }
            acc -= K_vprime[c];

            pcheck_big.push_back(acc);
        }

        // use vole-zk to prove msg_opened_big
        vector<unsigned char> prg_seed(32);
        if(!volezk_mod_verifier_simple(small[0], prime_big, Delta[0], Delta_big, Delta_binary, mackey_msg_opened.data(), mackey_msg_opened_big.data(),
                                            pi.proof_msg_opened_big, prg_seed, pre_info_se, binaryPool, bigPool, num_opened)){
            cout << "vole-zk for mod (msg_opened) fails\n";
            return false;
        }

        // Check parity columns (Q2)
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        for (size_t idx = 0; idx < pi.Q2_cols.size(); ++idx) {
            size_t u = pi.Q2_cols[idx];
            const uint8_t* leaf = &opened_par_cols_bytes[idx * leaf_bytes];
            const uint8_t* ptr_big   = leaf + (size_t)F_small*(size_t)R*sizeof(uint64_t);

            ZZ_p acc;
            for (size_t row = 0; row < R; ++row) {
                size_t par_off = base_commit_start[F_small]  + row * parity_len + u;
                const uint8_t* big_elem = ptr_big + (size_t)row*byte_len_big;
                ZZ_p Pb = read_ZZp_fixed_bytes(big_elem, byte_len_big);
                ZZ_p key_par = bigPool.K[par_off] + Pb * Delta_big;

                acc += s0[row] * key_par;
            }
            acc -= K_vprime[k + u];
            pcheck_big.push_back(acc);
        }
        serialize_ZZp_vec_coeffs(pcheck_ser, pcheck_big, byte_len_big);
        hash_digest hd_v_check_big;
        emp::Hash::hash_once(hd_v_check_big.h, pcheck_ser.data(), pcheck_ser.size());
        if(!equals(pi.hd_p_check_big, hd_v_check_big)) return false;

        return true;
    }


    ZKMFWellFormedProof zk_batch_eval(const ZKMFCommitment& com,
                                            const ZKMFProverState& st,
                                            const vector<vector<Fp>>& pt_logk_small)
    {
        if (st.rows == 0) throw std::runtime_error("zk_batch_eval: call commit first");
        const uint32_t R = st.rows;

        int logk = 0; while ((1u << logk) < k) ++logk;
        int logR = 0; while ((1u << logR) < R) ++logR;
        if ((1u << logk) != k) throw std::runtime_error("zk_batch_eval: k not power of two");
        if ((1u << logR) != R) throw std::runtime_error("zk_batch_eval: rows not power of two");
        if ((int)pt_logk_small.size() != F_small) throw std::runtime_error("zk_batch_eval: pt_logk_small size mismatch");
        for (int i=0;i<F_small;++i)
            if ((int)pt_logk_small[i].size() != logk) throw std::runtime_error("zk_batch_eval: pt_logk_small[i] size mismatch");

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

        ZZ_p::init(prime_big);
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

        ZKMFWellFormedProof out;
        out.d_multiplicity.resize(lookup_count);
        vector<vector<ZZ_p>> f_inv_eval(lookup_count);
        vector<ZZ_p> one_eval(length, ZZ_p(1));
        out.d_RSum_H.resize(lookup_count);
        out.RSum_proof0.resize(lookup_count);
        out.RSum_proof1.resize(lookup_count);
        ZZ_p g_inv_val;
        out.tag_Rsum_proof1.resize(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const int table_bits = is_lex_lookup ? lex_B : B;
            vector<ZZ_p>& table_challenge = is_lex_lookup ? challenge_lex : challenge_B;
            const vector<ZZ_p>& lookup_input = is_lex_lookup
                ? witness.packed_comparison : witness.limbs[i];
            const vector<ZZ_p>& lookup_output = is_lex_lookup
                ? witness.packed_comparison : witness.comparison[i];

            vector<ZZ_p> multiplicity(table_range, ZZ_p(0));
            for(size_t j = 0; j < length; ++j){
                long tmp_val = conv<long>(rep(lookup_input[j]));
                multiplicity[tmp_val]++;
            }

            vector<ZZ_p> f_eval(length);
            f_inv_eval[i].resize(length);
            ZZ_p RSum_H;
            for(size_t j = 0; j < length; ++j){
                f_eval[j] = lookup_input[j] + gamma * lookup_output[j] + beta;
            }
            // Batch inversion: compute all f_inv_eval[i][j] = 1/f_eval[j] at once
            batch_inv_ZZp(f_eval.data(), f_inv_eval[i].data(), length);
            for(size_t j = 0; j < length; ++j){
                add(RSum_H, RSum_H, f_inv_eval[i][j]);
            }

            vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_eval(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j){
                g_eval[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            }
            batch_inv_ZZp(g_eval.data(), g_inv.data(), table_range);
            g_inv_val = multilinear_eval_ZZp(g_inv, table_challenge);

            // obtain [RSum_H]
            out.d_RSum_H[i] = RSum_H - bigPool.U[bigPool.ptrP];
            ZZ_p mactag_RSum_H = bigPool.T[bigPool.ptrP++];

            // obtain [multiplicity]
            out.d_multiplicity[i].resize(table_range);
            for(int j = 0; j < (int)table_range; ++j){
                out.d_multiplicity[i][j] = multiplicity[j] - bigPool.U[bigPool.ptrP + j];
            }
            ZZ_p tag_mul_eval = multilinear_eval_ZZp(bigPool.T.data() + bigPool.ptrP, table_challenge);
            out.tag_Rsum_proof1[i] = tag_mul_eval * g_inv_val;
            bigPool.ptrP += table_range;


            out.RSum_proof0[i] = zkrational_sumcheck_prover(one_eval, f_eval, f_inv_eval[i], challenge, prover, RSum_H, mactag_RSum_H, bigPool, log_length, length);
            out.RSum_proof1[i] = is_lex_lookup
                ? zkrational_sumcheck_prover(multiplicity, g_eval, g_inv, challenge_lex, prover_lex, RSum_H, mactag_RSum_H, bigPool, table_bits, table_range)
                : zkrational_sumcheck_prover(multiplicity, g_eval, g_inv, challenge_B, prover_B, RSum_H, mactag_RSum_H, bigPool, table_bits, table_range);

        }

        // PCS commits
        auto poly_size = 3 * C + 1;
        out.com.resize(poly_size);
        for(int i = 0; i < C; ++i){
            out.com[i] = zkpcs_rp[i].zk_commit(witness.limbs[i], R);
            out.com[C + i] = zkpcs_rp[C + i].zk_commit(witness.comparison[i], R);
        }
        for(int i = 0; i < (int)lookup_count; ++i){
            out.com[2 * C + i] = zkpcs_rp[2 * C + i].zk_commit(f_inv_eval[i], R);
        }
        out.eval_proof.resize(poly_size);
        for(int i = 0; i < poly_size; ++i){
            out.eval_proof[i] = zkpcs_rp[i].zk_prove_eval(challenge);
        }

        // use VOLE-zk to compute: mul_res = f_eval * f_inv_eval
        ZZ_p::init(prime_big);
        vector<ZZ_p> f_eval_val(lookup_count), f_inv_eval_val(lookup_count), mul_res(lookup_count);
        vector<ZZ_p> mactag_f_eval_val(lookup_count), mactag_f_inv_eval_val(lookup_count), mactag_mul_res(lookup_count);
        out.d_mul_res.resize(lookup_count);
        ZZ_p packed_eval, packed_tag;
        ZZ_p power3(1);
        for(int i = 0; i < C; ++i){
            packed_eval += power3 * out.eval_proof[C + i].eval;
            packed_tag += power3 * out.eval_proof[C + i].tag_eval;
            power3 *= 3;
        }
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const ZZ_p input_eval = is_lex_lookup ? packed_eval : out.eval_proof[i].eval;
            const ZZ_p input_tag = is_lex_lookup ? packed_tag : out.eval_proof[i].tag_eval;
            const ZZ_p output_eval = is_lex_lookup ? packed_eval : out.eval_proof[C + i].eval;
            const ZZ_p output_tag = is_lex_lookup ? packed_tag : out.eval_proof[C + i].tag_eval;
            f_eval_val[i] = input_eval + gamma * output_eval + beta;
            mactag_f_eval_val[i] = input_tag + gamma * output_tag;

            f_inv_eval_val[i] = out.eval_proof[2 * C + i].eval;
            mactag_f_inv_eval_val[i] = out.eval_proof[2 * C + i].tag_eval;
            
            mul_res[i] = f_eval_val[i] * f_inv_eval_val[i];
            // use vole to mask mul_res
            out.d_mul_res[i] = mul_res[i] - bigPool.U[bigPool.ptrP];
            mactag_mul_res[i] = bigPool.T[bigPool.ptrP++];
        }


        vector<uint8_t> tr_com;
        for(int i = 0; i < poly_size; ++i){
            fs_append_hash(tr_com, out.com[i].root);
        }
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), tr_com.data(), tr_com.size());
        SetSeed(prg_seed.data(), prg_seed.size());
        out.vole_mult_proof = volezk_mult_prover(prime_big, f_eval_val, mactag_f_eval_val.data(), f_inv_eval_val, mactag_f_inv_eval_val.data(),
                                                    mul_res, mactag_mul_res.data(), lookup_count);
        // add a random vole
        out.vole_mult_proof[1] += bigPool.U[bigPool.ptrP];
        out.vole_mult_proof[0] += bigPool.T[bigPool.ptrP++]; 
        
        ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenge);
        out.tag_Rsum_proof0.resize(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            out.tag_Rsum_proof0[i] = eq_r * mactag_mul_res[i];
        }

        // ---------- (B) compute evals_small ----------
        out.d_evals_small.resize(F_small);
        out.evals_small.resize(F_small);
        vector<vector<Fp>> r1_small(F_small);
        for (int i = 0; i < F_small; ++i) {
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            r1_small[i] = build_r1_msb_fpE(small[i], pt_logk_small[i], k);
        }

        vector<size_t> ueval_start(F_small);
        for(int i = 0; i < F_small; ++i)
            ueval_start[i] = extPool[i].ptrP;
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
                out.evals_small[i].emplace_back(acc);
                // use vole to mask evals_small
                acc = acc - extPool[i].U[extPool[i].ptrP + rr];
                out.d_evals_small[i].emplace_back(acc);
            }
        }
        for(int i = 0; i < F_small; ++i)
            extPool[i].ptrP += R;

        // ---------- (C) derive r_all = H(com||d_evals_small) ----------
        vector<vector<uint64_t>> r_all;
        vector<std::vector<Fp>> r0_small;
        derive_r_all_from_com_evals_small(r_all, &r0_small, com, R, out.d_evals_small);

        // ---------- (D) build code_test core and single_eval core ----------
        vector<size_t> uw_used_start(F_small);
        for(int i = 0; i < F_small; ++i)
            uw_used_start[i] = basePool[i].ptrP;
        out.ct = zk_code_test_core(com, st, r_all);
        out.se = zk_single_eval_core(com, st, challenge);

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

        // ---------- (F) final tag check ----------
        out.tag_zero.resize(F_small);
        for(int i = 0; i < F_small; ++i){
            small[i].ctx_p.restore();
            small[i].ctx_pe.restore();
            int ri = small[i].r;

            Fp tag_t1, tag_t2;
            Fp tmp_fp;
            for (uint32_t j=0;j<k;++j) {
                Fp tag_w;
                for(int t = 0; t < ri; ++t){
                    long off = j * ri + t;
                    auto cur = basePool[i].T[uw_used_start[i] + off]._zz_pE__rep;
                    zz_pX poly;
                    poly.rep.SetLength(ri);
                    SetCoeff(poly, t);
                    mul(cur, cur, poly);
                    conv(tmp_fp, cur);
                    add(tag_w, tag_w, tmp_fp);
                }
                tag_t1 += tag_w * r1_small[i][j];
            }

            for (uint32_t j=0;j<R;++j) {
                tag_t2 += extPool[i].T[ueval_start[i] + j] * r0_small[i][j];
            }

            out.tag_zero[i] = tag_t1 - tag_t2;
        }

        return out;
    }

    bool verify_zk_batch_eval(const ZKMFCommitment& com,
                                uint32_t R,
                                const vector<vector<Fp>>& pt_logk_small,
                                ZKMFWellFormedProof& proof)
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

        ZZ_p::init(prime_big);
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
        ZKMFCodeTestCore ct_rederived;
        {
            uint64_t seed_q = 0;
            uint8_t buf[2*sizeof(hash_digest)];
            std::memcpy(buf, com.root_msg.h, sizeof(hash_digest));
            std::memcpy(buf + sizeof(hash_digest), com.root_par.h, sizeof(hash_digest));
            emp::Hash::hash_once((unsigned char*)&seed_q, buf, sizeof(buf));
            std::mt19937_64 rng(seed_q);

            uint32_t Q1 = Q/2;
            uint32_t Q2 = Q/2;
            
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
        const uint32_t poly_size = 3 * C + 1;
        if (proof.d_multiplicity.size() != lookup_count ||
            proof.d_RSum_H.size() != lookup_count ||
            proof.RSum_proof0.size() != lookup_count ||
            proof.RSum_proof1.size() != lookup_count ||
            proof.tag_Rsum_proof0.size() != lookup_count ||
            proof.tag_Rsum_proof1.size() != lookup_count ||
            proof.d_mul_res.size() != lookup_count ||
            proof.com.size() != poly_size ||
            proof.eval_proof.size() != poly_size ||
            proof.vole_mult_proof.size() != 2)
            return false;

        // 2a) verify C limb lookups and the packed lexicographic lookup
        vector<vector<ZZ_p>> vproof_rsum0(lookup_count), vproof_rsum1(lookup_count);
        vector<vector<ZZ_p>> mackey_multiplicity(lookup_count);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            vector<ZZ_p>& table_challenge = is_lex_lookup ? challenge_lex : challenge_B;
            if (proof.d_multiplicity[i].size() != table_range) return false;
            // compute the mackey
            ZZ_p mackey_RSum_H = proof.d_RSum_H[i] * Delta_big + bigPool.K[bigPool.ptrV++];

            mackey_multiplicity[i].resize(table_range);
            for(int j = 0; j < (int)table_range; ++j){
                mackey_multiplicity[i][j] = proof.d_multiplicity[i][j] * Delta_big + bigPool.K[bigPool.ptrV + j];
            }
            bigPool.ptrV += table_range;
            
            vproof_rsum0[i] = zkrational_sumcheck_verifier(proof.RSum_proof0[i], challenge, mackey_RSum_H, bigPool);
            vproof_rsum1[i] = zkrational_sumcheck_verifier(proof.RSum_proof1[i], table_challenge, mackey_RSum_H, bigPool);
        }

        // 2b) verify PCS opened evaluations
        vector<ZZ_p> key_eval_rp(poly_size);
        for(int i = 0; i < poly_size; ++i){
            //zkpcs_rp[i].init_from_commitment(proof.com[i]);
            if(!zkpcs_rp[i].zk_verify_eval(proof.com[i], challenge, proof.eval_proof[i], key_eval_rp[i])) return false;
        }

        // 2c) use VOLE-zk to verify: f_eval * f_inv_eval = mul_res
        vector<ZZ_p> mackey_f_eval_val(lookup_count), mackey_mul_res(lookup_count), mackey_f_inv_eval_val(lookup_count);
        ZZ_p packed_key;
        ZZ_p power3(1);
        for(int i = 0; i < C; ++i){
            packed_key += power3 * key_eval_rp[C + i];
            power3 *= 3;
        }
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const ZZ_p input_key = is_lex_lookup ? packed_key : key_eval_rp[i];
            const ZZ_p output_key = is_lex_lookup ? packed_key : key_eval_rp[C + i];
            mackey_f_eval_val[i] = input_key + gamma * output_key + beta * Delta_big;
            mackey_f_inv_eval_val[i] = key_eval_rp[2 * C + i];
            mackey_mul_res[i] = proof.d_mul_res[i] * Delta_big + bigPool.K[bigPool.ptrV++];
        }


        vector<uint8_t> tr_com;
        for(int i = 0; i < poly_size; ++i){
            fs_append_hash(tr_com, proof.com[i].root);
        }
        vector<unsigned char> prg_seed(32);
        Hash::hash_once(prg_seed.data(), tr_com.data(), tr_com.size());
        SetSeed(prg_seed.data(), prg_seed.size());
        auto vole_mult_vproof = volezk_mult_verifier(prime_big, mackey_f_eval_val.data(), mackey_f_inv_eval_val.data(), mackey_mul_res.data(), Delta_big, lookup_count);
        // add a random vole
        vole_mult_vproof += bigPool.K[bigPool.ptrV++];
        if(proof.vole_mult_proof[1] * Delta_big + proof.vole_mult_proof[0] != vole_mult_vproof){
            cout << "VOLE checks for 'f_eval * f_inv_eval = mul_res' fails\n";
            return false;
        }

        // 2c) relation checks
        vector<ZZ_p> coef_decomp;
        ZZ_p tmp_coef = ZZ_p(1);
        for(int i = 0; i < C; ++i){
            coef_decomp.emplace_back(tmp_coef);
            tmp_coef *= conv<ZZ_p>(ZZ(1) << B);
        }
        ZZ_p mackey_comb_decomp, mactag_comb_decomp;
        for(int i = 0; i < C; ++i){
            mackey_comb_decomp += coef_decomp[i] * key_eval_rp[i];
            mactag_comb_decomp += coef_decomp[i] * proof.eval_proof[i].tag_eval;
        }
        ZZ_p tag_zero = proof.se.tag_eval - mactag_comb_decomp;

        ZZ_p eq_r = eq_eval_scalar(eq_challenge, challenge);
        for(int i = 0; i < (int)lookup_count; ++i){
            const bool is_lex_lookup = (i == (int)C);
            const uint64_t table_range = is_lex_lookup ? lex_range : range;
            const vector<ZZ_p>& table_challenge = is_lex_lookup ? challenge_lex : challenge_B;
            const vector<ZZ_p>& table_eq_challenge = is_lex_lookup ? eq_challenge_lex : eq_challenge_B;
            const vector<ZZ_p> table = is_lex_lookup
                ? lexicographic_table_ZZp(C, lex_range)
                : comparison_table_ZZp(p0, B, i, range);
            vector<ZZ_p> g_poly(table_range), g_inv(table_range);
            for(uint64_t j = 0; j < table_range; ++j)
                g_poly[j] = conv<ZZ_p>(ZZ(j)) + gamma * table[j] + beta;
            batch_inv_ZZp(g_poly.data(), g_inv.data(), table_range);
            const ZZ_p eq_r_table = eq_eval_scalar(table_eq_challenge, table_challenge);
            const ZZ_p g_eval = multilinear_eval_ZZp(g_poly, table_challenge);
            const ZZ_p g_inv_eval = multilinear_eval_ZZp(g_inv, table_challenge);

            if(proof.tag_Rsum_proof0[i] - proof.RSum_proof0[i].proofs0.tag_of_eval != eq_r * mackey_mul_res[i] - vproof_rsum0[i][0]){
                cout << "VOLE checks for RSum_proof0.proofs0 fails!\n";
                return false;
            }

            // [f_inv] from pcs
            ZZ_p tag_f_inv_pcs = proof.eval_proof[2 * C + i].tag_eval;
            ZZ_p key_f_inv_pcs = key_eval_rp[2 * C + i];

            // [f_inv] from zk_rational_sumcheck
            ZZ_p tag_f_inv_rsum = proof.RSum_proof0[i].proofs1.tag_of_eval;
            ZZ_p key_f_inv_rsum = vproof_rsum0[i][1];

            if(tag_f_inv_pcs - tag_f_inv_rsum != key_f_inv_pcs - key_f_inv_rsum){
                cout << "VOLE checks for RSum_proof0.proofs1 fails!\n";
                return false;
            } 

            if((eq_r_table * g_eval * g_inv_eval)* Delta_big + proof.RSum_proof1[i].proofs0.tag_of_eval != vproof_rsum1[i][0]){
                cout << "VOLE checks for RSum_proof1.proofs0 fails!\n"; 
                return false;
            }
                

            ZZ_p key_mul_eval = multilinear_eval_ZZp(mackey_multiplicity[i], table_challenge);
            ZZ_p key_Rsum_proof1 = key_mul_eval * g_inv_eval;

            if(proof.RSum_proof1[i].proofs1.tag_of_eval - proof.tag_Rsum_proof1[i] != vproof_rsum1[i][1] - key_Rsum_proof1){
                cout << "VOLE checks for RSum_proof1.proofs1 fails!\n"; 
                return false;
            } 
        }

        vector<size_t> ueval_start(F_small), uw_used_start(F_small);
        for(int i = 0; i < F_small; ++i){
            ueval_start[i] = extPool[i].ptrV;
            extPool[i].ptrV += R;
            uw_used_start[i] = basePool[i].ptrV;
        }
              
        // -------- (3) derive r_all = H(com||evals_small) and verify code_test algebra --------
        vector<std::vector<Fp>> r0_small;
        vector<vector<uint64_t>> r_all;
        derive_r_all_from_com_evals_small(r_all, &r0_small, com, R, proof.d_evals_small);

        // project union opened -> ct opened
        vector<uint64_t> ct_open_msg;
        vector<uint8_t>  ct_open_par;
        const size_t byte_len_big = (NTL::NumBits(prime_big) + 7) / 8;
        const size_t leaf_bytes = (size_t)R*(size_t)F_small*sizeof(uint64_t) + (size_t)R*byte_len_big;
        project_opened_msg_cols(ct_open_msg, proof.open, proof.ct.Q1_cols, R);
        project_opened_par_cols_bytes(ct_open_par, proof.open, proof.ct.Q2_cols, leaf_bytes);

        if (!verify_zk_code_test_algebra_only(R, proof.ct, r_all, ct_open_msg, ct_open_par)) return false;

        // -------- (4) verify single_eval algebra (using same union open) --------
        vector<uint64_t> se_open_msg;
        vector<uint8_t>  se_open_par;
        project_opened_msg_cols(se_open_msg, proof.open, proof.se.Q1_cols, R);
        project_opened_par_cols_bytes(se_open_par, proof.open, proof.se.Q2_cols, leaf_bytes);

        ZZ_p key_single_eval;
        if (!verify_zk_single_eval_algebra_only(R, challenge, proof.se, se_open_msg, se_open_par, key_single_eval)) return false;

        ZZ_p key_zero =  key_single_eval - mackey_comb_decomp;
        if(tag_zero != key_zero){
            cout << "relation check fails\n";
            return false;
        }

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
            int ri = small[i].r;

            Fp key_t1, key_t2;
            Fp tmp_fp;
            auto& dw = proof.ct.per_field[i].d_w_coeffs;
            for (uint32_t j=0;j<k;++j) {
                Fp key_w;
                for(int t = 0; t < ri; ++t){
                    long off = j * ri + t;
                    Fp key_w_base = dw[off] * Delta[i] + basePool[i].K[uw_used_start[i] + off];
                    auto cur = key_w_base._zz_pE__rep;
                    zz_pX poly;
                    poly.rep.SetLength(ri);
                    SetCoeff(poly, t);
                    mul(cur, cur, poly);
                    conv(tmp_fp, cur);
                    add(key_w, key_w, tmp_fp);
                }
                key_t1 += key_w * r1_small[i][j];
            }

            for (uint32_t j=0;j<R;++j) {
                Fp key_d_eval = extPool[i].K[ueval_start[i] + j] + proof.d_evals_small[i][j] * Delta[i];
                key_t2 += key_d_eval * r0_small[i][j];
            }

            if(proof.tag_zero[i] != key_t1 - key_t2){
                cout << "Final check fails\n";
                return false;
            }
        }

        return true;
    }



    // helper functions:
    MerkleOpenOnce open_columns_union_once(const ZKMFProverState& st,
                                        const vector<uint32_t>& Q1_union,
                                        const vector<uint32_t>& Q2_union) const
    {
        if (st.rows == 0) throw std::runtime_error("open_columns_union_once: call commit first");
        const uint32_t R = st.rows;

        MerkleOpenOnce out;
        out.Q1_cols = Q1_union;
        out.Q2_cols = Q2_union;

        // msg (masked) open
        out.opened_msg_cols.assign((size_t)Q1_union.size() * (size_t)R, 0);
        for (size_t idx = 0; idx < Q1_union.size(); ++idx) {
            uint32_t c = Q1_union[idx];
            for (uint32_t r = 0; r < R; ++r)
                out.opened_msg_cols[idx*(size_t)R + r] = st.masked_message_flat[(size_t)r*(size_t)k + c];
        }
        out.mp_msg = merkle_open_multi_1based(st.merkle_msg.data(), st.Npad_msg, Q1_union);

        // parity (masked) open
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
                    uint64_t x = st.masked_parity64_flat[((size_t)f*R + r)*(size_t)parity_len + u];
                    uint8_t* px = (uint8_t*)&x;
                    col_bytes.insert(col_bytes.end(), px, px + sizeof(uint64_t));
                }
            }
            for (uint32_t r = 0; r < R; ++r) {
                append_ZZp_fixed_bytes(col_bytes,
                                    st.masked_parity_big_flat[(size_t)r*(size_t)parity_len + u],
                                    byte_len_big);
            }
            out.opened_par_cols_bytes.insert(out.opened_par_cols_bytes.end(), col_bytes.begin(), col_bytes.end());
        }
        out.mp_par = merkle_open_multi_1based(st.merkle_par.data(), st.Npad_par, Q2_union);

        return out;
    }

    bool verify_merkle_open_once(const ZKMFCommitment& com,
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

    // helper: derive Q1/Q2 from FS(com, s_logkR)
    static inline void derive_queries_from_eval(
        vector<uint32_t>& Q1_cols,
        vector<uint32_t>& Q2_cols,
        uint32_t k, uint32_t parity_len, uint32_t Q,
        const ZKMFCommitment& com,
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

        uint32_t Q1 = Q/2;
        uint32_t Q2 = Q/2;
        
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

    void derive_r_all_from_com_evals_small(vector<vector<uint64_t>>& r_all,
                                        vector<vector<Fp>>* r0_small_out, // optional
                                        const ZKMFCommitment& com,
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

    static inline std::vector<Fp> build_r1_msb_fpE(const SmallField& sf, const std::vector<Fp>& pt_logk, uint32_t k) {
        // pt_logk length logk, k=2^logk
        int logk = (int)pt_logk.size();
        std::vector<Fp> r1(k);
        sf.ctx_pe.restore();
        dfs_weights_fp_msb(r1.data(), pt_logk.data(), logk, (int)k, 0, Fp(1)); 
        return r1;
    }

};

// Compute the total proof size (in bytes) of a ZKMFWellFormedProof returned by zk_batch_eval.
// Returns the amortized proof size in KBytes (divided by rows).
static inline double zkmfpcs_batch_eval_proof_KB(const ZK_MFPCS& pcs,
                                                  uint32_t rows,
                                                  const ZKMFWellFormedProof& pf)
{
    const size_t byte_len_big = (NTL::NumBits(pcs.prime_big) + 7) / 8;
    size_t bytes = 0;

    // ---- (A) Range proof part ----

    // d_multiplicity: C limb lookup vectors plus one small lex lookup vector
    for (size_t i = 0; i < pf.d_multiplicity.size(); ++i)
        bytes += pf.d_multiplicity[i].size() * byte_len_big;

    // d_RSum_H: C+1 big field elements
    bytes += pf.d_RSum_H.size() * byte_len_big;

    // RSum_proof0, RSum_proof1: C+1 ZKRationalSumcheckProofZZp each
    for (size_t i = 0; i < pf.RSum_proof0.size(); ++i)
        bytes += const_cast<ZKRationalSumcheckProofZZp&>(pf.RSum_proof0[i]).bytes();
    for (size_t i = 0; i < pf.RSum_proof1.size(); ++i)
        bytes += const_cast<ZKRationalSumcheckProofZZp&>(pf.RSum_proof1[i]).bytes();

    // tag_Rsum_proof1: C+1 big field elements
    bytes += pf.tag_Rsum_proof1.size() * byte_len_big;

    // com: 3C+1 commitments (limbs, comparison outputs, and inverses)
    bytes += pf.com.size() * Hash::DIGEST_SIZE;

    // eval_proof: 3C+1 ZKPCSEvalProof_ZZp
    for (size_t i = 0; i < pf.eval_proof.size(); ++i) {
        const auto& ep = pf.eval_proof[i];
        // eval + tag_eval
        bytes += 2 * byte_len_big;
        // ct: d_v (k elements), opened_cols_flat, merkle_proof, hd_p_check
        bytes += ep.ct.d_v.size() * byte_len_big;
        bytes += ep.ct.opened_cols_flat.size() * byte_len_big;
        bytes += merkle_multiproof_bytes(ep.ct.merkle_proof);
        bytes += Hash::DIGEST_SIZE;
    }

    // vole_mult_proof: vector<ZZ_p>
    bytes += pf.vole_mult_proof.size() * byte_len_big;

    // d_mul_res: C+1 big field elements
    bytes += pf.d_mul_res.size() * byte_len_big;

    // tag_Rsum_proof0: C+1 big field elements
    bytes += pf.tag_Rsum_proof0.size() * byte_len_big;

    // ---- (B) Batch eval part ----

    // d_evals_small: F_small vectors, each of size rows, over extension field
    for (int i = 0; i < pcs.F_small; ++i) {
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);
        bytes += pf.d_evals_small[i].size() * FpB;
    }

    // tag_zero: F_small extension field elements
    for (int i = 0; i < pcs.F_small; ++i) {
        const size_t FpB = fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);
        bytes += FpB;
    }

    // ---- (C) Code test core ----
    const auto& ct = pf.ct;

    // Compute the number of overlapping Q1 columns between code_test and single_eval.
    // Overlapping columns have redundant d_msg_opened_big and VOLE-ZK proofs.
    size_t ct_Q1_size = ct.Q1_cols.size();
    size_t se_Q1_size = pf.se.Q1_cols.size();
    std::vector<uint32_t> Q1_overlap;
    std::set_intersection(ct.Q1_cols.begin(), ct.Q1_cols.end(),
                          pf.se.Q1_cols.begin(), pf.se.Q1_cols.end(),
                          std::back_inserter(Q1_overlap));
    size_t num_overlap_Q1 = Q1_overlap.size();

    for (int i = 0; i < pcs.F_small; ++i) {
        long ri = pcs.small[i].r;
        const auto& pfi = ct.per_field[i];
        size_t field_bytes_i = ((size_t)NTL::NumBits(pcs.small[i].p) + 7) / 8;

        // d_w_coeffs: k*ri base field elements (use tight byte width)
        bytes += pfi.d_w_coeffs.size() * field_bytes_i;
        // d_v_coeffs: k*ri big field elements
        bytes += pfi.d_v_coeffs.size() * byte_len_big;
        // d_w_coeffs_big: k*ri big field elements
        bytes += pfi.d_w_coeffs_big.size() * byte_len_big;
        // proof_w_coeffs_big (MOD_proof_simple)
        bytes += pfi.proof_w_coeffs_big.delta_mult_big.size() * byte_len_big;
        bytes += pfi.proof_w_coeffs_big.proof_mult_big.size() * byte_len_big;
        for (size_t j = 0; j < pfi.proof_w_coeffs_big.delta_andgates.size(); ++j)
            bytes += (pfi.proof_w_coeffs_big.delta_andgates[j].size() + 7) / 8;
        bytes += pfi.proof_w_coeffs_big.proof_andgates.size() * sizeof(block);
        bytes += pfi.proof_w_coeffs_big.open_mask_x_pos.size() * field_bytes_i;
        bytes += (pfi.proof_w_coeffs_big.open_c.size() + 7) / 8;
        bytes += pfi.proof_w_coeffs_big.open_mactag_mask_x_pos.size() * fp_bytes_fixed(pcs.small[i].p, ri);
        bytes += pfi.proof_w_coeffs_big.open_mactag_c.size() * sizeof(block);
        bytes += pfi.proof_w_coeffs_big.open_mactag_h_big.size() * byte_len_big;
        // d_fold_diff: k*ri big field elements
        bytes += pfi.d_fold_diff.size() * byte_len_big;
        // tag_h_digest
        bytes += Hash::DIGEST_SIZE;
        // hd_p_check
        bytes += Hash::DIGEST_SIZE;
        // d_msg_opened (for non-master fields, use tight byte width)
        if (i > 0)
            bytes += pfi.d_msg_opened.size() * field_bytes_i;
    }
    // d_msg_opened_big (code_test): only count non-overlapping columns
    // overlapping columns' d_msg_opened_big are shared with single_eval
    size_t ct_unique_opened = ct.d_msg_opened_big.size() - num_overlap_Q1 * rows;
    bytes += ct_unique_opened * byte_len_big;
    // hd_p_check_big
    bytes += Hash::DIGEST_SIZE;
    // proof_msg_opened (MOD_proof) — only for non-overlapping columns
    {
        const auto& mp = ct.proof_msg_opened;
        for (size_t i = 0; i < mp.delta_mult.size(); ++i) {
            long ri = pcs.small[i].r;
            bytes += mp.delta_mult[i].size() * sizeof(long);
            bytes += mp.proof_mult[i].size() * fp_bytes_fixed(pcs.small[i].p, ri);
        }
        bytes += mp.delta_mult_big.size() * byte_len_big;
        bytes += mp.proof_mult_big.size() * byte_len_big;
        for (size_t j = 0; j < mp.delta_andgates.size(); ++j)
            bytes += (mp.delta_andgates[j].size() + 7) / 8;
        bytes += mp.proof_andgates.size() * sizeof(block);
        bytes += mp.open_mask_x_pos.size() * sizeof(uint64_t);
        bytes += (mp.open_c.size() + 7) / 8;
        for (size_t i = 0; i < mp.open_mactag_h.size(); ++i) {
            bytes += mp.open_mactag_h[i].size() * fp_bytes_fixed(pcs.small[i].p, pcs.small[i].r);
        }
        bytes += mp.open_mactag_h_big.size() * byte_len_big;
        bytes += mp.open_mactag_mask_x_pos.size() * fp_bytes_fixed(pcs.small[0].p, pcs.small[0].r);
        bytes += mp.open_mactag_c.size() * sizeof(block);
    }

    // ---- (D) Single eval core ----
    const auto& se = pf.se;
    // d_v_coeffs: k big field elements
    bytes += se.d_v_coeffs.size() * byte_len_big;
    // tag_eval, eval
    bytes += 2 * byte_len_big;
    // d_msg_opened_big (single_eval): count all (overlapping ones are the canonical copy)
    bytes += se.d_msg_opened_big.size() * byte_len_big;
    // proof_msg_opened_big (MOD_proof_simple) — only for non-overlapping columns
    {
        const auto& mps = se.proof_msg_opened_big;
        bytes += mps.delta_mult_big.size() * byte_len_big;
        bytes += mps.proof_mult_big.size() * byte_len_big;
        for (size_t j = 0; j < mps.delta_andgates.size(); ++j)
            bytes += (mps.delta_andgates[j].size() + 7) / 8;
        bytes += mps.proof_andgates.size() * sizeof(block);
        bytes += mps.open_mask_x_pos.size() * sizeof(uint64_t);
        bytes += (mps.open_c.size() + 7) / 8;
        bytes += mps.open_mactag_mask_x_pos.size() * fp_bytes_fixed(pcs.small[0].p, pcs.small[0].r);
        bytes += mps.open_mactag_c.size() * sizeof(block);
        bytes += mps.open_mactag_h_big.size() * byte_len_big;
    }
    // hd_p_check_big
    bytes += Hash::DIGEST_SIZE;

    // ---- (E) Merkle open once ----
    const auto& mo = pf.open;
    // opened_msg_cols: use tight byte width based on master field size
    size_t master_field_bytes = ((size_t)NTL::NumBits(pcs.small[0].p) + 7) / 8;
    bytes += mo.opened_msg_cols.size() * master_field_bytes;
    // opened_par_cols_bytes: use tight byte width per small field
    size_t Q2_size = mo.Q2_cols.size();
    size_t tight_par_col_bytes = 0;
    for (int f = 0; f < pcs.F_small; ++f) {
        size_t field_bytes_f = ((size_t)NTL::NumBits(pcs.small[f].p) + 7) / 8;
        tight_par_col_bytes += (size_t)rows * field_bytes_f;
    }
    tight_par_col_bytes += (size_t)rows * byte_len_big;
    bytes += Q2_size * tight_par_col_bytes;
    // Merkle multiproof siblings
    bytes += merkle_multiproof_bytes(mo.mp_msg, false);
    bytes += merkle_multiproof_bytes(mo.mp_par, false);

    // ---- (F) Two commitment hashes ----
    bytes += 2 * Hash::DIGEST_SIZE;

    double total_KB = bytes / 1024.0;
    double amortized_KB = total_KB / rows;
    return amortized_KB;
}


// Compute the total proof size (in bytes) of range proof
// Returns the amortized proof size in KBytes (divided by rows).
static inline double zkmfpcs_rangeproof_proof_KB(const ZK_MFPCS& pcs,
                                                  uint32_t rows,
                                                  const ZKMFWellFormedProof& pf)
{
    const size_t byte_len_big = (NTL::NumBits(pcs.prime_big) + 7) / 8;
    size_t bytes = 0;

    // ---- (A) Range proof part ----

    // d_multiplicity: C limb lookup vectors plus one small lex lookup vector
    for (size_t i = 0; i < pf.d_multiplicity.size(); ++i)
        bytes += pf.d_multiplicity[i].size() * byte_len_big;

    // d_RSum_H: C+1 big field elements
    bytes += pf.d_RSum_H.size() * byte_len_big;

    // RSum_proof0, RSum_proof1: C+1 ZKRationalSumcheckProofZZp each
    for (size_t i = 0; i < pf.RSum_proof0.size(); ++i)
        bytes += const_cast<ZKRationalSumcheckProofZZp&>(pf.RSum_proof0[i]).bytes();
    for (size_t i = 0; i < pf.RSum_proof1.size(); ++i)
        bytes += const_cast<ZKRationalSumcheckProofZZp&>(pf.RSum_proof1[i]).bytes();

    // tag_Rsum_proof1: C+1 big field elements
    bytes += pf.tag_Rsum_proof1.size() * byte_len_big;

    // com: 3C+1 commitments (limbs, comparison outputs, and inverses)
    bytes += pf.com.size() * Hash::DIGEST_SIZE;

    // eval_proof: 3C+1 ZKPCSEvalProof_ZZp
    for (size_t i = 0; i < pf.eval_proof.size(); ++i) {
        const auto& ep = pf.eval_proof[i];
        // eval + tag_eval
        bytes += 2 * byte_len_big;
        // ct: d_v (k elements), opened_cols_flat, merkle_proof, hd_p_check
        bytes += ep.ct.d_v.size() * byte_len_big;
        bytes += ep.ct.opened_cols_flat.size() * byte_len_big;
        bytes += merkle_multiproof_bytes(ep.ct.merkle_proof);
        bytes += Hash::DIGEST_SIZE;
    }

    // vole_mult_proof: vector<ZZ_p>
    bytes += pf.vole_mult_proof.size() * byte_len_big;

    // d_mul_res: C+1 big field elements
    bytes += pf.d_mul_res.size() * byte_len_big;

    // tag_Rsum_proof0: C+1 big field elements
    bytes += pf.tag_Rsum_proof0.size() * byte_len_big;


    double total_KB = bytes / 1024.0;
    double amortized_KB = total_KB / rows;
    return amortized_KB;
}
