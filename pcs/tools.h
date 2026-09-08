#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
#include <stdexcept>
#include <algorithm>
#include <unordered_map>
#include <NTL/vec_vec_ZZ_pE.h>
#include <NTL/ZZ_pXFactoring.h>
#include <NTL/ZZ_pEX.h>

#include "emp-tool/emp-tool.h"


using namespace std;
using namespace NTL;
using namespace emp;

// -------------------------- Hash digest --------------------------
struct hash_digest {
    unsigned char h[emp::Hash::DIGEST_SIZE];
    hash_digest() { std::memset(h, 0, sizeof(h)); }
};

static inline bool equals(const hash_digest& a, const hash_digest& b) {
    return std::memcmp(a.h, b.h, emp::Hash::DIGEST_SIZE) == 0;
}

// -------------------------- Merkle tree (1-based) --------------------------
// Tree size: 2*N (index 0 unused), leaves at [N..2N-1], root at [1]
static inline bool is_pow2_u32(uint32_t x) { return x && ((x & (x - 1)) == 0); }

static inline uint32_t next_pow2_u32(uint32_t x) {
    uint32_t p = 1;
    while (p < x) p <<= 1;
    return p;
}

static inline void build_merkle_tree_1based(const hash_digest* leaves_N, uint32_t N, hash_digest* tree_2N) {
    // leaves_N must have length N (already padded if needed)
    for (uint32_t i = 0; i < N; ++i) tree_2N[N + i] = leaves_N[i];
    for (uint32_t i = N - 1; i >= 1; --i) {
        hash_digest data[2];
        data[0] = tree_2N[2 * i];
        data[1] = tree_2N[2 * i + 1];
        emp::Hash::hash_once(tree_2N[i].h, data, sizeof(data));
        if (i == 1) break;
    }
}

struct MerkleSibling {
    uint32_t idx; // 1..2N-1
    hash_digest h;
};

struct MerkleMultiProof {
    std::vector<MerkleSibling> siblings; // sorted by idx increasing
};

// Prover: compute a deduplicated set of sibling nodes sufficient to authenticate all queried leaves.
// leaf_pos are 0-based in [0..N-1]
static inline MerkleMultiProof merkle_open_multi_1based(
    const hash_digest* tree_2N, uint32_t N,
    const std::vector<uint32_t>& leaf_pos_0based)
{
    if (!is_pow2_u32(N)) throw std::runtime_error("Merkle: N must be power of two");
    for (auto p : leaf_pos_0based) if (p >= N) throw std::runtime_error("Merkle: leaf pos out of range");

    std::vector<uint8_t> need(2 * (size_t)N, 0);
    std::vector<uint8_t> send(2 * (size_t)N, 0);

    // mark leaves as known
    for (uint32_t pos : leaf_pos_0based) need[N + pos] = 1;

    // push upward level by level
    for (uint32_t level_start = N; level_start >= 2; level_start >>= 1) {
        for (uint32_t i = level_start; i < 2 * level_start; ++i) {
            if (!need[i]) continue;
            uint32_t sib = i ^ 1;
            uint32_t parent = i >> 1;
            if (!need[sib]) send[sib] = 1;
            need[parent] = 1;
        }
        if (level_start == 2) break;
    }

    MerkleMultiProof proof;
    for (uint32_t idx = 1; idx < 2 * N; ++idx) {
        if (send[idx]) proof.siblings.push_back(MerkleSibling{idx, tree_2N[idx]});
    }

    return proof;
}

// Verifier: verify multi-proof given leaf hashes (corresponding to leaf_pos order).
struct U32Hash {
    size_t operator()(uint32_t x) const noexcept { return (size_t)x * 2654435761u; }
};

static inline bool merkle_verify_multi_1based(
    const hash_digest& root, uint32_t N,
    const std::vector<uint32_t>& leaf_pos_0based,
    const std::vector<hash_digest>& leaf_hashes,
    const MerkleMultiProof& proof)
{
    if (!is_pow2_u32(N)) return false;
    if (leaf_pos_0based.size() != leaf_hashes.size()) return false;

    std::unordered_map<uint32_t, hash_digest, U32Hash> known;
    known.reserve(leaf_pos_0based.size() * 4 + proof.siblings.size() * 2);

    // leaves
    for (size_t i = 0; i < leaf_pos_0based.size(); ++i) {
        uint32_t pos = leaf_pos_0based[i];
        if (pos >= N) return false;
        known[N + pos] = leaf_hashes[i];
    }

    // siblings
    for (auto& s : proof.siblings) {
        if (s.idx == 0 || s.idx >= 2 * N) return false;
        auto it = known.find(s.idx);
        if (it == known.end()) known.emplace(s.idx, s.h);
        else if (!equals(it->second, s.h)) return false;
    }

    // compute upwards until root
    bool progressed = true;
    while (progressed) {
        progressed = false;
        if (known.find(1) != known.end()) break;

        std::vector<uint32_t> keys;
        keys.reserve(known.size());
        for (auto& kv : known) keys.push_back(kv.first);

        for (uint32_t child : keys) {
            if (child <= 1) continue;
            uint32_t parent = child >> 1;
            uint32_t left = parent << 1;
            uint32_t right = left | 1;

            if (known.find(parent) != known.end()) continue;

            auto itL = known.find(left);
            auto itR = known.find(right);
            if (itL == known.end() || itR == known.end()) continue;

            hash_digest data[2];
            data[0] = itL->second;
            data[1] = itR->second;
            hash_digest ph;
            emp::Hash::hash_once(ph.h, data, sizeof(data));
            known.emplace(parent, ph);
            progressed = true;
        }
    }

    auto it = known.find(1);
    if (it == known.end()) return false;
    return equals(it->second, root);
}

static inline size_t merkle_multiproof_bytes(const MerkleMultiProof& mp, bool include_idx = true) {
    size_t per = emp::Hash::DIGEST_SIZE + (include_idx ? sizeof(uint32_t) : 0);
    return mp.siblings.size() * per;
}

// -------------------------- Montgomery + NTT64 --------------------------
struct Montgomery64 {
    uint64_t mod = 0;
    uint64_t inv = 0;
    uint64_t r2 = 0;

    static uint64_t neg_inv_mod2_64(uint64_t p) {
        uint64_t x = 1;
        for (int i = 0; i < 6; ++i) x *= 2 - p * x;
        return ~x + 1;
    }

    static uint64_t mod_pow_u64(uint64_t a, uint64_t e, uint64_t mod) {
        __uint128_t res = 1, x = a % mod;
        while (e) {
            if (e & 1) res = (res * x) % mod;
            x = (x * x) % mod;
            e >>= 1;
        }
        return (uint64_t)res;
    }

    void init(uint64_t p) {
        if ((p & 1ULL) == 0) throw std::runtime_error("Montgomery: mod must be odd");
        mod = p;
        inv = neg_inv_mod2_64(p);
        __uint128_t one = 1;
        __uint128_t r = (one << 64) % mod;
        r2 = (uint64_t)((r * r) % mod);
    }

    inline uint64_t reduce(__uint128_t x) const {
        uint64_t m = (uint64_t)x * inv;
        __uint128_t t = x + (__uint128_t)m * mod;
        uint64_t u = (uint64_t)(t >> 64);
        if (u >= mod) u -= mod;
        return u;
    }
    inline uint64_t to_mont(uint64_t a) const { return reduce((__uint128_t)a * r2); }
    inline uint64_t from_mont(uint64_t a) const { return reduce((__uint128_t)a); }
    inline uint64_t mul(uint64_t a, uint64_t b) const { return reduce((__uint128_t)a * b); }
    inline uint64_t add(uint64_t a, uint64_t b) const { uint64_t c=a+b; if (c>=mod) c-=mod; return c; }
    inline uint64_t sub(uint64_t a, uint64_t b) const { return (a>=b)?(a-b):(a+mod-b); }
};

struct NTT64 {
    uint64_t mod = 0;
    uint32_t logn = 0;
    uint32_t n = 0;
    Montgomery64 mont;
    std::vector<uint32_t> rev;
    std::vector<uint64_t> stage_w, stage_w_inv;
    uint64_t n_inv_mont = 0;

    static bool is_pow2(uint32_t x) { return x && ((x & (x - 1)) == 0); }
    static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t mod) { return Montgomery64::mod_pow_u64(a,e,mod); }

    void init(uint64_t p, uint32_t n_, uint64_t root_n_primitive) {
        if (!is_pow2(n_)) throw std::runtime_error("NTT64: n must be power of two");
        if ((p - 1) % n_ != 0) throw std::runtime_error("NTT64: n does not divide p-1");
        mod = p; n = n_;
        mont.init(p);

        logn = 0; while ((1u << logn) < n) ++logn;

        rev.assign(n, 0);
        for (uint32_t i=0;i<n;++i){
            uint32_t x=i, r=0;
            for (uint32_t b=0;b<logn;++b){ r=(r<<1)|(x&1); x>>=1; }
            rev[i]=r;
        }

        uint64_t root = root_n_primitive % mod;
        uint64_t root_inv = mod_pow(root, mod-2, mod);

        stage_w.resize(logn);
        stage_w_inv.resize(logn);
        for (uint32_t s=0;s<logn;++s){
            uint32_t len = 1u << (s+1);
            uint64_t wlen = mod_pow(root, n/len, mod);
            uint64_t wlen_inv = mod_pow(root_inv, n/len, mod);
            stage_w[s] = mont.to_mont(wlen);
            stage_w_inv[s] = mont.to_mont(wlen_inv);
        }

        uint64_t ninv = mod_pow(n, mod-2, mod);
        n_inv_mont = mont.to_mont(ninv);
    }

    void ntt(std::vector<uint64_t>& a, bool inverse) const {
        if (a.size() != n) throw std::runtime_error("NTT64: size mismatch");
        for (uint32_t i=0;i<n;++i) a[i] = mont.to_mont(a[i] % mod);

        for (uint32_t i=0;i<n;++i){
            uint32_t j=rev[i];
            if (j>i) std::swap(a[i], a[j]);
        }

        for (uint32_t s=0;s<logn;++s){
            uint32_t len = 1u << (s+1);
            uint32_t half = len >> 1;
            uint64_t wlen = inverse ? stage_w_inv[s] : stage_w[s];

            for (uint32_t i=0;i<n;i+=len){
                uint64_t w = mont.to_mont(1);
                for (uint32_t j=0;j<half;++j){
                    uint64_t u = a[i+j];
                    uint64_t v = mont.mul(a[i+j+half], w);
                    a[i+j] = mont.add(u,v);
                    a[i+j+half] = mont.sub(u,v);
                    w = mont.mul(w, wlen);
                }
            }
        }

        if (inverse) for (uint32_t i=0;i<n;++i) a[i] = mont.mul(a[i], n_inv_mont);
        for (uint32_t i=0;i<n;++i) a[i] = mont.from_mont(a[i]);
    }
};

static inline void twist_inplace(const Montgomery64& mont, uint64_t g, std::vector<uint64_t>& a) {
    uint64_t mod = mont.mod;
    uint64_t gp = 1 % mod;
    for (size_t t=0;t<a.size();++t){
        a[t] = (uint64_t)((__uint128_t)a[t] * gp % mod);
        gp = (uint64_t)((__uint128_t)gp * g % mod);
    }
}


// ========================== Standard RS Encoder (no block splitting) ==========================
// Uses a single k-point NTT for the full message. The encoding is:
//   1. INTT on k evaluation values → degree < k polynomial coefficients
//   2. For each extra coset c (c=1,...,num_group-1): twist coefficients by root_n^c, then NTT
// This produces the standard RS codeword and achieves distance n - k + 1.
//
// Optimizations:
//   - Harvey/Shoup modular multiplication (precomputed quotients)
//   - DIT forward NTT, DIF inverse NTT: bit-reversal only needed once
//     in the INTT→twist→NTT pipeline (between INTT output and twist input)
//   - Flat twiddle arrays for cache-friendly access
//   - Lazy reduction: intermediate values allowed in [0, 2p), final reduction at end

struct StandardRS_Encoder64 {
    uint64_t p = 0;
    uint64_t p2 = 0;  // 2*p for lazy reduction bounds
    uint32_t k = 0;
    uint32_t num_group = 0;
    uint32_t n = 0;
    double rate = 0.0;
    uint64_t root_n = 0;
    uint64_t root_k = 0;

    uint32_t logk = 0;

    // Shoup multiplication: a * w mod p, where w_shoup = floor(w * 2^64 / p)
    // Requires a < p (strict). Result in [0, 2p).
    static inline uint64_t mul_mod_shoup_lazy(uint64_t a, uint64_t w, uint64_t w_shoup, uint64_t mod) {
        uint64_t q = (uint64_t)(((__uint128_t)a * w_shoup) >> 64);
        return a * w - q * mod;  // result in [0, 2*mod)
    }

    static inline uint64_t mul_mod_shoup(uint64_t a, uint64_t w, uint64_t w_shoup, uint64_t mod) {
        uint64_t r = mul_mod_shoup_lazy(a, w, w_shoup, mod);
        return r >= mod ? r - mod : r;
    }

    static inline uint64_t shoup_quotient(uint64_t w, uint64_t mod) {
        return (uint64_t)(((__uint128_t)w << 64) / mod);
    }

    struct TwiddlePair {
        uint64_t w;
        uint64_t w_shoup;
    };

    // Flat twiddle arrays: twiddles laid out contiguously for all stages.
    // For DIT (forward): stage s has half = 2^s twiddles starting at offset sum_{i<s} 2^i = 2^s - 1
    // Total size = k - 1 (sum of 2^0 + 2^1 + ... + 2^(logk-1))
    std::vector<TwiddlePair> fwd_tw_flat;  // DIT forward twiddles
    std::vector<TwiddlePair> inv_tw_flat;  // DIF inverse twiddles (reversed stage order)

    TwiddlePair n_inv_pair;

    std::vector<uint32_t> rev;

    // Twist factors per coset
    std::vector<std::vector<TwiddlePair>> twist_factors;

    mutable std::vector<uint64_t> ws_coeff;
    mutable std::vector<uint64_t> ws_tmp;

    void init(uint64_t p_, uint32_t k_, uint32_t num_group_, uint64_t root_n_) {
        p = p_;
        p2 = 2 * p;
        k = k_;
        num_group = num_group_;
        n = k * num_group;
        rate = double(k) / double(n);
        root_n = root_n_ % p;

        if (k == 0 || (k & (k - 1)) != 0)
            throw std::runtime_error("StandardRS: k must be power of two");

        logk = 0;
        while ((1u << logk) < k) ++logk;

        root_k = NTT64::mod_pow(root_n, num_group, p);

        // Bit-reversal table
        rev.assign(k, 0);
        for (uint32_t i = 0; i < k; ++i) {
            uint32_t x = i, r = 0;
            for (uint32_t b = 0; b < logk; ++b) { r = (r << 1) | (x & 1); x >>= 1; }
            rev[i] = r;
        }

        uint64_t root_k_inv = NTT64::mod_pow(root_k, p - 2, p);

        // Build flat twiddle arrays
        // DIT forward: stage s (s=0..logk-1), half = 2^s twiddles
        //   wlen = root_k^(k / 2^(s+1)), twiddles[j] = wlen^j for j=0..half-1
        // DIF inverse: stage s (s=logk-1..0), half = 2^s twiddles
        //   wlen_inv = root_k_inv^(k / 2^(s+1)), twiddles[j] = wlen_inv^j
        fwd_tw_flat.resize(k - 1);
        inv_tw_flat.resize(k - 1);

        uint32_t offset = 0;
        for (uint32_t s = 0; s < logk; ++s) {
            uint32_t half = 1u << s;
            uint64_t wlen = NTT64::mod_pow(root_k, k >> (s + 1), p);
            uint64_t wlen_inv = NTT64::mod_pow(root_k_inv, k >> (s + 1), p);

            uint64_t w = 1, wi = 1;
            for (uint32_t j = 0; j < half; ++j) {
                fwd_tw_flat[offset + j] = { w, shoup_quotient(w, p) };
                inv_tw_flat[offset + j] = { wi, shoup_quotient(wi, p) };
                w = (uint64_t)((__uint128_t)w * wlen % p);
                wi = (uint64_t)((__uint128_t)wi * wlen_inv % p);
            }
            offset += half;
        }

        uint64_t kinv = NTT64::mod_pow(k, p - 2, p);
        n_inv_pair = { kinv, shoup_quotient(kinv, p) };

        // Twist factors
        twist_factors.resize(num_group);
        for (uint32_t c = 1; c < num_group; ++c) {
            twist_factors[c].resize(k);
            uint64_t g = NTT64::mod_pow(root_n, c, p);
            uint64_t gj = 1;
            for (uint32_t j = 0; j < k; ++j) {
                twist_factors[c][j] = { gj, shoup_quotient(gj, p) };
                gj = (uint64_t)((__uint128_t)gj * g % p);
            }
        }

        ws_coeff.resize(k);
        ws_tmp.resize(k);
    }

    // DIT forward NTT (Cooley-Tukey). Input: bit-reversed. Output: natural order.
    // Input values must be in [0, p).
    inline void ntt_dit_inplace(uint64_t* a) const {
        uint32_t tw_off = 0;
        for (uint32_t s = 0; s < logk; ++s) {
            uint32_t len = 1u << (s + 1);
            uint32_t half = len >> 1;
            const TwiddlePair* tw_s = fwd_tw_flat.data() + tw_off;

            for (uint32_t i = 0; i < k; i += len) {
                for (uint32_t j = 0; j < half; ++j) {
                    uint64_t u = a[i + j];
                    uint64_t v = mul_mod_shoup_lazy(a[i + j + half], tw_s[j].w, tw_s[j].w_shoup, p);
                    a[i + j]        = u + v;  // lazy: may be up to ~4p
                    a[i + j + half] = u + p2 - v;  // lazy: in [0, ~4p)
                }
            }
            // Reduce after each stage to keep values bounded
            // (needed because Shoup requires input < p for correctness)
            for (uint32_t i = 0; i < k; ++i) {
                if (a[i] >= p2) a[i] -= p2;
                if (a[i] >= p) a[i] -= p;
            }
            tw_off += half;
        }
    }

    // DIF inverse NTT (Gentleman-Sande). Input: natural order. Output: bit-reversed.
    // Input values must be in [0, p).
    inline void intt_dif_inplace(uint64_t* a) const {
        // DIF: stages go from logk-1 down to 0
        // inv_tw_flat is stored in the same order as fwd (stage 0 first),
        // so for DIF we access stages in reverse.
        for (int s = (int)logk - 1; s >= 0; --s) {
            uint32_t len = 1u << (s + 1);
            uint32_t half = len >> 1;
            // Offset for stage s in flat array: sum_{i<s} 2^i = 2^s - 1
            uint32_t tw_off = (1u << s) - 1;
            const TwiddlePair* tw_s = inv_tw_flat.data() + tw_off;

            for (uint32_t i = 0; i < k; i += len) {
                for (uint32_t j = 0; j < half; ++j) {
                    uint64_t u = a[i + j];
                    uint64_t v = a[i + j + half];
                    a[i + j]        = u + v;
                    uint64_t diff   = u + p2 - v;
                    a[i + j + half] = mul_mod_shoup_lazy(diff >= p2 ? diff - p2 : diff,
                                                          tw_s[j].w, tw_s[j].w_shoup, p);
                }
            }
            for (uint32_t i = 0; i < k; ++i) {
                if (a[i] >= p2) a[i] -= p2;
                if (a[i] >= p) a[i] -= p;
            }
        }

        // Multiply by 1/k
        for (uint32_t i = 0; i < k; ++i)
            a[i] = mul_mod_shoup(a[i], n_inv_pair.w, n_inv_pair.w_shoup, p);
    }

    // Encode: input message_k (length k), output parity (length (num_group-1)*k)
    inline void encode_part_packed_inplace(const uint64_t* message_k,
                                           uint64_t* out_parity) const {
        // Step 1: INTT (DIF) to get coefficients in bit-reversed order
        for (uint32_t i = 0; i < k; ++i)
            ws_coeff[i] = message_k[i] % p;

        intt_dif_inplace(ws_coeff.data());
        // ws_coeff is now in BIT-REVERSED order

        // Step 2: For each extra coset, twist (in bit-reversed order) + NTT (DIT, expects bit-reversed input)
        uint32_t out_off = 0;
        for (uint32_t c = 1; c < num_group; ++c) {
            const TwiddlePair* tf = twist_factors[c].data();
            // Twist: ws_tmp[i] = ws_coeff[i] * twist[rev[i]]
            // Because ws_coeff is bit-reversed, ws_coeff[i] = coeff[rev[i]].
            // We need DIT input[i] = coeff[rev[i]] * twist[rev[i]] = ws_coeff[i] * tf[rev[i]]
            for (uint32_t i = 0; i < k; ++i) {
                uint32_t ri = rev[i];
                ws_tmp[i] = mul_mod_shoup(ws_coeff[i], tf[ri].w, tf[ri].w_shoup, p);
            }

            ntt_dit_inplace(ws_tmp.data());

            // Final reduction and store
            for (uint32_t j = 0; j < k; ++j)
                out_parity[out_off + j] = ws_tmp[j];

            out_off += k;
        }
    }

    void linear_test() {
        std::vector<uint64_t> msg1(k, 1);
        std::vector<uint64_t> msg2(k, 2);
        std::vector<uint64_t> msg3(k, 3);

        std::vector<uint64_t> out1(n - k), out2(n - k), out3(n - k);
        encode_part_packed_inplace(msg1.data(), out1.data());
        encode_part_packed_inplace(msg2.data(), out2.data());
        encode_part_packed_inplace(msg3.data(), out3.data());

        for (size_t i = 0; i < out1.size(); ++i) {
            uint64_t tmp = (out1[i] + out2[i]) % p;
            if (tmp != out3[i]) {
                throw std::runtime_error("StandardRS_Encoder64 linear test failed");
            }
        }
    }
};


// -------------------------- NTT over BIG field --------------------------

struct NTT_ZZp {
    ZZ pZZ;
    unsigned long n = 0;
    int logn = 0;

    ZZ_p root;      // primitive n-th root
    ZZ_p root_inv;

    vector<unsigned long> rev;
    vector<ZZ_p> stage_w;      // wlen per stage
    vector<ZZ_p> stage_w_inv;
    ZZ_p n_inv;


    bool is_pow2(unsigned long n) {
        return n && ((n & (n - 1)) == 0);
    }

    // init GF(p), size n, given primitive n-th root
    void init(const ZZ& p, unsigned long n_, const ZZ& root_n_primitive) {
        if (!is_pow2(n_)) throw std::runtime_error("n must be power of two");
        pZZ = p;
        n = n_;

        ZZ_p::init(pZZ);

        // logn
        logn = 0;
        while ((1UL << logn) < n) ++logn;

        // check n | (p-1)
        ZZ pminus1 = pZZ - 1;
        QuickRem(pminus1, ZZ(n));
        if (pminus1 != 0) throw std::runtime_error("n does not divide p-1");

        root = conv<ZZ_p>(root_n_primitive % pZZ);
        if (IsZero(root)) throw std::runtime_error("root == 0");

        root_inv = inv(root);

        // bit-reversal
        rev.assign(n, 0);
        for (unsigned long i = 0; i < n; ++i) {
            unsigned long x = i, r = 0;
            for (int b = 0; b < logn; ++b) {
                r = (r << 1) | (x & 1);
                x >>= 1;
            }
            rev[i] = r;
        }

        // precompute stage roots
        stage_w.resize(logn);
        stage_w_inv.resize(logn);
        for (int s = 0; s < logn; ++s) {
            unsigned long len = 1UL << (s + 1);
            // wlen = root^(n/len)
            ZZ e = ZZ(n / len);
            stage_w[s] = power(root, e);
            stage_w_inv[s] = power(root_inv, e);
        }

        n_inv = inv(conv<ZZ_p>((long)n));
    }

    // Standard NTT with immediate reduction
    void ntt(vector<ZZ_p>& a, bool inverse) const {
        if (a.size() != n) throw std::runtime_error("size mismatch");

        // bit-reversal permutation
        for (unsigned long i = 0; i < n; ++i) {
            unsigned long j = rev[i];
            if (j > i) std::swap(a[i], a[j]);
        }

        for (int s = 0; s < logn; ++s) {
            unsigned long len = 1UL << (s + 1);
            unsigned long half = len >> 1;
            ZZ_p wlen = inverse ? stage_w_inv[s] : stage_w[s];

            for (unsigned long i = 0; i < n; i += len) {
                ZZ_p w = ZZ_p(1);
                for (unsigned long j = 0; j < half; ++j) {
                    ZZ_p u = a[i + j];
                    ZZ_p v = a[i + j + half] * w;
                    a[i + j] = u + v;
                    a[i + j + half] = u - v;
                    w *= wlen;
                }
            }
        }

        if (inverse) {
            for (unsigned long i = 0; i < n; ++i) a[i] *= n_inv;
        }
    }

};

static inline void twist_inplace(const ZZ_p& g, vector<ZZ_p>& a) {
    ZZ_p gp = ZZ_p(1);
    for (size_t t = 0; t < a.size(); ++t) {
        a[t] *= gp;
        gp *= g;
    }
}

// ========================== Standard RS Encoder for ZZ_p (no block splitting) ==========================
// Uses a single k-point NTT for the full message. The encoding is:
//   1. INTT on k evaluation values → degree < k polynomial coefficients
//   2. For each extra coset c (c=1,...,num_group-1): twist coefficients by root_n^c, then NTT
// This produces the standard RS codeword and achieves distance n - k + 1.
//
// Optimizations:
//   - Harvey/Shoup modular multiplication (precomputed quotients)
//   - DIT forward NTT, DIF inverse NTT
//   - Flat twiddle arrays for cache-friendly access
//   - Lazy reduction: intermediate values allowed in [0, 2p), final reduction at end

struct StandardRS_Encoder_ZZp {
    ZZ pZZ;
    unsigned long k = 0;
    unsigned long num_group = 0;
    unsigned long n = 0;
    double rate = 0.0;

    ZZ_p root_n;      // n-th root of unity
    ZZ_p root_k;      // k-th root of unity (root_n^num_group)

    unsigned long logk = 0;

    // Shoup multiplication: a * w mod p, where w_shoup = floor(w * 2^64 / p)
    // For ZZ_p, we use NTL's built-in mulmod with precomputed quotients
    struct TwiddlePair {
        ZZ_p w;
        ZZ w_shoup;  // Shoup quotient for fast reduction
    };

    std::vector<TwiddlePair> fwd_tw_flat;  // DIT forward twiddles
    std::vector<TwiddlePair> inv_tw_flat;  // DIF inverse twiddles

    TwiddlePair n_inv_pair;

    std::vector<unsigned long> rev;

    // Twist factors per coset
    std::vector<std::vector<TwiddlePair>> twist_factors;

    mutable std::vector<ZZ_p> ws_coeff;
    mutable std::vector<ZZ_p> ws_tmp;

    void init(const ZZ& p, unsigned long k_, unsigned long num_group_, const ZZ& root_n_) {
        pZZ = p;
        k = k_;
        num_group = num_group_;
        n = k * num_group;
        rate = (1.0 * k) / (1.0 * n);

        ZZ_p::init(pZZ);
        root_n = conv<ZZ_p>(root_n_ % pZZ);
        root_k = power(root_n, ZZ(num_group));

        if (k == 0 || (k & (k - 1)) != 0)
            throw std::runtime_error("StandardRS_Encoder_ZZp: k must be power of two");

        logk = 0;
        while ((1UL << logk) < k) ++logk;

        // Bit-reversal table
        rev.assign(k, 0);
        for (unsigned long i = 0; i < k; ++i) {
            unsigned long x = i, r = 0;
            for (unsigned long b = 0; b < logk; ++b) { r = (r << 1) | (x & 1); x >>= 1; }
            rev[i] = r;
        }

        ZZ_p root_k_inv = inv(root_k);

        // Build flat twiddle arrays
        fwd_tw_flat.resize(k - 1);
        inv_tw_flat.resize(k - 1);

        unsigned long offset = 0;
        for (unsigned long s = 0; s < logk; ++s) {
            unsigned long half = 1UL << s;
            ZZ_p wlen = power(root_k, ZZ(k >> (s + 1)));
            ZZ_p wlen_inv = power(root_k_inv, ZZ(k >> (s + 1)));

            ZZ_p w = to_ZZ_p(ZZ(1));
            ZZ_p wi = to_ZZ_p(ZZ(1));
            for (unsigned long j = 0; j < half; ++j) {
                fwd_tw_flat[offset + j] = { w, ZZ(0) };
                inv_tw_flat[offset + j] = { wi, ZZ(0) };
                w *= wlen;
                wi *= wlen_inv;
            }
            offset += half;
        }

        // 1/k
        ZZ_p kinv = inv(to_ZZ_p(ZZ(k)));
        n_inv_pair = { kinv, ZZ(0) };

        // Twist factors
        twist_factors.resize(num_group);
        for (unsigned long c = 1; c < num_group; ++c) {
            twist_factors[c].resize(k);
            ZZ_p g = power(root_n, ZZ(c));
            ZZ_p gj = to_ZZ_p(ZZ(1));
            for (unsigned long j = 0; j < k; ++j) {
                twist_factors[c][j] = { gj, ZZ(0) };
                gj *= g;
            }
        }

        ws_coeff.resize(k);
        ws_tmp.resize(k);
    }

    // DIT forward NTT. Input: bit-reversed. Output: natural order.
    inline void ntt_dit_inplace(ZZ_p* a) const {
        unsigned long tw_off = 0;
        for (unsigned long s = 0; s < logk; ++s) {
            unsigned long len = 1UL << (s + 1);
            unsigned long half = len >> 1;
            const TwiddlePair* tw_s = fwd_tw_flat.data() + tw_off;

            for (unsigned long i = 0; i < k; i += len) {
                for (unsigned long j = 0; j < half; ++j) {
                    ZZ_p u = a[i + j];
                    ZZ_p v = a[i + j + half] * tw_s[j].w;
                    a[i + j] = u + v;
                    a[i + j + half] = u - v;
                }
            }
            tw_off += half;
        }
    }

    // DIF inverse NTT. Input: natural order. Output: bit-reversed.
    inline void intt_dif_inplace(ZZ_p* a) const {
        for (long s = (long)logk - 1; s >= 0; --s) {
            unsigned long len = 1UL << (s + 1);
            unsigned long half = len >> 1;
            unsigned long tw_off = (1UL << s) - 1;
            const TwiddlePair* tw_s = inv_tw_flat.data() + tw_off;

            for (unsigned long i = 0; i < k; i += len) {
                for (unsigned long j = 0; j < half; ++j) {
                    ZZ_p u = a[i + j];
                    ZZ_p v = a[i + j + half];
                    a[i + j] = u + v;
                    a[i + j + half] = (u - v) * tw_s[j].w;
                }
            }
        }

        // Multiply by 1/k
        for (unsigned long i = 0; i < k; ++i)
            a[i] *= n_inv_pair.w;
    }

    // Encode: input message_k (length k), output parity (length (num_group-1)*k)
    inline void encode_part_packed_inplace(const ZZ_p* message_k, ZZ_p* out_parity) const {
        // Step 1: INTT (DIF) to get coefficients in bit-reversed order
        for (unsigned long i = 0; i < k; ++i)
            ws_coeff[i] = message_k[i];

        intt_dif_inplace(ws_coeff.data());

        // Step 2: For each extra coset, twist + NTT
        unsigned long out_off = 0;
        for (unsigned long c = 1; c < num_group; ++c) {
            const TwiddlePair* tf = twist_factors[c].data();
            for (unsigned long i = 0; i < k; ++i) {
                unsigned long ri = rev[i];
                ws_tmp[i] = ws_coeff[i] * tf[ri].w;
            }

            ntt_dit_inplace(ws_tmp.data());

            for (unsigned long j = 0; j < k; ++j)
                out_parity[out_off + j] = ws_tmp[j];

            out_off += k;
        }
    }

    void linear_test() {
        vector<ZZ_p> msg1(k, to_ZZ_p(ZZ(1)));
        vector<ZZ_p> msg2(k, to_ZZ_p(ZZ(2)));
        vector<ZZ_p> msg3(k, to_ZZ_p(ZZ(3)));

        vector<ZZ_p> out1(n - k), out2(n - k), out3(n - k);
        encode_part_packed_inplace(msg1.data(), out1.data());
        encode_part_packed_inplace(msg2.data(), out2.data());
        encode_part_packed_inplace(msg3.data(), out3.data());

        for (size_t i = 0; i < out1.size(); ++i) {
            auto tmp = out1[i] + out2[i];
            if (tmp != out3[i])
                throw std::runtime_error("StandardRS_Encoder_ZZp linear test failed");
        }
    }
};