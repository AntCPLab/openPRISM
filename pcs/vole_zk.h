#pragma once
#include "mfpcs.h"

/***************************************************************

                    VOLE-ZK for Multiplication 

****************************************************************/

vector<Fp> volezk_mult_prover(SmallField& field_info, vector<zz_p>& x, Fp* mactag_x, vector<zz_p>& y, Fp* mactag_y, vector<zz_p>& z, Fp* mactag_z, int length){
    field_info.ctx_p.restore();
    field_info.ctx_pe.restore();

    vector<Fp> out(2);

    Fp temp_A0, temp_A1, temp;

    // generate the random coefficient
    vec_zz_pE chi;
    random(chi, length);  
    for(int i = 0; i < length; ++i){
        // compute A0
        mul(temp_A0, mactag_x[i], mactag_y[i]);
        
        // compute A1
        mul(temp_A1, mactag_x[i], y[i]);
        mul(temp, mactag_y[i], x[i]);
        add(temp_A1, temp_A1, temp); 
        sub(temp_A1, temp_A1, mactag_z[i]);

        mul(temp_A0, temp_A0, chi[i]);
        mul(temp_A1, temp_A1, chi[i]);
        
        add(out[0], out[0], temp_A0);
        add(out[1], out[1], temp_A1);
    }

    return out;
}

Fp volezk_mult_verifier(SmallField& field_info, Fp* mackey_x, Fp* mackey_y, Fp* mackey_z, Fp& Delta, int length){
    field_info.ctx_p.restore();
    field_info.ctx_pe.restore();

    Fp B;
    zz_pE temp0, temp1;
	vec_zz_pE chi;

    random(chi, length);  // generate the random coefficient
    for(int i = 0; i < length; ++i){
        // compute B
        mul(temp0, mackey_x[i], mackey_y[i]);
        mul(temp1, mackey_z[i], Delta);

        sub(temp0, temp0, temp1);
        
        mul(temp0, temp0, chi[i]);
        
        add(B, B, temp0);
    }

	return B;
}


vector<ZZ_p> volezk_mult_prover(ZZ& p_big, vector<ZZ_p>& x, ZZ_p* mactag_x, vector<ZZ_p>& y, ZZ_p* mactag_y, vector<ZZ_p>& z, ZZ_p* mactag_z, int length){
    ZZ_p::init(p_big);

    vector<ZZ_p> out(2);

    ZZ_p temp_A0, temp_A1, temp;

    // generate the random coefficient
    vec_ZZ_p chi;
    random(chi, length);  
    for(int i = 0; i < length; ++i){
        // compute A0
        mul(temp_A0, mactag_x[i], mactag_y[i]);
        
        // compute A1
        mul(temp_A1, mactag_x[i], y[i]);
        mul(temp, mactag_y[i], x[i]);
        add(temp_A1, temp_A1, temp); 
        sub(temp_A1, temp_A1, mactag_z[i]);

        mul(temp_A0, temp_A0, chi[i]);
        mul(temp_A1, temp_A1, chi[i]);
        
        add(out[0], out[0], temp_A0);
        add(out[1], out[1], temp_A1);
    }

    return out;
}

ZZ_p volezk_mult_verifier(ZZ& p_big, ZZ_p* mackey_x, ZZ_p* mackey_y, ZZ_p* mackey_z, ZZ_p& Delta, int length){
    ZZ_p::init(p_big);

    ZZ_p B;
    ZZ_p temp0, temp1;
	vec_ZZ_p chi;

    random(chi, length);  // generate the random coefficient
    for(int i = 0; i < length; ++i){
        // compute B
        mul(temp0, mackey_x[i], mackey_y[i]);
        mul(temp1, mackey_z[i], Delta);

        sub(temp0, temp0, temp1);
        
        mul(temp0, temp0, chi[i]);
        
        add(B, B, temp0);
    }

	return B;
}

/***************************************************************

                VOLE-ZK for Module Operation

****************************************************************/

struct VolePoolBinary {
    vector<bool> U; // prover mask in F2
    vector<block> T; // prover tag
    vector<block> K; // verifier key
    block Delta;
    size_t ptrP=0, ptrV=0;
};


VolePoolBinary random_vole_binary(long length, block& Delta_, block seed = zero_block){
    VolePoolBinary res;
    res.Delta = Delta_;
    res.U.resize(length);
    res.T.resize(length);
    res.K.resize(length);
    PRG prg;
    prg.reseed(&seed);
    bool* temp_bool = new bool[length];
    block* temp_block = new block[length];
    prg.random_bool(temp_bool, length);
    prg.random_block(temp_block, length);
    for(int i = 0; i < length; ++i){
        res.U[i] = temp_bool[i];
        res.K[i] = temp_block[i];
        if(res.U[i]) res.T[i] = res.K[i] ^ res.Delta;
        else res.T[i] = res.K[i];
    }
    res.ptrP = res.ptrV = 0;

    return res;
}

// the followings are for the computation of a Boolean adder circuit
// this circuit takes an anthenticated input in_priv and a public input in_pub as inputs
// the size of in_priv/in_pub is denoted as length (including the sign bit)
// LSB of in_priv/in_pub/out is pub at index 0, the sign bit is put at index length-1
void volezk_AdderCirc_prover(int length, PRG& prg_coe, vector<bool>& in_priv, vector<block>& mactag_in_priv, vector<bool>& in_pub, bool& out, block& mactag_out, 
                        vector<bool>& mask_andgates, vector<block>& proofs_andgates, VolePoolBinary& volepool){

    // the number of AND gates are length-1, but there are only length-2 AND gates need to be proven
    //mask_andgates.resize(length-2);
    assert(volepool.ptrP + length-2 <= volepool.U.size());

    // compute the XOR of each bit of in_priv and in_pub, the results are stored in out
    // only compute the sign bit of out to save time
    out = in_priv[length-1] ^ in_pub[length-1];
    mactag_out = mactag_in_priv[length-1];

    // NOTE: carry bits are private!
    // compute the carry bits of index 0

    bool carry_prev;
    block mactag_carry_prev;
    if(in_pub[0]){
        carry_prev = in_priv[0];
        mactag_carry_prev = mactag_in_priv[0];
    }
    else{
        carry_prev = false;
        mactag_carry_prev = zero_block;
    }
    
    
    block * chi = new block[length-1];
    prg_coe.random_block(chi, length-1);

    // compute the carry bits of index 1,..., length-2
    bool temp_priv, temp_pub, temp_and;
    block mactag_temp_priv, mactag_temp_pub;
    block temp_A0, temp_A1, temp_check;

    for(int i = 1; i < length-1; ++i){
        // compute temp_priv = in_priv[i] XOR carry[i-1]
        temp_priv = in_priv[i] ^ carry_prev;
        mactag_temp_priv = mactag_in_priv[i] ^ mactag_carry_prev;

        // compute temp_pub = in_pub[i] XOR carry[i-1]
        temp_pub = in_pub[i] ^ carry_prev;
        mactag_temp_pub = mactag_carry_prev; // mactag remains the same, but mackeys should be changed

        // compute temp_and = temp_priv AND temp_pub
        temp_and = temp_priv & temp_pub;
        // using random VOLEs over F2 to compute the mask_andgates
        mask_andgates.push_back(temp_and ^ volepool.U[volepool.ptrP]);
        temp_A1 = volepool.T[volepool.ptrP++]; // mactag remains the same, but mackeys should be changed

        // compute carry[i]
        carry_prev = temp_and ^ carry_prev;
        mactag_carry_prev = temp_A1 ^ mactag_carry_prev;

        // compute the (unmasked) proofs for AND gates, and update proofs_andgates using Quicksliver
        gfmul(mactag_temp_priv, mactag_temp_pub, &temp_A0); 
        gfmul(temp_A0, chi[i-1], &temp_check);
        proofs_andgates[0] = proofs_andgates[0] ^ temp_check;
        
        if(temp_priv){
            temp_A1 = temp_A1 ^ mactag_temp_pub;
        }
        if(temp_pub){
            temp_A1 = temp_A1 ^ mactag_temp_priv;
        }
        gfmul(temp_A1, chi[i-1], &temp_check);
        proofs_andgates[1] = proofs_andgates[1] ^ temp_check;

    }

    // update the sign bit of output using carry bits
    out = out ^ carry_prev;
    mactag_out = mactag_out ^ mactag_carry_prev;
    
    delete[] chi;
}

void volezk_AdderCirc_verifier(int length, PRG& prg_coe, vector<block>& mackey_in_priv, vector<bool>& in_pub, block& mackey_out, 
                            vector<bool>& mask_andgates, block& proofs_andgates, VolePoolBinary& volepool){

    // the number of AND gates are length-1, but there are only length-2 AND gates need to be verified
    assert(volepool.ptrV + length-2 <= volepool.K.size());
    
    // compute the mackeys of the XOR of each bit of in_priv and in_pub
    // the results are stored in out
    mackey_out = mackey_in_priv[length-1];
    if(in_pub[length-1]){
        mackey_out = mackey_out ^ volepool.Delta;
    }

    // NOTE: carry bits are private!
    // compute the carry bits of index 0
    block mackey_carry;
    if(in_pub[0]){
        mackey_carry = mackey_in_priv[0];
    }
    else{
        mackey_carry = zero_block;
    }
    
    block * chi = new block[length-1];
    prg_coe.random_block(chi, length-1);


    // compute the carry bits of index 1,..., length-2
    for(int i = 1; i < length-1; ++i){
        // compute the mackeys of temp_priv = in_priv[i] XOR carry[i-1]
        block mackey_temp_priv = mackey_in_priv[i] ^ mackey_carry;

        // compute the mackeys of temp_pub = in_pub[i] XOR carry[i-1]
        block mackey_temp_pub = mackey_carry; 
        if(in_pub[i]){
            mackey_temp_pub = mackey_temp_pub ^ volepool.Delta;
        }

        // using the mask_andgates to recover mackey_temp_and
        block mackey_temp_and = volepool.K[volepool.ptrV];
        volepool.ptrV++;
        if(mask_andgates[i-1]){
            mackey_temp_and = mackey_temp_and ^ volepool.Delta;
        }

        // compute the proofs for AND gates and update proofs_andgates
        block temp_B, temp_check;
        gfmul(mackey_temp_priv, mackey_temp_pub, &temp_check); 
        temp_B = temp_check;
        gfmul(mackey_temp_and, volepool.Delta, &temp_check);
        temp_B = temp_B ^ temp_check;
        
        gfmul(temp_B, chi[i-1], &temp_check);
        proofs_andgates  = proofs_andgates ^ temp_check;

        // compute the mackeys of carry[i]
        mackey_carry = mackey_temp_and ^ mackey_carry;
    }

    // update the sign bit of output using carry bits
    mackey_out = mackey_out ^ mackey_carry;
    
    delete[] chi;
}

// the following is used to compute two's complement
vector<bool> getTwoComplement(long num, int bits){
	assert((bits > 0) and (bits < 64));
	
	vector<bool> result;

    if (num < 0) {
        long twos_complement = ~(-num) + 1;
		result.push_back(twos_complement & 1);
        for (int i = bits-2; i >= 0; i--) {
			twos_complement = twos_complement >> 1;
            result.push_back(twos_complement & 1);
        }
    } else {
		result.push_back(num & 1);
        for (int i = bits-2; i >= 0; i--) {
			num = num >> 1;
            result.push_back(num & 1);
        }
    }

    return result;
}

struct Mod_pre_data
{
    VolePoolBase t_pos;
    vector<VolePoolBase> t;
    VolePoolZZp t_big;

    vector<VolePoolBinary> bits_t_pos;
    VolePoolBinary r_bool;
    vector<VolePoolBase> r_arith, s;
    VolePoolZZp r_arith_big, s_big;
};

Mod_pre_data ttp_init_mod_pre_data(vector<SmallField>& p_small, ZZ& p_big, vector<Fp>& Delta,
                                    ZZ_p& Delta_big, block& Delta_binary, int length){
    Mod_pre_data out;
    assert(p_small.size() == Delta.size());

    // dealing with the master field
    p_small[0].ctx_p.restore();
    p_small[0].ctx_pe.restore();
    out.t_pos = random_vole_base(length, Delta[0]);

    int field_bit = int(log2(p_small[0].p)) + 1;

    out.bits_t_pos.resize(length);
    PRG prg;
    block* temp_block = new block[field_bit+1];
    for(int i = 0; i < length; ++i){
        long cur_t_pos = out.t_pos.U[i];

        out.bits_t_pos[i].U = getTwoComplement(cur_t_pos, field_bit+1);
        out.bits_t_pos[i].K.resize(field_bit+1);
        out.bits_t_pos[i].T.resize(field_bit+1);
        prg.random_block(temp_block,field_bit+1);
        for(int j = 0; j < field_bit + 1; ++j){
            out.bits_t_pos[i].K[j] = temp_block[j];
            if(out.bits_t_pos[i].U[j]) out.bits_t_pos[i].T[j] = out.bits_t_pos[i].K[j] ^ Delta_binary;
            else out.bits_t_pos[i].T[j] = out.bits_t_pos[i].K[j];
        }
    }

    // sample random binary vole
    out.r_bool = random_vole_binary(length, Delta_binary);

    // compute t_i = t_pos mod q_i, and obtain r_arith, s
    out.t.resize(p_small.size() - 1);
    out.r_arith.resize(p_small.size() - 1);
    out.s.resize(p_small.size() - 1);
    for(int i = 0; i < p_small.size() - 1; ++i){
        p_small[i + 1].ctx_p.restore();
        p_small[i + 1].ctx_pe.restore();

        out.t[i].U.resize(length);
        out.t[i].T.resize(length);
        out.t[i].K.resize(length);

        out.r_arith[i].U.resize(length);
        out.r_arith[i].T.resize(length);
        out.r_arith[i].K.resize(length);

        out.s[i].U.resize(length);
        out.s[i].T.resize(length);
        out.s[i].K.resize(length);

        auto pi = p_small[i + 1].p;
        for(int j = 0; j < length; ++j){
            out.t[i].U[j] = out.t_pos.U[j] % pi;
            out.t[i].K[j] = random_zz_pE();
            out.t[i].T[j] = out.t[i].K[j] - out.t[i].U[j] * Delta[i + 1];

            out.r_arith[i].K[j] = random_zz_pE();
            long s_val;
            if(out.r_bool.U[j]){
                out.r_arith[i].U[j] = 1L;
                out.r_arith[i].T[j] = out.r_arith[i].K[j] - Delta[i + 1];
                s_val = -1;
            }
            else{
                out.r_arith[i].U[j] = 0L;
                out.r_arith[i].T[j] = out.r_arith[i].K[j];
                s_val = 1;
            }

            zz_p s_zz_p(s_val);
            out.s[i].U[j] = inv(s_zz_p).LoopHole();
            out.s[i].K[j] = random_zz_pE();
            out.s[i].T[j] = out.s[i].K[j] - out.s[i].U[j] * Delta[i + 1];
        }
    }

    // dealing with the big prime
    NTL::ZZ_p::init(p_big);
    out.t_big.U.resize(length);
    out.t_big.K.resize(length);
    out.t_big.T.resize(length);
    out.r_arith_big.U.resize(length);
    out.r_arith_big.K.resize(length);
    out.r_arith_big.T.resize(length);
    out.s_big.U.resize(length);
    out.s_big.K.resize(length);
    out.s_big.T.resize(length);

    for(int i = 0; i < length; ++i){
        long cur_t_pos = out.t_pos.U[i];
        out.t_big.U[i] = to_ZZ_p(cur_t_pos);
        out.t_big.K[i] = random_ZZ_p();
        out.t_big.T[i] = out.t_big.K[i] - out.t_big.U[i] * Delta_big;

        out.r_arith_big.K[i] = random_ZZ_p();
        long s_val;
        if(out.r_bool.U[i]){
            out.r_arith_big.U[i] = ZZ_p(1);
            out.r_arith_big.T[i] = out.r_arith_big.K[i] - Delta_big;
            s_val = -1;
        }
        else{
            out.r_arith_big.U[i] = ZZ_p(0);
            out.r_arith_big.T[i] = out.r_arith_big.K[i];
            s_val = 1;
        }

        ZZ_p s_ZZ_p(s_val);
        out.s_big.U[i] = inv(s_ZZ_p);
        out.s_big.K[i] = random_ZZ_p();
        out.s_big.T[i] = out.s_big.K[i] - out.s_big.U[i] * Delta_big;
    }

    return out;
}

struct MOD_proof{
    vector<vector<zz_p>> delta_mult;
    vector<vector<Fp>> proof_mult;
    vector<ZZ_p> delta_mult_big;
    vector<ZZ_p> proof_mult_big;

    vector<vector<bool>> delta_andgates;
    vector<block> proof_andgates;
    vector<uint64_t> open_mask_x_pos;
    vector<bool> open_c;
    vector<Fp> open_mactag_mask_x_pos;
    vector<block> open_mactag_c;

    vector<vector<Fp>> open_mactag_h;
    vector<ZZ_p> open_mactag_h_big;
};

// NOTE: x[0] stores both x over p[0] and x over big-prime field
MOD_proof volezk_mod_prover(vector<SmallField>& p_small, ZZ p_big, vector<vector<uint64_t>>& x, vector<Fp*>& mactag_x, 
        ZZ_p* mactag_x_big, vector<unsigned char> prg_seed, Mod_pre_data& pre_info,
        vector<VolePoolBase>& volepool_base, VolePoolBinary& volepool_binary, VolePoolZZp& volepool_big, int length){

    MOD_proof out;
    assert(p_small.size() == volepool_base.size());

    SetSeed(prg_seed.data(), prg_seed.size());
    uint64_t seed_tmp0 = NTL::RandomBnd(100), seed_tmp1 =  NTL::RandomBnd(101);
    block seed = makeBlock(seed_tmp0, seed_tmp1);
    PRG prg;
    prg.reseed(&seed);

    // compute mask_x_i = t_i + x_i 
    p_small[0].ctx_p.restore();
    p_small[0].ctx_pe.restore();
    out.open_mask_x_pos.resize(length);
    out.open_mactag_mask_x_pos.resize(length);
    for(int i = 0; i < length; ++i){
        auto add_result = x[0][i] + pre_info.t_pos.U[i];
        out.open_mask_x_pos[i] = (add_result > p_small[0].p) ? add_result - p_small[0].p : add_result;
        add(out.open_mactag_mask_x_pos[i], mactag_x[0][i], pre_info.t_pos.T[i]);
    }
    //vector<vector<uint64_t>> mask_x(p_small.size() - 1);
    vector<vector<Fp>> mactag_mask_x(p_small.size() - 1);
    for(int i = 0; i < p_small.size() - 1; ++i){
        int pos = i + 1;
        p_small[pos].ctx_p.restore();
        p_small[pos].ctx_pe.restore();

        //mask_x[i].resize(length);
        mactag_mask_x[i].resize(length);
        for(int j = 0; j < length; ++j){
            // auto add_result = x[pos][j] + pre_info.t[i].U[j];
            // mask_x[i][j] = (add_result > p_small[pos].p) ? add_result - p_small[pos].p : add_result;
            add(mactag_mask_x[i][j], mactag_x[pos][j], pre_info.t[i].T[j]);
        }
    }
    NTL::ZZ_p::init(p_big);
    //vector<ZZ_p> mask_x_big(length); 
    vector<ZZ_p> mactag_mask_x_big(length);
    for(int j = 0; j < length; ++j){
        //add(mask_x_big[j], x[0][j], pre_info.t_big.U[j]);
        add(mactag_mask_x_big[j], mactag_x_big[j], pre_info.t_big.T[j]);
    }

    // get the two's complement of -mask_x[posindex]
    vector<vector<bool>> bits_mask_x;
    int field_bits = int(log2(p_small[0].p)) + 1;
    int num_bits = field_bits + 1;
    vector<long> value_mask_x;
    for(int j = 0; j < length; ++j){
        long value = out.open_mask_x_pos[j];
        value_mask_x.emplace_back(value);
        bits_mask_x.emplace_back(getTwoComplement(-value, num_bits));
    }

    out.delta_andgates.resize(length);
    out.proof_andgates.resize(2);
    for(int j = 0; j < length; ++j){
        // run an adder circuit to emulate comparison 
        bool out_value;
        block mactag_out;
        volezk_AdderCirc_prover(num_bits, prg, pre_info.bits_t_pos[j].U, pre_info.bits_t_pos[j].T, bits_mask_x[j], out_value, mactag_out, out.delta_andgates[j], out.proof_andgates, volepool_binary);

        // flip the sign bit
        out_value = out_value ^ true;
        // mactag remains the same, but mackeys should be changed

        // compute open_c = out XOR r
        out.open_c.push_back(out_value ^ pre_info.r_bool.U[j]);
        out.open_mactag_c.push_back(mactag_out ^ pre_info.r_bool.T[j]);
    }

    out.proof_mult.resize(p_small.size() - 1);
    out.delta_mult.resize(p_small.size() - 1);
    out.open_mactag_h.resize(p_small.size() - 1);
    for(int i = 0; i < p_small.size() - 1; ++i){
        int pos = i + 1;
        p_small[pos].ctx_p.restore();
        p_small[pos].ctx_pe.restore();

        vector<zz_p> sign_bit(length), temp_value(length);
        vector<Fp> temp_mactag(length);

        // compute the sign bit over q_i
        // first of all, compute temp_value = open_c - r_arith
        for(int j = 0; j < length; ++j){
            temp_mactag[j] = - pre_info.r_arith[i].T[j];
            long r_arith_value = pre_info.r_arith[i].U[j];
            if(out.open_c[j]){
                temp_value[j] = 1 - r_arith_value;
                // mactag remains the same, but the mackey should be changed
            }
            else{
                temp_value[j] = -r_arith_value;
            }
        }

        // secondly, compute sign_bit = temp_value * s
        out.delta_mult[i].resize(length);
        vector<zz_p> s(length);
        //vector<Fp> mactag_sign_bit(length);
        for(int j = 0; j < length; ++j){
            s[j] = pre_info.s[i].U[j];
            mul(sign_bit[j], temp_value[j], s[j]);
            out.delta_mult[i][j] = sign_bit[j] - volepool_base[pos].U[volepool_base[pos].ptrP + j];
            //mactag_sign_bit[j] = volepool_base[pos].T[volepool_base[pos].ptrP + j];
        }
        auto mactag_sign_bit = &volepool_base[pos].T[volepool_base[pos].ptrP];
        volepool_base[pos].ptrP += length;

        out.proof_mult[i] = volezk_mult_prover(p_small[pos], temp_value, temp_mactag.data(), s, &pre_info.s[i].T[0], sign_bit, mactag_sign_bit, length);

        // compute h
        // firstly, compute scaled_sign = sign_bit * p0
        //vector<zz_p> scaled_sign(length);
        vector<Fp> mactag_scaled_sign(length);

        for(int j = 0; j < length; ++j){
            //mul(scaled_sign[j], sign_bit[j], p_small[0].p);
            mul(mactag_scaled_sign[j], mactag_sign_bit[j], p_small[0].p);
        }
        // secondly, compute scaled_sign = scaled_sign + value_mask_x
        // for(int j = 0; j < length; ++j){
        //     add(scaled_sign[j], scaled_sign[j], value_mask_x[j]);
        //     // mactag remains the same, but mackey should be changed
        // }

        // finally, compute h = mask_x[i] - scaled_sign
        //vector<zz_p> h(length);
        out.open_mactag_h[i].resize(length);

        for(int j = 0; j < length; ++j){
            // sub(h[j], mask_x[i][j], scaled_sign[j]);
            // if(h[j] != 0) cout << "h computation is wrong\n";
            sub(out.open_mactag_h[i][j], mactag_mask_x[i][j], mactag_scaled_sign[j]);
        }
    }
    // Dealing with the big field
    NTL::ZZ_p::init(p_big);
    // compute the sign bit over q_i
    // first of all, compute temp_value = open_c - r_airth
    vector<ZZ_p> sign_bit(length), temp_value(length);
    vector<ZZ_p> temp_mactag(length);
    for(int j = 0; j < length; ++j){
        temp_mactag[j] = - pre_info.r_arith_big.T[j];
        if(out.open_c[j]){
            temp_value[j] = 1 - pre_info.r_arith_big.U[j];
            // mactag remains the same, but the mackey should be changed
        }
        else{
            temp_value[j] = -pre_info.r_arith_big.U[j];
        }
    }
    // secondly, compute sign_bit = temp_value * s
    out.delta_mult_big.resize(length);
    //vector<ZZ_p> s(length), mactag_sign_bit(length);
    for(int j = 0; j < length; ++j){
        mul(sign_bit[j], temp_value[j], pre_info.s_big.U[j]);
        out.delta_mult_big[j] = sign_bit[j] - volepool_big.U[volepool_big.ptrP + j];
        //mactag_sign_bit[j] = volepool_big.T[volepool_big.ptrP + j];
    }
    auto mactag_sign_bit = &volepool_big.T[volepool_big.ptrP];
    volepool_big.ptrP += length;
    out.proof_mult_big = volezk_mult_prover(p_big, temp_value, temp_mactag.data(), pre_info.s_big.U, &pre_info.s_big.T[0], sign_bit, mactag_sign_bit, length);
    
    // compute h
    // firstly, compute scaled_sign = sign_bit * p0
    //vector<ZZ_p> scaled_sign(length);
    vector<ZZ_p> mactag_scaled_sign(length);

    for(int j = 0; j < length; ++j){
        //mul(scaled_sign[j], sign_bit[j], p_small[0].p);
        mul(mactag_scaled_sign[j], mactag_sign_bit[j], p_small[0].p);
    }
    // secondly, compute scaled_sign = scaled_sign + value_mask_x
    // for(int j = 0; j < length; ++j){
    //     add(scaled_sign[j], scaled_sign[j], value_mask_x[j]);
    //     // mactag remains the same, but mackey should be changed
    // }

    // finally, compute h = mask_x[i] - scaled_sign
    //vector<ZZ_p> h(length);
    out.open_mactag_h_big.resize(length);

    for(int j = 0; j < length; ++j){
        //sub(h[j], mask_x_big[j], scaled_sign[j]);
        sub(out.open_mactag_h_big[j], mactag_mask_x_big[j], mactag_scaled_sign[j]);
    }

    return out;
}

bool volezk_mod_verifier(vector<SmallField>& p_small, ZZ& p_big, vector<Fp>& Delta, ZZ_p& Delta_big, block& Delta_binary, 
          vector<Fp*>& mackey_x, ZZ_p* mackey_x_big, MOD_proof& proof, vector<unsigned char>& prg_seed, Mod_pre_data& pre_info,
          vector<VolePoolBase>& volepool_base, VolePoolBinary& volepool_binary, VolePoolZZp& volepool_big, int length){

    assert(p_small.size() == Delta.size());
    assert(p_small.size() == volepool_base.size());

    SetSeed(prg_seed.data(), prg_seed.size());
    uint64_t seed_tmp0 = NTL::RandomBnd(100), seed_tmp1 =  NTL::RandomBnd(101);
    block seed = makeBlock(seed_tmp0, seed_tmp1);
    PRG prg;
    prg.reseed(&seed);

    // compute the mackeys of mask_x_i = t_i + x_i 
    p_small[0].ctx_p.restore();
    p_small[0].ctx_pe.restore();
    vector<Fp> mackey_mask_x_pos(length);
    for(int i = 0; i < length; ++i){
        add(mackey_mask_x_pos[i], mackey_x[0][i], pre_info.t_pos.K[i]);
    }
    vector<vector<Fp>> mackey_mask_x(p_small.size() - 1);
    for(int i = 0; i < p_small.size() - 1; ++i){
        int pos = i + 1;
        p_small[pos].ctx_p.restore();
        p_small[pos].ctx_pe.restore();

        mackey_mask_x[i].resize(length);
        for(int j = 0; j < length; ++j){
            add(mackey_mask_x[i][j], mackey_x[pos][j], pre_info.t[i].K[j]);
        }
    }
    NTL::ZZ_p::init(p_big);
    vector<ZZ_p> mackey_mask_x_big(length);
    for(int j = 0; j < length; ++j){
        add(mackey_mask_x_big[j], mackey_x_big[j], pre_info.t_big.K[j]);
    }

    // get the two's complement of -mask_x[posindex]
    vector<vector<bool>> bits_mask_x;
    int field_bits = int(log2(p_small[0].p)) + 1;
    int num_bits = field_bits + 1;
    vector<long> value_mask_x;
    zz_pE temp_pe;
    p_small[0].ctx_p.restore();
    p_small[0].ctx_pe.restore();
    for(int j = 0; j < length; ++j){
        long value = proof.open_mask_x_pos[j];
        value_mask_x.emplace_back(value);
        bits_mask_x.emplace_back(getTwoComplement(-value, num_bits));

        mul(temp_pe, proof.open_mask_x_pos[j], Delta[0]);
        sub(temp_pe, mackey_mask_x_pos[j], temp_pe);
        if(proof.open_mactag_mask_x_pos[j] != temp_pe){
            throw std::runtime_error("VOLE checks for open_mask_x_pos fail!");
        }
    }

    block vproof_andgates = zero_block;
    for(int j = 0; j < length; ++j){
        // run an adder circuit to emulate comparison 
        block mackey_out;
        volezk_AdderCirc_verifier(num_bits, prg, pre_info.bits_t_pos[j].K, bits_mask_x[j], mackey_out, proof.delta_andgates[j], vproof_andgates, volepool_binary);

        // flip the sign bit, and the mackey should be changed
		mackey_out = mackey_out ^ Delta_binary;

        // compute open_c = out XOR r
        block open_mackey_c = mackey_out ^ pre_info.r_bool.K[j];
        if(proof.open_c[j]){
            open_mackey_c = open_mackey_c ^ Delta_binary;
            if(!cmpBlock(&open_mackey_c, &proof.open_mactag_c[j], 1)){
                throw std::runtime_error("VOLE checks for open_c fail!");
            }
        }
    }
    block temp_block;
    gfmul(proof.proof_andgates[1], Delta_binary, &temp_block);
    temp_block = temp_block ^ proof.proof_andgates[0];
    if(!cmpBlock(&temp_block, &vproof_andgates, 1)) return false;

    vector<Fp> vproof_mult(p_small.size() - 1);
    for(int i = 0; i < p_small.size() - 1; ++i){
        int pos = i + 1;
        p_small[pos].ctx_p.restore();
        p_small[pos].ctx_pe.restore();

        vector<Fp> temp_mackey(length), mackey_sign_bit(length);
    
        // compute the sign bit over q_i
        // first of all, compute temp_value = open_c - r_arith
        for(int j = 0; j < length; ++j){
            temp_mackey[j] = - pre_info.r_arith[i].K[j];
            if(proof.open_c[j]){
                add(temp_mackey[j], temp_mackey[j], Delta[pos]);
            }
        }
        
        // secondly, compute sign_bit = temp_value * s
        Fp tmp_fp;
        for(int j = 0; j < length; ++j){
            mul(tmp_fp, proof.delta_mult[i][j], Delta[pos]);
            add(mackey_sign_bit[j], tmp_fp, volepool_base[pos].K[volepool_base[pos].ptrV + j]);
        }
        volepool_base[pos].ptrV += length;

        vproof_mult[i] = volezk_mult_verifier(p_small[pos], temp_mackey.data(), &pre_info.s[i].K[0], mackey_sign_bit.data(), Delta[pos], length);
        if(proof.proof_mult[i][0] + proof.proof_mult[i][1] * Delta[pos] != vproof_mult[i]){
            cout << "vole for mult fails at " << i << endl;
            return false;
        }
            

        // compute h
        // firstly, compute scaled_sign = sign_bit * p0
        vector<Fp> mackey_scaled_sign(length);

        for(int j = 0; j < length; ++j){
            mul(mackey_scaled_sign[j], mackey_sign_bit[j], p_small[0].p);
        }
        // secondly, compute scaled_sign = scaled_sign + value_mask_x
        for(int j = 0; j < length; ++j){
            mul(tmp_fp, value_mask_x[j], Delta[pos]);
            add(mackey_scaled_sign[j], mackey_scaled_sign[j], tmp_fp);
        }

        // finally, compute h = mask_x[i] - scaled_sign
        Fp mackey_h;
        for(int j = 0; j < length; ++j){
            sub(mackey_h, mackey_mask_x[i][j], mackey_scaled_sign[j]);

            if(mackey_h != proof.open_mactag_h[i][j]){
                cout << "i: " << i << " j: " << j << endl;
                throw std::runtime_error("VOLE checks for h fail!");
            }
        }
    }
    // Dealing with the big field
    NTL::ZZ_p::init(p_big);
    // compute the sign bit over q_i
    // first of all, compute temp_value = open_c - r_arith
    vector<ZZ_p> temp_mackey(length), mackey_sign_bit(length);
    for(int j = 0; j < length; ++j){
        temp_mackey[j] = -pre_info.r_arith_big.K[j];
        if(proof.open_c[j]){
            add(temp_mackey[j], temp_mackey[j], Delta_big);
        }
    }
    // secondly, compute sign_bit = temp_value * s
    ZZ_p tmp_ZZp;
    for(int j = 0; j < length; ++j){
        mul(tmp_ZZp, proof.delta_mult_big[j], Delta_big);
        add(mackey_sign_bit[j], tmp_ZZp, volepool_big.K[volepool_big.ptrV + j]);
    }
    volepool_big.ptrV += length;
    ZZ_p vproof_mult_big = volezk_mult_verifier(p_big, temp_mackey.data(), &pre_info.s_big.K[0], mackey_sign_bit.data(), Delta_big, length);
    if(proof.proof_mult_big[0] + proof.proof_mult_big[1] * Delta_big != vproof_mult_big){
        cout << "vole for mult over the big field fails" << endl;
        return false;
    }

    // compute h
    // firstly, compute scaled_sign = sign_bit * p0
    vector<ZZ_p> mackey_scaled_sign(length);

    for(int j = 0; j < length; ++j){
        mul(mackey_scaled_sign[j], mackey_sign_bit[j], p_small[0].p);
    }
    // secondly, compute scaled_sign = scaled_sign + value_mask_x
    for(int j = 0; j < length; ++j){
        mul(tmp_ZZp, value_mask_x[j], Delta_big);
        add(mackey_scaled_sign[j], mackey_scaled_sign[j], tmp_ZZp);
    }

    // finally, compute h = mask_x[i] - scaled_sign
    ZZ_p mackey_h;
    for(int j = 0; j < length; ++j){
        sub(mackey_h, mackey_mask_x_big[j], mackey_scaled_sign[j]);

        if(mackey_h != proof.open_mactag_h_big[j]){
            throw std::runtime_error("VOLE checks for h (over big-prime field) fail!");
        }
    }

    return true;
}

// simplifed volezk_mod
struct Mod_pre_data_simple
{
    VolePoolBase t_pos;
    VolePoolZZp t_big;

    vector<VolePoolBinary> bits_t_pos;
    VolePoolBinary r_bool;
    VolePoolZZp r_arith_big, s_big;
};

Mod_pre_data_simple ttp_init_mod_pre_data_simple(SmallField& p_small, ZZ& p_big, Fp& Delta,
                                    ZZ_p& Delta_big, block& Delta_binary, int length){
    Mod_pre_data_simple out;
    // dealing with the master field
    p_small.ctx_p.restore();
    p_small.ctx_pe.restore();
    out.t_pos = random_vole_base(length, Delta);

    int field_bit = int(log2(p_small.p)) + 1;

    out.bits_t_pos.resize(length);
    PRG prg;
    block* temp_block = new block[field_bit+1];
    for(int i = 0; i < length; ++i){
        long cur_t_pos = out.t_pos.U[i];

        out.bits_t_pos[i].U = getTwoComplement(cur_t_pos, field_bit+1);
        out.bits_t_pos[i].K.resize(field_bit+1);
        out.bits_t_pos[i].T.resize(field_bit+1);
        prg.random_block(temp_block,field_bit+1);
        for(int j = 0; j < field_bit + 1; ++j){
            out.bits_t_pos[i].K[j] = temp_block[j];
            if(out.bits_t_pos[i].U[j]) out.bits_t_pos[i].T[j] = out.bits_t_pos[i].K[j] ^ Delta_binary;
            else out.bits_t_pos[i].T[j] = out.bits_t_pos[i].K[j];
        }
    }

    // sample random binary vole
    out.r_bool = random_vole_binary(length, Delta_binary);

    // dealing with the big prime
    NTL::ZZ_p::init(p_big);
    out.t_big.U.resize(length);
    out.t_big.K.resize(length);
    out.t_big.T.resize(length);
    out.r_arith_big.U.resize(length);
    out.r_arith_big.K.resize(length);
    out.r_arith_big.T.resize(length);
    out.s_big.U.resize(length);
    out.s_big.K.resize(length);
    out.s_big.T.resize(length);

    for(int i = 0; i < length; ++i){
        long cur_t_pos = out.t_pos.U[i];
        out.t_big.U[i] = to_ZZ_p(cur_t_pos);
        out.t_big.K[i] = random_ZZ_p();
        out.t_big.T[i] = out.t_big.K[i] - out.t_big.U[i] * Delta_big;

        out.r_arith_big.K[i] = random_ZZ_p();
        long s_val;
        if(out.r_bool.U[i]){
            out.r_arith_big.U[i] = ZZ_p(1);
            out.r_arith_big.T[i] = out.r_arith_big.K[i] - Delta_big;
            s_val = -1;
        }
        else{
            out.r_arith_big.U[i] = ZZ_p(0);
            out.r_arith_big.T[i] = out.r_arith_big.K[i];
            s_val = 1;
        }

        ZZ_p s_ZZ_p(s_val);
        out.s_big.U[i] = inv(s_ZZ_p);
        out.s_big.K[i] = random_ZZ_p();
        out.s_big.T[i] = out.s_big.K[i] - out.s_big.U[i] * Delta_big;
    }

    return out;
}

struct MOD_proof_simple{
    vector<ZZ_p> delta_mult_big;
    vector<ZZ_p> proof_mult_big;

    vector<vector<bool>> delta_andgates;
    vector<block> proof_andgates;
    vector<uint64_t> open_mask_x_pos;
    vector<bool> open_c;
    vector<Fp> open_mactag_mask_x_pos;
    vector<block> open_mactag_c;

    vector<ZZ_p> open_mactag_h_big;
};

// NOTE: x[0] stores both x over p[0] and x over big-prime field
MOD_proof_simple volezk_mod_prover_simple(SmallField& p_small, ZZ p_big,  vector<uint64_t>& x, Fp* mactag_x, 
        ZZ_p* mactag_x_big, vector<unsigned char>& prg_seed, Mod_pre_data_simple& pre_info,
        VolePoolBinary& volepool_binary, VolePoolZZp& volepool_big, int length){

    MOD_proof_simple out;

    SetSeed(prg_seed.data(), prg_seed.size());
    uint64_t seed_tmp0 = NTL::RandomBnd(100), seed_tmp1 =  NTL::RandomBnd(101);
    block seed = makeBlock(seed_tmp0, seed_tmp1);
    PRG prg;
    prg.reseed(&seed);

    // compute mask_x_i = t_i + x_i 
    p_small.ctx_p.restore();
    p_small.ctx_pe.restore();
    out.open_mask_x_pos.resize(length);
    out.open_mactag_mask_x_pos.resize(length);
    for(int i = 0; i < length; ++i){
        auto add_result = x[i] + pre_info.t_pos.U[i];
        out.open_mask_x_pos[i] = (add_result > p_small.p) ? add_result - p_small.p : add_result;
        add(out.open_mactag_mask_x_pos[i], mactag_x[i], pre_info.t_pos.T[i]);
    }
    NTL::ZZ_p::init(p_big);
    //vector<ZZ_p> mask_x_big(length);
    vector<ZZ_p> mactag_mask_x_big(length);
    for(int j = 0; j < length; ++j){
        //add(mask_x_big[j], x[j], pre_info.t_big.U[j]);
        add(mactag_mask_x_big[j], mactag_x_big[j], pre_info.t_big.T[j]);
    }

    // get the two's complement of -mask_x[posindex]
    vector<vector<bool>> bits_mask_x;
    int field_bits = int(log2(p_small.p)) + 1;
    int num_bits = field_bits + 1;
    vector<long> value_mask_x;
    for(int j = 0; j < length; ++j){
        long value = out.open_mask_x_pos[j];
        value_mask_x.emplace_back(value);
        bits_mask_x.emplace_back(getTwoComplement(-value, num_bits));
    }

    out.delta_andgates.resize(length);
    out.proof_andgates.resize(2);
    for(int j = 0; j < length; ++j){
        // run an adder circuit to emulate comparison 
        bool out_value;
        block mactag_out;
        volezk_AdderCirc_prover(num_bits, prg, pre_info.bits_t_pos[j].U, pre_info.bits_t_pos[j].T, bits_mask_x[j], out_value, mactag_out, out.delta_andgates[j], out.proof_andgates, volepool_binary);

        // flip the sign bit
        out_value = out_value ^ true;
        // mactag remains the same, but mackeys should be changed

        // compute open_c = out XOR r
        out.open_c.push_back(out_value ^ pre_info.r_bool.U[j]);
        out.open_mactag_c.push_back(mactag_out ^ pre_info.r_bool.T[j]);
    }

    // Dealing with the big field
    NTL::ZZ_p::init(p_big);
    // compute the sign bit over q_i
    // first of all, compute temp_value = open_c - r_airth
    vector<ZZ_p> sign_bit(length), temp_value(length);
    vector<ZZ_p> temp_mactag(length);
    for(int j = 0; j < length; ++j){
        temp_mactag[j] = - pre_info.r_arith_big.T[j];
        if(out.open_c[j]){
            temp_value[j] = 1 - pre_info.r_arith_big.U[j];
            // mactag remains the same, but the mackey should be changed
        }
        else{
            temp_value[j] = -pre_info.r_arith_big.U[j];
        }
    }
    // secondly, compute sign_bit = temp_value * s
    out.delta_mult_big.resize(length);
    //vector<ZZ_p> s(length), mactag_sign_bit(length);
    for(int j = 0; j < length; ++j){
        mul(sign_bit[j], temp_value[j], pre_info.s_big.U[j]);
        out.delta_mult_big[j] = sign_bit[j] - volepool_big.U[volepool_big.ptrP + j];
        //mactag_sign_bit[j] = volepool_big.T[volepool_big.ptrP + j];
    }
    auto mactag_sign_bit = &volepool_big.T[volepool_big.ptrP];
    volepool_big.ptrP += length;
    out.proof_mult_big = volezk_mult_prover(p_big, temp_value, temp_mactag.data(), pre_info.s_big.U, &pre_info.s_big.T[0], sign_bit, mactag_sign_bit, length);
    
    // compute h
    // firstly, compute scaled_sign = sign_bit * p0
    //vector<ZZ_p> scaled_sign(length);
    vector<ZZ_p> mactag_scaled_sign(length);

    for(int j = 0; j < length; ++j){
        //mul(scaled_sign[j], sign_bit[j], p_small.p);
        mul(mactag_scaled_sign[j], mactag_sign_bit[j], p_small.p);
    }
    // secondly, compute scaled_sign = scaled_sign + value_mask_x
    // for(int j = 0; j < length; ++j){
    //     add(scaled_sign[j], scaled_sign[j], value_mask_x[j]);
    //     // mactag remains the same, but mackey should be changed
    // }

    // finally, compute h = mask_x[i] - scaled_sign
    //vector<ZZ_p> h(length);
    out.open_mactag_h_big.resize(length);

    for(int j = 0; j < length; ++j){
        //sub(h[j], mask_x_big[j], scaled_sign[j]);
        sub(out.open_mactag_h_big[j], mactag_mask_x_big[j], mactag_scaled_sign[j]);
    }

    return out;
}

bool volezk_mod_verifier_simple(SmallField& p_small, ZZ p_big, Fp Delta, ZZ_p Delta_big, block Delta_binary, 
          Fp* mackey_x, ZZ_p* mackey_x_big, MOD_proof_simple& proof, vector<unsigned char>& prg_seed, Mod_pre_data_simple& pre_info,
          VolePoolBinary& volepool_binary, VolePoolZZp& volepool_big, int length){

    SetSeed(prg_seed.data(), prg_seed.size());
    uint64_t seed_tmp0 = NTL::RandomBnd(100), seed_tmp1 =  NTL::RandomBnd(101);
    block seed = makeBlock(seed_tmp0, seed_tmp1);
    PRG prg;
    prg.reseed(&seed);

    // compute the mackeys of mask_x_i = t_i + x_i 
    p_small.ctx_p.restore();
    p_small.ctx_pe.restore();
    vector<Fp> mackey_mask_x_pos(length);
    for(int i = 0; i < length; ++i){
        add(mackey_mask_x_pos[i], mackey_x[i], pre_info.t_pos.K[i]);
    }
    NTL::ZZ_p::init(p_big);
    vector<ZZ_p> mackey_mask_x_big(length);
    for(int j = 0; j < length; ++j){
        add(mackey_mask_x_big[j], mackey_x_big[j], pre_info.t_big.K[j]);
    }

    // get the two's complement of -mask_x[posindex]
    vector<vector<bool>> bits_mask_x;
    int field_bits = int(log2(p_small.p)) + 1;
    int num_bits = field_bits + 1;
    vector<long> value_mask_x;
    zz_pE temp_pe;
    p_small.ctx_p.restore();
    p_small.ctx_pe.restore();
    for(int j = 0; j < length; ++j){
        long value = proof.open_mask_x_pos[j];
        value_mask_x.emplace_back(value);
        bits_mask_x.emplace_back(getTwoComplement(-value, num_bits));

        mul(temp_pe, proof.open_mask_x_pos[j], Delta);
        sub(temp_pe, mackey_mask_x_pos[j], temp_pe);
        if(proof.open_mactag_mask_x_pos[j] != temp_pe){
            throw std::runtime_error("VOLE checks for open_mask_x_pos fail!");
        }
    }

    block vproof_andgates = zero_block;
    for(int j = 0; j < length; ++j){
        // run an adder circuit to emulate comparison 
        block mackey_out;
        volezk_AdderCirc_verifier(num_bits, prg, pre_info.bits_t_pos[j].K, bits_mask_x[j], mackey_out, proof.delta_andgates[j], vproof_andgates, volepool_binary);

        // flip the sign bit, and the mackey should be changed
		mackey_out = mackey_out ^ Delta_binary;

        // compute open_c = out XOR r
        block open_mackey_c = mackey_out ^ pre_info.r_bool.K[j];
        if(proof.open_c[j]){
            open_mackey_c = open_mackey_c ^ Delta_binary;
            if(!cmpBlock(&open_mackey_c, &proof.open_mactag_c[j], 1)){
                throw std::runtime_error("VOLE checks for open_c fail!");
            }
        }
    }

    // Dealing with the big field
    NTL::ZZ_p::init(p_big);
    // compute the sign bit over q_i
    // first of all, compute temp_value = open_c - r_arith
    vector<ZZ_p> temp_mackey(length), mackey_sign_bit(length);
    for(int j = 0; j < length; ++j){
        temp_mackey[j] = -pre_info.r_arith_big.K[j];
        if(proof.open_c[j]){
            add(temp_mackey[j], temp_mackey[j], Delta_big);
        }
    }
    // secondly, compute sign_bit = temp_value * s
    ZZ_p tmp_ZZp;
    for(int j = 0; j < length; ++j){
        mul(tmp_ZZp, proof.delta_mult_big[j], Delta_big);
        add(mackey_sign_bit[j], tmp_ZZp, volepool_big.K[volepool_big.ptrV + j]);
    }
    volepool_big.ptrV += length;
    ZZ_p vproof_mult_big = volezk_mult_verifier(p_big, temp_mackey.data(), &pre_info.s_big.K[0], mackey_sign_bit.data(), Delta_big, length);

    // compute h
    // firstly, compute scaled_sign = sign_bit * p0
    vector<ZZ_p> mackey_scaled_sign(length);

    for(int j = 0; j < length; ++j){
        mul(mackey_scaled_sign[j], mackey_sign_bit[j], p_small.p);
    }
    // secondly, compute scaled_sign = scaled_sign + value_mask_x
    for(int j = 0; j < length; ++j){
        mul(tmp_ZZp, value_mask_x[j], Delta_big);
        add(mackey_scaled_sign[j], mackey_scaled_sign[j], tmp_ZZp);
    }

    // finally, compute h = mask_x[i] - scaled_sign
    ZZ_p mackey_h;
    for(int j = 0; j < length; ++j){
        sub(mackey_h, mackey_mask_x_big[j], mackey_scaled_sign[j]);

        if(mackey_h != proof.open_mactag_h_big[j]){
            throw std::runtime_error("VOLE checks for h (over big-prime field) fail!");
        }
    }

    // check the vole-based multiplication
    block temp_block;
    gfmul(proof.proof_andgates[1], Delta_binary, &temp_block);
    temp_block = temp_block ^ proof.proof_andgates[0];
    if(!cmpBlock(&temp_block, &vproof_andgates, 1)) return false;

    if(proof.proof_mult_big[0] + proof.proof_mult_big[1] * Delta_big != vproof_mult_big)
        return false;

    return true;
}

// test
static void sample_authed_vec_small(
    SmallField& field,
    int length,
    const Fp& Delta,
    std::vector<uint64_t>& x,            
    std::vector<Fp>& tag_x,              // prover: tag
    std::vector<Fp>& key_x               // verifier: key
){
    field.ctx_p.restore();
    field.ctx_pe.restore();

    x.resize(length);
    tag_x.resize(length);
    key_x.resize(length);

    for(int i=0;i<length;i++){
        // x in F_p as uint64
        x[i] = NTL::RandomBnd(field.p);       // 保证 < p

        key_x[i] = NTL::random_zz_pE();       // 随机 key
        Fp dx;
        mul(dx, to_zz_pE(x[i]), Delta);       // Δ * x
        sub(tag_x[i], key_x[i], dx);          // tag = key - Δx
    }
}

void test_volezk_mod_end_to_end_once(){
    // ---------- 1) pick paramter ----------
    vector<uint64_t> primes = {281474976546817ULL, 281474975563777ULL, 281474975662081ULL, 281474976317441ULL};
    vector<int> ext_deg = {3, 3, 3, 3};

    vector<SmallField> p_small(primes.size());
    for (int i = 0; i < primes.size(); ++i) {
        p_small[i].p = primes[i];
        p_small[i].r = ext_deg[i];
       
        // build contexts for zz_pE
        NTL::zz_p::init(p_small[i].p);
        p_small[i].ctx_p.save();
        NTL::zz_pX P;
        NTL::BuildIrred(P, p_small[i].r);
        p_small[i].irred_poly = P;
        NTL::zz_pE::init(P);
        p_small[i].ctx_pe.save();
    }
    
    NTL::ZZ p_big = NTL::RandomPrime_ZZ(150);
    NTL::ZZ_p::init(p_big);

    int length = 8192;
    int num_small_fields = p_small.size();

    // ---------- 2) Sample Delta ----------
    std::vector<Fp> Delta(num_small_fields);
    for(int i=0;i<num_small_fields;i++){
        p_small[i].ctx_p.restore();
        p_small[i].ctx_pe.restore();
        Delta[i] = NTL::random_zz_pE();
    }

    NTL::ZZ_p Delta_big;
    {
        NTL::ZZ_p::init(p_big);
        Delta_big = NTL::random_ZZ_p();
    }

    block Delta_binary;
    {
        PRG prg;
        prg.random_block(&Delta_binary, 1);
    }

    // ---------- 3) pre_info（TTP） ----------
    Mod_pre_data pre_info = ttp_init_mod_pre_data(p_small, p_big, Delta, Delta_big, Delta_binary, length);

    Mod_pre_data_simple pre_info_simple = ttp_init_mod_pre_data_simple(p_small[0], p_big, Delta[0], Delta_big, Delta_binary, length);
    // ---------- 4) VOLE pools ----------

    std::vector<VolePoolBase> volepool_base(num_small_fields);
    for(int i=0;i<num_small_fields;i++){
        p_small[i].ctx_p.restore();
        p_small[i].ctx_pe.restore();
        volepool_base[i] = random_vole_base(10*length, Delta[i]);
    }

    int field_bits = int(std::log2((double)p_small[0].p)) + 1;
    int num_bits = field_bits + 1;
    long binary_needed = (long)length * (num_bits - 2) + 100;

    VolePoolBinary volepool_binary;
    {
        block seed = zero_block; 
        volepool_binary = random_vole_binary(binary_needed, Delta_binary, seed);
    }

    VolePoolZZp volepool_big;
    {
        volepool_big = random_vole_ZZp(5*length, Delta_big);
    }

    // ---------- 5) Generate the witness ----------
    // x: [0..num_small_fields-1]，where x[0] over the master field
    vector<std::vector<uint64_t>> x(num_small_fields);
    vector<Fp*> tag_x(num_small_fields);
    vector<Fp*> key_x(num_small_fields);
    vector<Fp> tag_x0, key_x0;

    // master field
    sample_authed_vec_small(p_small[0], length, Delta[0], x[0], tag_x0, key_x0);
    tag_x[0] = tag_x0.data();
    key_x[0] = key_x0.data();

    // other small fields
    for(int i=1;i<num_small_fields;i++){
        p_small[i].ctx_p.restore();
        p_small[i].ctx_pe.restore();

        x[i].resize(length);
        tag_x[i] = new Fp[length];
        key_x[i] = new Fp[length];

        for(int j=0;j<length;j++){
            x[i][j] = x[0][j] % p_small[i].p;
            key_x[i][j] = NTL::random_zz_pE();

            Fp dx;
            mul(dx, to_zz_pE(x[i][j]), Delta[i]);
            sub(tag_x[i][j], key_x[i][j], dx);
        }
    }

    // big field MAC
    ZZ_p * tag_x_big = new ZZ_p[length];
    ZZ_p * key_x_big = new ZZ_p[length];
    {
        NTL::ZZ_p::init(p_big);
        for(int j=0;j<length;j++){
            key_x_big[j] = NTL::random_ZZ_p();
            NTL::ZZ_p x0 = NTL::to_ZZ_p((long)x[0][j]);
            tag_x_big[j] = key_x_big[j] - Delta_big * x0;
        }
    }

    // ---------- 6) generate seed ----------
    std::vector<unsigned char> prg_seed(16);
    for(size_t i=0;i<prg_seed.size();i++) prg_seed[i] = (unsigned char)NTL::RandomBnd(256);

    // ---------- 7) run prover ----------
    time_mark(prover_t0);
    // MOD_proof proof = volezk_mod_prover(
    //     p_small, p_big,
    //     x, tag_x, tag_x_big,
    //     prg_seed, pre_info,
    //     volepool_base, volepool_binary, volepool_big,
    //     length
    // );

    MOD_proof_simple proof0 = volezk_mod_prover_simple(
        p_small[0], p_big, 
        x[0], tag_x0.data(), tag_x_big,
        prg_seed, pre_info_simple,
        volepool_binary, volepool_big,
        length
    );
    time_mark(prover_t1);
    cout << "prover time: " << time_diff(prover_t0, prover_t1) << "s\n";

    // ---------- 8) run verifier ----------
    time_mark(verifier_t0);
    // MOD_vproof vproof = volezk_mod_verifier(
    //     p_small, p_big, Delta, Delta_big, Delta_binary,
    //     key_x, key_x_big,
    //     proof, prg_seed, pre_info,
    //     volepool_base, volepool_binary, volepool_big,
    //     length
    // );

    auto vproof = volezk_mod_verifier_simple(
        p_small[0], p_big, Delta[0], Delta_big, Delta_binary,
        key_x0.data(), key_x_big,
        proof0, prg_seed, pre_info_simple,
        volepool_binary, volepool_big,
        length
    );
    time_mark(verifier_t1);
    cout << "verifier time: " << time_diff(verifier_t0, verifier_t1) << "s\n";

    if(vproof) std::cout << "[PASS] end-to-end once\n";
    else cout << "[FAIL] end-to-end once\n";
}
