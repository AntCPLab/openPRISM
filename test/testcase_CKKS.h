#pragma once

#include "piop/fhe_piop.h"
#include <fstream>        
#include <sstream> 
#include <iomanip>

using namespace std;
using namespace emp;
using namespace NTL;
using namespace seal;


void Ciphertext_Mult_Test(){
    // set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 8192;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48,48,48,48}));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 4;
    //int NumFields = 8;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[4] = {3, 3, 3, 3}; 

    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;


    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    cout << "Number of slots: " << slot_count << endl;
    
    // generate a input vector for plaintext
    vector<double> input_x, input_y;
    input_x.reserve(slot_count);
    input_y.reserve(slot_count);
    double curr_point_x = 1.0;
    double curr_point_y = 2.0;
    double step_size = 1.0;
    for (size_t i = 0; i < slot_count; i++)
    {
        input_x.push_back(curr_point_x);
        input_y.push_back(curr_point_y);
        curr_point_x += step_size;
        curr_point_y += step_size;
    }
    double scale = pow(2.0, 35);
    Plaintext x_plain, y_plain;
    encoder.encode(input_x, scale, x_plain);
    encoder.encode(input_y, scale, y_plain);

    int num_test = 1;
    vector<Ciphertext> x_encrypted, y_encrypted, z_encrypted, z_relin;
    x_encrypted.resize(num_test);
    y_encrypted.resize(num_test);
    z_encrypted.resize(num_test);
    z_relin.resize(num_test);
    
    for(int i = 0; i < num_test; ++i){
        encryptor.encrypt(x_plain, x_encrypted[i]);
        encryptor.encrypt(y_plain, y_encrypted[i]);
    }
    auto rlk = relin_keys.key(2);
    
    
    auto cipher_start = clock_start();

    for(int i = 0; i < num_test; ++i){
        // perform ciphertext multiplications z = x*y
        evaluator.multiply(x_encrypted[i], y_encrypted[i], z_encrypted[i]);
        
        // perform relinearize operation on z
        evaluator.relinearize(z_encrypted[i], relin_keys, z_relin[i]);
    }

    double seal_time = time_from(cipher_start);
    cout << "seal time: " << seal_time/(1000.0*num_test) << " ms\n";

    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);

    vector<int> mfpcs_count(NumFields+1, 0);

    for(int i = 0; i < num_test; ++i){
        // get ciphertext values of x_encrypted, y_encrypted
        auto x0_ntt = x_encrypted[i].data(0);
        auto x1_ntt = x_encrypted[i].data(1);
        auto y0_ntt = y_encrypted[i].data(0);
        auto y1_ntt = y_encrypted[i].data(1);

        vector<vector<Bp>> x0, x1, y0, y1, d0, d1, d2, z0, z1;
        piop.process_input(NumFields - 1, x0_ntt, x0);
        piop.process_input(NumFields - 1, x1_ntt, x1);
        piop.process_input(NumFields - 1, y0_ntt, y0);
        piop.process_input(NumFields - 1, y1_ntt, y1);

        // "ckks.multiply"
        piop.ciphertext_mult(NumFields - 1, x0, x1, y0, y1, d0, d1, d2);

        // "ckks.relin"
        piop.CKKS_relin(NumFields - 1, d0, d1, d2, z0, z1, context, parms, rlk);

        // prove NTT relation
        piop.NTT_proof();

        // the following codes are for debug
        auto seal_results0 = z_relin[i].data(0);
        auto seal_results1 = z_relin[i].data(1);
        if(!piop.check_computed_results(NumFields-1, seal_results0, z0)){
            cout << "z0 is not correctly computed!\n";
        }
        if(!piop.check_computed_results(NumFields-1, seal_results1, z1)){
            cout << "z1 is not correctly computed!\n";
        }

        for(int j = 0; j < NumFields - 1; ++j){
            piop.num_polys_to_be_committed[j + 1] += 2;// z0, z1(output)
        }


        if(i == 0){
            for(int j = 0; j < piop.mfpcs_info.size(); ++j){
                int num_fields = piop.mfpcs_info[j].size();
                mfpcs_count[num_fields]++;
            }
        }
        
    }

    cout << "preprocessing time: " << piop.prep_time/num_test << " s\n";
    cout << "prover time: " << piop.prover_time/num_test << " s\n";
    cout << "verifier time: " << piop.verifier_time/num_test << " s\n";
    cout << "proof size: " << piop.proofs_bytes/1024.0/num_test << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << total_num_poly_pre/num_test << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << total_num_poly/num_test << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << mfpcs_count[j] << endl;
        }
    }
}


// ciphertext multiplication followed with noise-flooding
void CM_then_NF_Test(){
    // set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 8192;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, {48,48,48}));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 3;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[3] = {3, 3, 3}; 

    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;


    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    cout << "Number of slots: " << slot_count << endl;
    
    // generate a input vector for plaintext
    vector<double> input_x, input_y;
    input_x.reserve(slot_count);
    input_y.reserve(slot_count);
    double curr_point_x = 1.0;
    double curr_point_y = 2.0;
    double step_size = 1.0;
    for (size_t i = 0; i < slot_count; i++)
    {
        input_x.push_back(curr_point_x);
        input_y.push_back(curr_point_y);
        curr_point_x += step_size;
        curr_point_y += step_size;
    }
    vector<double> input_0(slot_count);
    double scale = pow(2.0, 35);
    double scale2 = scale * scale;
    Plaintext x_plain, y_plain, plain_0;
    encoder.encode(input_x, scale, x_plain);
    encoder.encode(input_y, scale, y_plain);
    encoder.encode(input_0, scale2, plain_0);

    Ciphertext x_encrypted, y_encrypted, z_encrypted, z_relin;
    vector<Ciphertext> encrypted_0(128);
    
    encryptor.encrypt(x_plain, x_encrypted);
    encryptor.encrypt(y_plain, y_encrypted);
    for(int i = 0; i < 128; ++i)
        encryptor.encrypt(plain_0, encrypted_0[i]);
    
    auto rlk = relin_keys.key(2);

    
    // perform ciphertext multiplications z = x*y
    evaluator.multiply(x_encrypted, y_encrypted, z_encrypted);
    
    // perform relinearize operation on z
    evaluator.relinearize(z_encrypted, relin_keys, z_relin);
    
    // perform mod-switch operation on z
    evaluator.rescale_to_next_inplace(z_relin);

    for(int i = 0; i < 128; ++i)
        evaluator.rescale_to_next_inplace(encrypted_0[i]);
    
    PRG prg;
    bool * coef = new bool[128];
    prg.random_bool(coef, 128);

    for(int i = 0; i < 128; ++i){
        if(coef[i] = 0) evaluator.add_inplace(z_relin, encrypted_0[i]);
    }
    


    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);

    vector<int> mfpcs_count(NumFields+1, 0);

   
    // get ciphertext values of x_encrypted, y_encrypted
    auto x0_ntt = x_encrypted.data(0);
    auto x1_ntt = x_encrypted.data(1);
    auto y0_ntt = y_encrypted.data(0);
    auto y1_ntt = y_encrypted.data(1);

    

    vector<vector<Bp>> x0, x1, y0, y1, d0, d1, d2, z0, z1, z_out0, z_out1;
    piop.process_input(NumFields - 1, x0_ntt, x0);
    piop.process_input(NumFields - 1, x1_ntt, x1);
    piop.process_input(NumFields - 1, y0_ntt, y0);
    piop.process_input(NumFields - 1, y1_ntt, y1);

    vector<vector<Bp>> zero0[128], zero1[128];
    for(int i = 0; i < 128; ++i){
        auto zero0_ntt = encrypted_0[i].data(0);
        auto zero1_ntt = encrypted_0[i].data(1);
        piop.process_input(NumFields - 2, zero0_ntt, zero0[i]);
        piop.process_input(NumFields - 2, zero1_ntt, zero1[i]);
    }
    

    // "ckks.multiply"
    piop.ciphertext_mult(NumFields - 1, x0, x1, y0, y1, d0, d1, d2);

    // "ckks.relin"
    piop.CKKS_relin(NumFields - 1, d0, d1, d2, z0, z1, context, parms, rlk);

    // "ckks.rescale"
    vector<int> modswitchfield(NumFields-1);
    for(int i = 0; i < NumFields-1; ++i) modswitchfield[i] = i+1;
    piop.CKKS_MS(modswitchfield, NumFields - 1, z0, z1, z_out0, z_out1, context, parms);

    for(int i = 0; i < 128; ++i){
        if(coef[i] = 0) piop.ciphertext_add_inline(NumFields - 2, z_out0, z_out1, zero0[i], zero1[i]);
    }
    
    // prove NTT relation
    piop.NTT_proof();

    // the following codes are for debug
    auto seal_results0 = z_relin.data(0);
    auto seal_results1 = z_relin.data(1);
    if(!piop.check_computed_results(NumFields-2, seal_results0, z_out0)){
        cout << "z0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-2, seal_results1, z_out1)){
        cout << "z1 is not correctly computed!\n";
    }

    for(int j = 0; j < NumFields - 1; ++j){
        piop.num_polys_to_be_committed[j + 1] += 2;// z_out0, z_out0(output)
    }


    
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        mfpcs_count[num_fields]++;
    }
        
        
    

    cout << "preprocessing time: " << piop.prep_time << " s\n";
    cout << "prover time: " << piop.prover_time << " s\n";
    cout << "verifier time: " << piop.verifier_time << " s\n";
    cout << "proof size: " << piop.proofs_bytes/1024.0 << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << total_num_poly_pre << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << total_num_poly << endl;
    cout << "Total #PCS (only evaluation) needs to be invoked in online phase (for noise-flooding): " << 128 << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << mfpcs_count[j] << endl;
        }
    }
}



void Ciphertext_MatrixVectorMult_Test(){
    // set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 8192;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48, 48, 48, 48}));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 4;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[4] = {3, 3, 3, 3}; 

    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;

    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    GaloisKeys gal_keys;
    keygen.create_galois_keys(gal_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    
    // generate a input vector for plaintext
    vector<double> input_x, input_y;
    input_x.reserve(slot_count);
    input_y.reserve(slot_count);
    double curr_point_x = 1.0;
    double curr_point_y = 2.0;
    double step_size = 1.0;
    for (size_t i = 0; i < slot_count; i++)
    {
        input_x.push_back(curr_point_x);
        input_y.push_back(curr_point_y);
        curr_point_x += step_size;
        curr_point_y += step_size;
    }
    double scale = pow(2.0, 44);
    
    int dimension = 8;
    int num = slot_count/dimension;
    vector<Plaintext> matrix_plain(dimension);
    vector<Ciphertext> matrix_encrypted(dimension);
    Plaintext vector_plain;
    Ciphertext vector_encrypted;
    for(int i = 0; i < dimension; ++i){
        encoder.encode(input_x, scale, matrix_plain[i]);
        encryptor.encrypt(matrix_plain[i], matrix_encrypted[i]);
    }
    encoder.encode(input_y, scale, vector_plain);
    encryptor.encrypt(vector_plain, vector_encrypted);

    // get input for zk
    vector<Ciphertext> matrix_encrypted_original = matrix_encrypted;
    Ciphertext vector_encrypted_original =  vector_encrypted;
    auto vec_coe0 = vector_encrypted_original.data(0);
    auto vec_coe1 = vector_encrypted_original.data(1);
    vector<uint64_t*> mat_coe0(dimension), mat_coe1(dimension);
    for(int i = 0; i < dimension; ++i){
        mat_coe0[i] = matrix_encrypted_original[i].data(0);
        mat_coe1[i] = matrix_encrypted_original[i].data(1);
    }

    Ciphertext ans_encrypted;
    auto seal_start = clock_start();
    evaluator.multiply_inplace(matrix_encrypted[0], vector_encrypted);
    evaluator.relinearize(matrix_encrypted[0], relin_keys, ans_encrypted);
    for(int i = 1; i < dimension; ++i){
        evaluator.rotate_vector_inplace(vector_encrypted, num, gal_keys);
        evaluator.multiply_inplace(matrix_encrypted[i], vector_encrypted);
        evaluator.relinearize_inplace(matrix_encrypted[i], relin_keys);
        evaluator.add_inplace(ans_encrypted, matrix_encrypted[i]);
    }
    
    double seal_time = time_from(seal_start);
    cout << "seal time: " << seal_time/(1000.0) << " ms\n";

    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);

    // get input
    vector<vector<Bp>> mat0[dimension], mat1[dimension], vec0, vec1;
    piop.process_input(NumFields - 1, vec_coe0, vec0);
    piop.process_input(NumFields - 1, vec_coe1, vec1);
    for(int i = 0; i < dimension; ++i){
        piop.process_input(NumFields - 1, mat_coe0[i], mat0[i]);
        piop.process_input(NumFields - 1, mat_coe1[i], mat1[i]);
    }
    auto rlk = relin_keys.key(2);

    vector<vector<Bp>> z0, z1;
    for(int i = 0; i < dimension; ++i){
        // "ckks.rotate"
        if(i != 0){
            piop.CKKS_rotate(NumFields-1, vec0, vec1, vec0, vec1, num, context, parms, gal_keys);
        }

        // "ckks.mult"
        vector<vector<Bp>> d0, d1, d2;
        piop.ciphertext_mult(NumFields - 1, mat0[i], mat1[i], vec0, vec1, d0, d1, d2);

        // "ckks.relin"
        if(i == 0){
            piop.CKKS_relin(NumFields-1, d0, d1, d2, z0, z1, context, parms, rlk);
        }
        else{
            vector<vector<Bp>> tmp0, tmp1;
            piop.CKKS_relin(NumFields-1, d0, d1, d2, tmp0, tmp1, context, parms, rlk);

            piop.ciphertext_add_inline(NumFields-1, z0, z1, tmp0, tmp1);
            for(int j = 0; j < NumFields-1; ++j){
                piop.num_polys_to_be_committed[j+1] += 2;//tmp0, tmp1
            }
        }
    }

    piop.NTT_proof();

    for(int j = 0; j < NumFields-1; ++j){
        piop.num_polys_to_be_committed[j+1] += 2;//z0, z1(output)
    }


    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-1, ans_encrypted.data(0), z0)){
        cout << "z0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-1, ans_encrypted.data(1), z1)){
        cout << "z1 is not correctly computed!\n";
    }

    vector<int> mfpcs_count(NumFields+1, 0);
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        mfpcs_count[num_fields]++;
        // for(int k = 0; k < num_fields; ++k){
        //     cout << piop.mfpcs_info[j][k] << " ";
        // }
        // cout << endl;
    }

    cout << "preprocessing time: " << piop.prep_time << " s\n";
    cout << "prover time: " << piop.prover_time << " s\n";
    cout << "verifier time: " << piop.verifier_time << " s\n";
    cout << "proof size: " << piop.proofs_bytes/1024.0 << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << 1.0*total_num_poly_pre << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << 1.0*total_num_poly << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << 1.0*mfpcs_count[j] << endl;
        }
    }
}


void Basic_NN_Layers_Test(int NumInputs = 5){
    // set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 4096;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 36, 36, 36 }));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();
    double scale = pow(2.0, 11);

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 3;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[3] = {4,4,4}; 

    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;

    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    cout << "Number of slots: " << slot_count << endl;
    
    // generate input vectors for plaintext
    vector<vector<double>> inputs;
    double curr_point = 1.0;
    vector<double> all_one;
    all_one.reserve(slot_count);
    for(int i = 0; i < slot_count; ++i){
        all_one.push_back(curr_point);
    }
    for(int i = 0; i < NumInputs; ++i){
        inputs.push_back(all_one);
    }
    vector<Plaintext> inputs_plain;
    vector<Ciphertext> inputs_encrypted;
    inputs_plain.resize(NumInputs);
    inputs_encrypted.resize(NumInputs);
    for(int i = 0; i < NumInputs; ++i){
        encoder.encode(inputs[i], scale, inputs_plain[i]);
        encryptor.encrypt(inputs_plain[i], inputs_encrypted[i]);
    }
    // generate some coeffcients for input layers
    vector<vector<double>> input_scalars;
    vector<double> input_shift;
    input_shift.reserve(slot_count);
    curr_point = 0.1;
    for (size_t i = 0; i < slot_count; i++)
    {
        all_one[i] = 0.1;
        input_shift.push_back(1.0 - 0.1*NumInputs);
    }
    
    for(int i = 0; i < NumInputs; ++i)
        input_scalars.push_back(all_one);
    
    vector<Plaintext> input_scalars_plain;
    input_scalars_plain.resize(NumInputs);
    Plaintext input_shift_plain;
    
    for(int i = 0; i < NumInputs; ++i){
        encoder.encode(input_scalars[i], scale, input_scalars_plain[i]);
    }
    encoder.encode(input_shift, scale*scale, input_shift_plain);

    // output of first layer (input layer)
    vector<Ciphertext> output_firstlayer;
    output_firstlayer.resize(3);

    
    auto cipher_start = clock_start();
    for(int i = 0; i < 3; ++i){
        vector<Ciphertext> temp_cipher;
        temp_cipher.resize(NumInputs);
        for(int j = 0; j < NumInputs; ++j){
            evaluator.multiply_plain(inputs_encrypted[j], input_scalars_plain[j], temp_cipher[j]);
        }
        evaluator.add(temp_cipher[0], temp_cipher[1], output_firstlayer[i]);
        for(int j = 2; j < NumInputs; ++j){
            evaluator.add_inplace(output_firstlayer[i], temp_cipher[j]);
        }
        evaluator.add_plain_inplace(output_firstlayer[i], input_shift_plain);
    }

    for(int i = 0; i < 3; ++i){
        evaluator.square_inplace(output_firstlayer[i]);
        evaluator.relinearize_inplace(output_firstlayer[i], relin_keys);
        evaluator.rescale_to_next_inplace(output_firstlayer[i]);
    }

    double seal_time = time_from(cipher_start);

    // generate the coefficients for the second layer
    double scale2 = scale*scale*scale*scale/PrimeFields[NumFields-1];
    for (size_t i = 0; i < slot_count; i++)
    {
        input_shift[i] = 1.0 - 0.1*3;
    }
    vector<Plaintext> second_scalars_plain;
    second_scalars_plain.resize(3);
    Plaintext second_shift_plain;
    auto paraid = output_firstlayer[0].parms_id();
    for(int i = 0; i < 3; ++i){
        encoder.encode(input_scalars[i], paraid, scale2, second_scalars_plain[i]);
    }

    encoder.encode(input_shift, paraid, scale2*scale2, second_shift_plain);

    // output of the second layer
    Ciphertext output_secondlayer;

    cipher_start = clock_start();
    vector<Ciphertext> temp_cipher;
    temp_cipher.resize(3);
    for(int i = 0; i < 3; ++i){
        evaluator.multiply_plain(output_firstlayer[i], second_scalars_plain[i], temp_cipher[i]);
    }
    evaluator.add(temp_cipher[0], temp_cipher[1], output_secondlayer);
    evaluator.add_inplace(output_secondlayer, temp_cipher[2]);
    evaluator.add_plain_inplace(output_secondlayer, second_shift_plain);
    evaluator.square_inplace(output_secondlayer);
    evaluator.relinearize_inplace(output_secondlayer, relin_keys);
    seal_time += time_from(cipher_start);
    cout << "seal time: " << seal_time/1000.0 << " ms\n";

    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);
    // get values of ciphertexts/plaintexts
    vector<uint64_t*> input_a_data, input_cipher0_data, input_cipher1_data, second_a_data;
    input_a_data.resize(NumInputs);
    input_cipher0_data.resize(NumInputs);
    input_cipher1_data.resize(NumInputs);
    for(int i = 0; i < NumInputs; ++i){
        input_a_data[i] = input_scalars_plain[i].data();
        input_cipher0_data[i] = inputs_encrypted[i].data(0);
        input_cipher1_data[i] = inputs_encrypted[i].data(1);
    }
    auto input_b_data = input_shift_plain.data();
    second_a_data.resize(3);
    for(int i = 0; i < 3; ++i){
        second_a_data[i] = second_scalars_plain[i].data();
    }
    auto second_b_data = second_shift_plain.data();

    // get input
    vector<vector<Bp>> input_cipher0[NumInputs], input_cipher1[NumInputs], input_a[NumInputs];
    vector<vector<Bp>> input_b, second_a[3], second_b;
    for(int i = 0; i < NumInputs; ++i){
        piop.process_input(NumFields-1, input_cipher0_data[i], input_cipher0[i]);
        piop.process_input(NumFields-1, input_cipher1_data[i], input_cipher1[i]);
        piop.process_input(NumFields-1, input_a_data[i], input_a[i]);
    }
    piop.process_input(NumFields-1, input_b_data, input_b);
    piop.process_input(NumFields-2, second_b_data, second_b);
    for(int i = 0; i < 3; i++) piop.process_input(NumFields-2, second_a_data[i], second_a[i]);

    // prove the first layer
    vector<vector<Bp>> temp_cipher0[NumInputs], temp_cipher1[NumInputs], output_first0[3], output_first1[3];
    for(int i = 0; i < 3; ++i){
        for(int j = 0; j < NumInputs; ++j){
            piop.ciphertext_mult_with_plain(NumFields-1, input_cipher0[j], input_cipher1[j], input_a[j], temp_cipher0[j], temp_cipher1[j]);
        } 
        piop.ciphertext_add(NumFields-1, temp_cipher0[0], temp_cipher1[0], temp_cipher0[1], temp_cipher1[1], output_first0[i], output_first1[i]);
        
        for(int j = 2; j < NumInputs; ++j){
            piop.ciphertext_add_inline(NumFields-1, output_first0[i], output_first1[i], temp_cipher0[j], temp_cipher1[j]);
        }
        piop.CKKS_add_plain_inline(NumFields-1, output_first0[i], output_first1[i], input_b);
    }
    for(int j = 0; j < NumFields-1; ++j){
        piop.num_polys_to_be_committed[j+1] += 2 * NumInputs + 1; // temp_cipher0, temp_cipher1, input_b
    }

    vector<int> modswitchfield(NumFields-1);
    for(int i = 0; i < NumFields-1; ++i) modswitchfield[i] = i+1;
    auto rlk = relin_keys.key(2);
    
    for(int i = 0; i < 3; ++i){
        vector<vector<Bp>> d0, d1, d2, z0, z1;
        // prove "ckks.square"
        piop.ciphertext_mult(NumFields-1, output_first0[i], output_first1[i], output_first0[i], output_first1[i], d0, d1, d2);
        for(int j = 0; j < NumFields-1; ++j){
            piop.num_polys_to_be_committed[j+1] -= 2;// output_first0[i], output_first1[i] are calculated for twice in ciphertext_mult
        }

        // prove "ckks.relin"
        piop.CKKS_relin(NumFields-1, d0, d1, d2, z0, z1, context, parms, rlk);

        // prove "ckks.ms"
        piop.CKKS_MS(modswitchfield, NumFields-1, z0, z1, output_first0[i], output_first1[i], context, parms);
    }

    // prove the second layer
    vector<vector<Bp>> output_second0, output_second1;
    for(int i = 0; i < 3; ++i){
        piop.ciphertext_mult_with_plain(NumFields-2, output_first0[i], output_first1[i], second_a[i], temp_cipher0[i], temp_cipher1[i]);
    }
    piop.ciphertext_add(NumFields-2, temp_cipher0[0], temp_cipher1[0], temp_cipher0[1], temp_cipher1[1], output_second0, output_second1);
    piop.ciphertext_add_inline(NumFields-2, output_second0, output_second1, temp_cipher0[2], temp_cipher1[2]);
    piop.CKKS_add_plain_inline(NumFields-2, output_second0, output_second1, second_b);

    // prove "ckks.square"
    vector<vector<Bp>> d0, d1, d2, z0, z1;
    piop.ciphertext_mult(NumFields-2, output_second0, output_second1, output_second0, output_second1, d0, d1, d2);
    for(int j = 0; j < NumFields-2; ++j){
        piop.num_polys_to_be_committed[j+1] -= 2;// output_second0, output_second1 are calculated for twice in ciphertext_mult
    }

    // prove "ckks.relin"
    piop.CKKS_relin(NumFields-2, d0, d1, d2, z0, z1, context, parms, rlk);

    piop.NTT_proof();

    for(int j = 0; j < NumFields-2; ++j){
        piop.num_polys_to_be_committed[j+1] += 2;//z0, z1(output)
    }

    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-2, output_secondlayer.data(0), z0)){
        cout << "z0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-2, output_secondlayer.data(1), z1)){
        cout << "z1 is not correctly computed!\n";
    }

    vector<int> mfpcs_count(NumFields+1, 0);
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        mfpcs_count[num_fields]++;
    }

    cout << "preprocessing time : " << piop.prep_time << " s\n";
    cout << "prover time : " << piop.prover_time << " s\n";
    cout << "verifier time : " << piop.verifier_time << " s\n";
    cout << "proof size : " << piop.proofs_bytes/1024.0 << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << 1.0*total_num_poly_pre << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << 1.0*total_num_poly << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << 1.0*mfpcs_count[j] << endl;
        }
    }
}



/**********************************************************************

    Implementation of Logistic Regression Approximation (LRA) 

***********************************************************************/

template<typename T>
void print_vector(vector<T> vec, size_t print_size, int precision){
	/*
	Save the formatting information for std::cout.
	*/
	ios old_fmt(nullptr);
	old_fmt.copyfmt(cout);
	size_t slot_count = vec.size();
	cout << fixed << setprecision(precision) << endl;
	if (slot_count <= 2 * print_size)
	{
		cout << "    [";
		for (size_t i = 0; i < slot_count; i++)
		{
			cout << " " << vec[i] << ((i != slot_count - 1) ? "," : " ]\n");
		}
	}
	else
	{
		vec.resize(max(vec.size(), 2 * print_size));
		cout << "    [";
		for (size_t i = 0; i < print_size; i++)
		{
			cout << " " << vec[i] << ",";
		}
		if (vec.size() > 2 * print_size)
		{
			cout << " ...,";
		}
		for (size_t i = slot_count - print_size; i < slot_count; i++)
		{
			cout << " " << vec[i] << ((i != slot_count - 1) ? "," : " ]\n");
		}
	}
	cout << endl;
	/*
	Restore the old std::cout formatting.
	*/
	cout.copyfmt(old_fmt);
}

template <class Type>
Type string2Num(const string str) {
	istringstream iss(str);
	Type num;
	iss >> num;
	return num;
}

void generateConstMatrix(CKKSEncoder & encoder, Plaintext & ret, int slot_count, int featureNum, double scale, double val) {
	vector<double> v;
	v.reserve(slot_count);
	for (int i = 0; i < slot_count; i++)
	{
		if (i%featureNum == 0) {
			v.push_back(val);
		}
		else {
			v.push_back(0);
		}
	}
	encoder.encode(v, scale, ret);
}

void generateConstMatrix(CKKSEncoder & encoder, Plaintext & ret, parms_id_type paraid, int slot_count, int featureNum, double scale, double val){
	vector<double> v;
	v.reserve(slot_count);
	for (int i = 0; i < slot_count; i++)
	{
		if (i%featureNum == 0) {
			v.push_back(val);
		}
		else {
			v.push_back(0);
		}
	}
	encoder.encode(v, paraid, scale, ret);
}

void generateEncryptedBatch(ifstream& fin, CKKSEncoder& encoder, Encryptor& encryptor, double scale, double scale2, int featureNum, int batchSize,
	Ciphertext& encrypted_features, Ciphertext &encrypted_labels) {

	vector<double> features;
	features.reserve(featureNum*batchSize);
	vector<double> labels;
	labels.reserve(featureNum*batchSize);
	string value;
	for (int i = 0; i < batchSize; i++)
	{
		//first feature is const feature
		features.push_back(1);
		for (int j = 0; j < featureNum - 1; j++)
		{
			getline(fin, value, ',');
			features.push_back(string2Num<double>(value));
		}
		getline(fin, value, '\n');
		for (int j = 0; j < featureNum; j++)
		{
			labels.push_back(0 - string2Num<double>(value));
		}
	}
	Plaintext plain_features;
	encoder.encode(features, scale, plain_features);
	encryptor.encrypt(plain_features, encrypted_features);

	Plaintext plain_labels;
	encoder.encode(labels, scale2, plain_labels);
	encryptor.encrypt(plain_labels, encrypted_labels);
}

void lra_Test(const string filePath){
    //best feature number for packing:  2^n (including const feature)
	const int featureNum = 16;
	const double learnRate = 0.2;
	//const double momentum = 0.95;

    // set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 16384;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    //parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48, 48, 48, 48, 48, 48, 48, 48}));
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48, 48, 48, 48, 48, 48, 48, 48}));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 8;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[8] = {3,3,3,3, 3,3,3,3}; 
	
    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;


    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    GaloisKeys gal_keys;
    keygen.create_galois_keys(gal_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    cout << "Number of slots: " << slot_count << endl;

    int batchSize = slot_count / featureNum;
	double last_Coeff = 0 - learnRate / batchSize;
    vector<int> offsets;
	for (int offset = 0; offset < log2(featureNum + 1); offset++) {
		offsets.push_back(pow(2, offset));
		offsets.push_back(0 - pow(2, offset));
	}
	for (int offset = log2(featureNum + 1), i = 0; i < log2(batchSize); i++) {
		offsets.push_back(pow(2, offset + i));
	}

    //generate const matrix with first col is a const, and other cols are 0-cols.
	//currently we use the degree 3 simulation of sigmoid: 
	//	0.5 + 0.15012* z - 0.0015930078125*  z^3    
	Plaintext plain_half;
	Plaintext plain_one;
	Plaintext plain_one_coeff_1;
	Plaintext plain_one_coeff_3;
    double scale = pow(2.0, 48);
    double scale2 = scale*scale;
	Plaintext plain_last_Coeff;
	encoder.encode(last_Coeff, scale, plain_last_Coeff);
	auto pdata_last_coeff_data = plain_last_Coeff.data();

    vector<double> weights;
	weights.reserve(slot_count);
	for (int i = 0; i < slot_count; i++)
	{
		weights.push_back(0);
	}
	Plaintext plain_weights;
	encoder.encode(weights, scale2, plain_weights);
	Ciphertext encrypted_weights;
	//in case of model update, we need the initial weight be encrypted
	encryptor.encrypt(plain_weights, encrypted_weights);
    Ciphertext encrypted_weights_original = encrypted_weights;
    auto edata_weight0 = encrypted_weights_original.data(0);
    auto edata_weight1 = encrypted_weights_original.data(1);

    ifstream fin;
	fin.open(filePath, ios::in);
    if(!fin.is_open())
        cout << "Cannot open the file!\n";
	//omit the header line of csv file
	string value;
	getline(fin, value);

    /*	generate encrypted_features with scale:

                f00, f01,f02 ...f0n
                f10, f11, ...
                ...
                fm0, ...        fmn

        and encrypted negatelabels with scale2

                -L0, -L0,-L0 ...-L0
                -L1, -L1, ...
                ...
                -Lm, ...        -Lm

            m=batchSize, n=15
    */
    Ciphertext encrypted_features, encrypted_negatelabels;
    generateEncryptedBatch(fin, encoder, encryptor, scale, scale2, featureNum, batchSize, encrypted_features, encrypted_negatelabels); // encrypted_features, encrypted_negatelabels: depth 0
    Ciphertext encrypted_features_original = encrypted_features, encrypted_negatelabels_original = encrypted_negatelabels;  
    auto edata_features0 = encrypted_features_original.data(0);
    auto edata_features1 = encrypted_features_original.data(1);
    auto edata_negatelabels0 = encrypted_negatelabels_original.data(0);
    auto edata_negatelabels1 = encrypted_negatelabels_original.data(1);

	cout << "==========================Trainning============================" << endl;
	Plaintext plain_result;
	vector<double> result;
    auto seal_start = clock_start();
    // start training
    // currently only support 1-round training

	Ciphertext encrypted_z;
	evaluator.multiply(encrypted_weights, encrypted_features, encrypted_z); // encrypted_z: depth 0
	evaluator.relinearize_inplace(encrypted_z, relin_keys);

	/*sum rows to 1st col:
		z=
			∑wi*f0i, ...
			∑wi*f1i, ...
			...
			∑wi*fmi, ...
	*/
	for (int offset = 0; offset < log2(featureNum); offset++) {
		Ciphertext rotate;
		evaluator.rotate_vector(encrypted_z, pow(2, offset), gal_keys, rotate);
		evaluator.add_inplace(encrypted_z, rotate);
	}
	evaluator.rescale_to_next_inplace(encrypted_z);  // encrypted_z: depth 1

	
	
    double seal_time = time_from(seal_start); 

	/*generate
		-α/m  * coeff1* z0, 0, 0 ...0
		-α/m  * coeff1* z1, 0, 0 ...0
		...
		-α/m  * coeff1* zm, 0, 0 ...0
	*/
	generateConstMatrix(encoder, plain_one, encrypted_z.parms_id(), slot_count, featureNum, scale, 1); //used to generate z and z^2
	generateConstMatrix(encoder, plain_one_coeff_1, encrypted_z.parms_id(), slot_count, featureNum, scale, 0.15012*last_Coeff);  //used to generate − 0.15012* z
	generateConstMatrix(encoder, plain_one_coeff_3, encrypted_z.parms_id(), slot_count, featureNum, scale, -0.0015930078125*last_Coeff); //used to generate 0.0015930078125* z^3
    auto pdata_one_data = plain_one.data();
    auto pdata_one_coeff_1_data = plain_one_coeff_1.data();
    auto pdata_one_coeff_3_data = plain_one_coeff_3.data();

	seal_start = clock_start();
	Ciphertext encrypted_z_mul_coeff1;
	evaluator.multiply_plain(encrypted_z, plain_one_coeff_1, encrypted_z_mul_coeff1); // encrypted_z_mul_coeff1: depth 1
	evaluator.rescale_to_next_inplace(encrypted_z_mul_coeff1);  // encrypted_z_mul_coeff1: depth 2 

	/*generate
		-α/m  * coeff3* z0, 0, 0 ...0
		-α/m  * coeff3* z1, 0, 0 ...0
		...
		-α/m  * coeff3* zm, 0, 0 ...0
	*/
	Ciphertext encrypted_z_mul_coeff3;
	evaluator.multiply_plain(encrypted_z, plain_one_coeff_3, encrypted_z_mul_coeff3); // encrypted_z_mul_coeff3: depth 1
	evaluator.rescale_to_next_inplace(encrypted_z_mul_coeff3);  // encrypted_z_mul_coeff3: depth 2   


	/*generate
			z0, 0, 0 ...0
			z1, 0, 0 ...0
		...
			zm, 0, 0 ...0
	*/
	evaluator.multiply_plain_inplace(encrypted_z, plain_one);
	evaluator.rescale_to_next_inplace(encrypted_z);  // encrypted_z: depth 2


	/*do sigmoid:*/
	/*generate
		z0^2 ,...
		z1^2 ,...
		...
		zm^2 ,...
	*/
	Ciphertext encrypted_z2;
	evaluator.rescale_to_next(encrypted_z, encrypted_z2);   // encrypted_z2: depth 3
	evaluator.square_inplace(encrypted_z2);   
	evaluator.relinearize_inplace(encrypted_z2, relin_keys);

	/*generate
		-α/m  * coeff3* z0*z0^2 ,...
		-α/m  * coeff3* z1*z1^2 ,...
		...
		-α/m  * coeff3* zm*zm^2 ,...
	*/
	evaluator.mod_switch_to_inplace(encrypted_z_mul_coeff3, encrypted_z2.parms_id());   // encrypted_z_mul_coeff3: depth 3
	evaluator.rescale_to_next_inplace(encrypted_z_mul_coeff3);  // encrypted_z_mul_coeff3: depth 4
	evaluator.rescale_to_next_inplace(encrypted_z2);      // encrypted_z2: depth 4
	evaluator.multiply_inplace(encrypted_z_mul_coeff3, encrypted_z2); 
	evaluator.relinearize_inplace(encrypted_z_mul_coeff3, relin_keys);
	seal_time += time_from(seal_start);


	/*generate
		-α/m  * (0.5+coeff1* z0),...
		-α/m  * (0.5+coeff1* z1),...
		...
		-α/m  * (0.5+coeff1* zm),...
	*/

	generateConstMatrix(encoder, plain_half, encrypted_z_mul_coeff1.parms_id(),  slot_count, featureNum, encrypted_z_mul_coeff1.scale(), 0.5*last_Coeff); // plain_half: depth 2
	auto pdata_half_data = plain_half.data();

	/*generate
		-α/m  * (0.5+coeff1* z0+coeff3* z0*z0^2)...
		-α/m  * (0.5+coeff1* z1+coeff3* z1*z1^2)...
		...
		-α/m  * (0.5+coeff1* zm+coeff3* zm*zm^2)...
	*/
	seal_start = clock_start();
	evaluator.add_plain_inplace(encrypted_z_mul_coeff1, plain_half);
	evaluator.mod_switch_to_inplace(encrypted_z_mul_coeff1, encrypted_z_mul_coeff3.parms_id());// encrypted_z_mul_coeff1: depth 4
	encrypted_z_mul_coeff1.scale() = encrypted_z_mul_coeff3.scale();
	evaluator.add(encrypted_z_mul_coeff1, encrypted_z_mul_coeff3, encrypted_z); // encrypted_z: depth 4
	// end of sigmoid

	
	//copy 1st col to 2~16th cols
	for (int offset = 0; offset < log2(featureNum); offset++) {
		Ciphertext rotate;
		evaluator.rotate_vector(encrypted_z, 0 - pow(2, offset), gal_keys, rotate);
		evaluator.add_inplace(encrypted_z, rotate);
	}

	/*generate
		α/m  * y0,...
		α/m  * y1,...
		...
		α/m  * ym,...
	*/
	evaluator.multiply_plain_inplace(encrypted_negatelabels, plain_last_Coeff);
	evaluator.rescale_to_next_inplace(encrypted_negatelabels); // encrypted_negatelabels: depth 1

	/*generate
		-α/m  * (σ(z0)- y0),...
		-α/m  * (σ(z1)- y1),...
		...
		-α/m  * (σ(zm)- ym),...
	*/
	evaluator.mod_switch_to_inplace(encrypted_negatelabels, encrypted_z.parms_id());  // encrypted_negatelabels: depth 4
	encrypted_negatelabels.scale() = encrypted_z.scale();
	evaluator.add_inplace(encrypted_z, encrypted_negatelabels);

	/*generate
		-α/m  * (σ(z0)- y0)x0,...
		-α/m  * (σ(z1)- y1)x1,...
		...
		-α/m  * (σ(zm)- ym)x2,...
	*/
	evaluator.rescale_to_next_inplace(encrypted_z); // encrypted_z: depth 5
	evaluator.mod_switch_to_inplace(encrypted_features, encrypted_z.parms_id());  // encrypted_features: depth 5
    encrypted_features.scale() = encrypted_z.scale() = pow(2.0, 47);
	evaluator.multiply_inplace(encrypted_z, encrypted_features);
	evaluator.relinearize_inplace(encrypted_z, relin_keys);
	/*sum cols to rows: */
	for (int offset = log2(featureNum + 1), i = 0; i < log2(batchSize); i++) {
		Ciphertext rotate;
		evaluator.rotate_vector(encrypted_z, pow(2, offset + i), gal_keys, rotate);
		evaluator.add_inplace(encrypted_z, rotate);
	}


	/*now we got -gradient=
		-α/m  * ∑(σ(zi)- yi)xi,...
		-α/m  * ∑(σ(zi)- yi)xi,...
		...
		-α/m  * ∑(σ(zi)- yi)xi,...
	*/
	evaluator.rescale_to_next_inplace(encrypted_z); // encrypted_z: depth 6

	Ciphertext ct_check = encrypted_z;
	auto coe_check0 = ct_check.data(0);
	auto coe_check1 = ct_check.data(1);

	//update weight=weight-gradient
	evaluator.rescale_to_next_inplace(encrypted_weights); // encrypted_weights: depth 1
    encrypted_weights.scale() = encrypted_z.scale();
	evaluator.mod_switch_to_inplace(encrypted_weights, encrypted_z.parms_id()); // encrypted_weight: depth 6
	evaluator.add_inplace(encrypted_weights, encrypted_z);

	auto results0 = encrypted_weights.data(0);
	auto results1 = encrypted_weights.data(1);

	seal_time += time_from(seal_start);
	cout << "seal time: " << seal_time/1000.0 << " ms\n";
    
    // prover's action
	cout << "==========================Proving============================" << endl;
    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);
    
    // get input
    vector<vector<Bp>> features0, features1, neglabels0, neglabels1, weight0, weight1;
    piop.process_input(NumFields-1, edata_features0, features0);
    piop.process_input(NumFields-1, edata_features1, features1);
    piop.process_input(NumFields-1, edata_weight0, weight0);
    piop.process_input(NumFields-1, edata_weight1, weight1);
    piop.process_input(NumFields-1, edata_negatelabels0, neglabels0);
    piop.process_input(NumFields-1, edata_negatelabels1, neglabels1);


    // prove "ckks.multiply" on encrypted_features and encrypted_weights
    vector<vector<Bp>> d0, d1, d2, z0, z1;
    piop.ciphertext_mult(NumFields - 1, features0, features1, weight0, weight1, d0, d1, d2);
    // prove "ckks.relin" on d0, d1, d2
    auto rlk = relin_keys.key(2);
    piop.CKKS_relin(NumFields - 1, d0, d1, d2, z0, z1, context, parms, rlk);

    // prove "ckks.rorate" on z0, z1
    int iternum1 = static_cast<int>(log2(featureNum));
	for (int offset = 0; offset < log2(featureNum); offset++) {
		vector<vector<Bp>> tmp0, tmp1;
		piop.CKKS_rotate(NumFields - 1, z0, z1, tmp0, tmp1, int(pow(2, offset)), context, parms, gal_keys);
		piop.ciphertext_add_inline(NumFields - 1, z0, z1, tmp0, tmp1);
	}

    // prove "ckks.rescale" on z0, z1
    vector<int> ms_fields_1(NumFields - 1);
	for(int i = 0; i < NumFields-1; ++i){
		ms_fields_1[i] = i+1;
	}
	vector<vector<Bp>> z0_depth1, z1_depth1;
	piop.CKKS_MS(ms_fields_1, NumFields-1, z0, z1, z0_depth1, z1_depth1, context, parms);

    // prove "ckks.multiply_plain" on z0_depth1, z1_depth1 and pdata_one_coeff_1
    vector<vector<Bp>> zmul0_coeff1_depth1, zmul1_coeff1_depth1, pdata_one_coeff_1;
    piop.process_input(NumFields - 2, pdata_one_coeff_1_data, pdata_one_coeff_1);
    piop.ciphertext_mult_with_plain(NumFields - 2, z0_depth1, z1_depth1, pdata_one_coeff_1, zmul0_coeff1_depth1, zmul1_coeff1_depth1);

    // prove "ckks.rescale" on zmul0_coeff1_depth1, zmul1_coeff1_depth1
	vector<vector<Bp>> zmul0_coeff1_depth2, zmul1_coeff1_depth2;
    vector<int> ms_fields_2(NumFields - 2);
	for(int i = 0; i < NumFields-2; ++i){
		ms_fields_2[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_2, NumFields-2, zmul0_coeff1_depth1, zmul1_coeff1_depth1, zmul0_coeff1_depth2, zmul1_coeff1_depth2, context, parms);

    // prove "ckks.multiply_plain" on z0_depth1, z1_depth1 and pdata_one_coeff_3
    vector<vector<Bp>> zmul0_coeff3_depth1, zmul1_coeff3_depth1, pdata_one_coeff_3;
    piop.process_input(NumFields - 2, pdata_one_coeff_3_data, pdata_one_coeff_3);
    piop.ciphertext_mult_with_plain(NumFields - 2, z0_depth1, z1_depth1, pdata_one_coeff_3, zmul0_coeff3_depth1, zmul1_coeff3_depth1);
    // prove "ckks.rescale" on zmul0_coeff3_depth1, zmul1_coeff3_depth1
	vector<vector<Bp>> zmul0_coeff3_depth2, zmul1_coeff3_depth2;
    piop.CKKS_MS(ms_fields_2, NumFields-2, zmul0_coeff3_depth1, zmul1_coeff3_depth1, zmul0_coeff3_depth2, zmul1_coeff3_depth2, context, parms);

    // prove "ckks.multiply_plain" on z0_depth1, z1_depth1 and pdata_one (update z0_depth1, z1_depth1)
    vector<vector<Bp>> pdata_one;
    piop.process_input(NumFields - 2, pdata_one_data, pdata_one);
    piop.ciphertext_mult_with_plain(NumFields - 2, z0_depth1, z1_depth1, pdata_one, z0_depth1, z1_depth1);
    // prove "ckks.rescale" on z0_depth1, z1_depth1
	vector<vector<Bp>> z0_depth2, z1_depth2;
    piop.CKKS_MS(ms_fields_2, NumFields-2, z0_depth1, z1_depth1, z0_depth2, z1_depth2, context, parms);


    // prove sigmoid
	// prove "ckks.rescale" on z0_depth2, z1_depth2
	vector<vector<Bp>>  z0_depth3, z1_depth3;
    vector<int> ms_fields_3(NumFields - 3);
	for(int i = 0; i < NumFields-3; ++i){
		ms_fields_3[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_3, NumFields-3, z0_depth2, z1_depth2, z0_depth3, z1_depth3, context, parms);
    // prove "ckks.square" on z0_depth3, z1_depth3
    vector<vector<Bp>> d0_z2, d1_z2, d2_z2;
    piop.ciphertext_mult(NumFields - 4, z0_depth3, z1_depth3, z0_depth3, z1_depth3, d0_z2, d1_z2, d2_z2);
    // prove "ckks.relin" on d0_z2, d1_z2, d2_z2
	vector<vector<Bp>> zsquare0, zsquare1;
    piop.CKKS_relin(NumFields - 4, d0_z2, d1_z2, d2_z2, zsquare0, zsquare1, context, parms, rlk);

    // prove "ckks.rescale" on zsquare0, zsquare1
    vector<vector<Bp>> zsquare0_depth4, zsquare1_depth4;
    vector<int> ms_fields_4(NumFields - 4);
	for(int i = 0; i < NumFields-4; ++i){
		ms_fields_4[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_4, NumFields-4, zsquare0, zsquare1, zsquare0_depth4, zsquare1_depth4, context, parms);

    // prove "ckks.modswtich_drop" on zmul0_coeff3_depth2, zmul1_coeff3_depth2 to depth3
    piop.CKKS_MS_drop(NumFields - 3, 1, zmul0_coeff3_depth2, zmul1_coeff3_depth2);
    // prove "ckks.rescale" on zmul0_coeff3_depth2, zmul1_coeff3_depth2
	vector<vector<Bp>> zmul0_coeff3_depth4, zmul1_coeff3_depth4;
    piop.CKKS_MS(ms_fields_4, NumFields-4, zmul0_coeff3_depth2, zmul1_coeff3_depth2, zmul0_coeff3_depth4, zmul1_coeff3_depth4, context, parms);
    // prove "ckks.multipy" on zmul0_coeff3_depth4, zmul1_coeff3_depth4 and zsquare0_depth4, zsquare1_depth4
    vector<vector<Bp>> d0_z3, d1_z3, d2_z3;
    piop.ciphertext_mult(NumFields - 5, zmul0_coeff3_depth4, zmul1_coeff3_depth4, zsquare0_depth4, zsquare1_depth4, d0_z3, d1_z3, d2_z3);
    // prove "ckks.relin" on d0_z3, d1_z3, d2_z3
	vector<vector<Bp>> ztriple0_depth4, ztriple1_depth4;
    piop.CKKS_relin(NumFields - 5, d0_z3, d1_z3, d2_z3, ztriple0_depth4, ztriple1_depth4, context, parms, rlk);
    // prove "ckks.add_plain" on zmul0_coeff1_depth2, zmul1_coeff1_depth2
    vector<vector<Bp>> pdata_half;
    piop.process_input(NumFields - 3, pdata_half_data, pdata_half);
    piop.CKKS_add_plain_inline(NumFields - 3, zmul0_coeff1_depth2, zmul1_coeff1_depth2, pdata_half);
    // prove "ckks.modswitch_drop" on zmul0_coeff1_depth2, zmul1_coeff1_depth2 until it reaches depth4
    vector<vector<Bp>> &zmul0_coeff1_depth4  = zmul0_coeff1_depth2, &zmul1_coeff1_depth4 = zmul1_coeff1_depth2;
    piop.CKKS_MS_drop(NumFields - 3, 2, zmul0_coeff1_depth4, zmul0_coeff1_depth2);
    // prove "ckks.add" on zmul0_coeff1_depth4, zmul1_coeff1_depth4 and ztriple0_depth4, ztriple1_depth4
    piop.ciphertext_add_inline(NumFields - 5, ztriple0_depth4, ztriple1_depth4, zmul0_coeff1_depth4, zmul1_coeff1_depth4);

    // prove "ckks.rotate"
    for (int offset = 0; offset < log2(featureNum); offset++) {
		vector<vector<Bp>> tmp0, tmp1;
		piop.CKKS_rotate(NumFields - 5, ztriple0_depth4, ztriple1_depth4, tmp0, tmp1, int(0- pow(2, offset)), context, parms, gal_keys);
		piop.ciphertext_add_inline(NumFields - 5, ztriple0_depth4, ztriple1_depth4, tmp0, tmp1);
	}

    // prove "ckks.multiply_plain" on neglabels0, neglabels1 and plain_last_Coeff (update neglabels0, neglabels1)
    vector<vector<Bp>> pdata_last_coeff;
    piop.process_input(NumFields - 1, pdata_last_coeff_data, pdata_last_coeff);
    piop.ciphertext_mult_with_plain(NumFields - 1, neglabels0, neglabels1, pdata_last_coeff, neglabels0, neglabels1);
    // prove "ckks.rescale" on neglabels0, neglabels1
    vector<vector<Bp>> neglabels0_depth1, neglabels1_depth1;
    piop.CKKS_MS(ms_fields_1, NumFields-1, neglabels0, neglabels1, neglabels0_depth1, neglabels1_depth1, context, parms);

    // prove "ckks.modswitch_drop" on neglabels0_depth1, neglabels1_depth1 until reaches depth4
    vector<vector<Bp>> &neglabels0_depth4 = neglabels0_depth1, &neglabels1_depth4 = neglabels1_depth1;
    piop.CKKS_MS_drop(NumFields - 2, 3, neglabels0_depth4, neglabels1_depth4);
    // prove "ckks.add" on ztriple0_depth4, ztriple1_depth4 and neglabels0_depth4, neglabels1_depth4
    piop.ciphertext_add_inline(NumFields - 5, ztriple0_depth4, ztriple1_depth4, neglabels0_depth4, neglabels1_depth4);

    // prove "ckks.rescale" on ztriple0_depth4, ztriple1_depth4
	vector<vector<Bp>> z0_depth5, z1_depth5;
    vector<int> ms_fields_5(NumFields - 5);
	for(int i = 0; i < NumFields-5; ++i){
		ms_fields_5[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_5, NumFields-5, ztriple0_depth4, ztriple1_depth4, z0_depth5, z1_depth5, context, parms);

    // prove "ckks.modswitch_drop" on features0, features1 until reaches depth5
	vector<vector<Bp>> &features0_depth5 = features0, &features1_depth5 = features1;
    piop.CKKS_MS_drop(NumFields - 1, 4, features0_depth5, features1_depth5);

    // prove "ckks.multiply" on z0_depth5, z1_depth5 and features0_depth5, features_depth5
    vector<vector<Bp>> d0_z_mul_feat, d1_z_mul_feat, d2_z_mul_feat;
    piop.ciphertext_mult(NumFields - 6, z0_depth5, z1_depth5, features0_depth5, features1_depth5, d0_z_mul_feat, d1_z_mul_feat, d2_z_mul_feat);
    // prove "ckks.relin" on d0_z_mul_feat, d1_z_mul_feat, d2_z_mul_feat
	vector<vector<Bp>> z_mul_feat0_depth5, z_mul_feat1_depth5;
    piop.CKKS_relin(NumFields - 6, d0_z_mul_feat, d1_z_mul_feat, d2_z_mul_feat, z_mul_feat0_depth5, z_mul_feat1_depth5, context, parms, rlk);

    // prove "ckks.rotate"
	int iternum2 = int(log2(batchSize));
    for (int offset = log2(featureNum + 1), i = 0; i < log2(batchSize); i++) {
		vector<vector<Bp>> tmp0, tmp1;
		piop.CKKS_rotate(NumFields - 6, z_mul_feat0_depth5, z_mul_feat1_depth5, tmp0, tmp1, int(pow(2, offset + i)), context, parms, gal_keys);
		piop.ciphertext_add_inline(NumFields - 6, z_mul_feat0_depth5, z_mul_feat1_depth5, tmp0, tmp1);
	}

    // prove "ckks.rescale" on z_mul_feat0_depth5, z_mul_feat1_depth5
	vector<vector<Bp>> z0_depth6, z1_depth6;
    vector<int> ms_fields_6(NumFields - 6);
	for(int i = 0; i < NumFields-6; ++i){
		ms_fields_6[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_6, NumFields-6, z_mul_feat0_depth5, z_mul_feat1_depth5, z0_depth6, z1_depth6, context, parms);

    // prove "ckks.rescale" on weight0, weight1 to depth1
    vector<vector<Bp>> weight0_depth6, weight1_depth6;
    piop.CKKS_MS(ms_fields_1, NumFields-1, weight0, weight1, weight0_depth6, weight1_depth6, context, parms);
    piop.CKKS_MS_drop(NumFields - 2, 5, weight0_depth6, weight1_depth6);

    // prove "ckks.add" on weight0_depth6, weight1_depth6 and z0_depth6, z1_depth6
    piop.ciphertext_add_inline(NumFields - 7, weight0_depth6, weight1_depth6, z0_depth6, z1_depth6);

    piop.NTT_proof();

    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-7, results0, weight0_depth6)){
        cout << "weight0_depth6 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-7, results1, weight1_depth6)){
        cout << "weight1_depth6 is not correctly computed!\n";
    }

    vector<int> mfpcs_count(NumFields+1, 0);
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        mfpcs_count[num_fields]++;
    }

    cout << "preprocessing time: " << piop.prep_time << " s\n";
    cout << "prover time: " << piop.prover_time << " s\n";
    cout << "verifier time: " << piop.verifier_time << " s\n";
    cout << "proof size: " << piop.proofs_bytes/1024.0 << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << total_num_poly_pre << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << total_num_poly << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << mfpcs_count[j] << endl;
        }
    }
}





/**********************************************************************

    Implementation of Comparison 

***********************************************************************/


void comp_Test(){

// set basic parameters for CKKS
    EncryptionParameters parms(scheme_type::ckks);
    size_t poly_modulus_degree = 16384;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48,48,48,48,48,48,48,48,48}));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 9;
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[9] = {3,3,3,3, 3, 3,3,3,3}; 
	
    cout << "Scaling field: ";
    cout << primefields[NumFields-1].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-1].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-1];
    auto ntt_root = ntt_table.get_root();
    cout << ntt_root << endl;
    omega[0] = static_cast<long>(ntt_root);
    cout << "NTT roots of other fields: ";
    for(int i = 0; i < NumFields-1;++i){
        auto& ntt_table_2 = context_data.small_ntt_tables()[i];
        ntt_root = ntt_table_2.get_root();
        cout << ntt_root << " ";
        omega[i+1] = static_cast<long>(ntt_root);
    }
    cout << endl;


    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    GaloisKeys gal_keys;
    keygen.create_galois_keys(gal_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    CKKSEncoder encoder(context);
    size_t slot_count = encoder.slot_count();
    cout << "Number of slots: " << slot_count << endl;

    // generate two input vectors to compare
    vector<double> x(slot_count), y(slot_count);
    for(int i = 0; i < slot_count; ++i){
        x[i] = 0.8;
        y[i] = 0.2;
    }

    // encode and encrypt
    Plaintext plain_x, plain_y;
    double scale = pow(2.0, 48);
    encoder.encode(x, scale, plain_x);
    encoder.encode(y, scale, plain_y);
    Ciphertext encrypted_x;
    encryptor.encrypt(plain_x, encrypted_x);

    // get input for ZK
    auto x0 = encrypted_x.data(0);
    auto x1 = encrypted_x.data(1);
    auto ydata = plain_y.data();

    // compute Enc(z) = Enc(x) - y
    auto cipher_start = clock_start();
    vector<Ciphertext> encrypted_z(55);
    evaluator.sub_plain(encrypted_x, plain_y, encrypted_z[0]); // encrypted_z[0]: depth 0

    Ciphertext ct_tttt = encrypted_z[0];
    
    // Dealing with depth = 1 : compute x**2 
    evaluator.multiply(encrypted_z[0], encrypted_z[0], encrypted_z[1]);
    evaluator.relinearize_inplace(encrypted_z[1], relin_keys);
    evaluator.rescale_to_next_inplace(encrypted_z[1]); // encrypted_z[1]: depth 1, x**2
    
    evaluator.mod_switch_to_inplace(encrypted_z[0], encrypted_z[1].parms_id()); // encrypted_z[0]: depth 1, x**1

    // Dealing with depth = 2; compute x**4, x**3
    evaluator.multiply(encrypted_z[1], encrypted_z[1], encrypted_z[3]);
    evaluator.relinearize_inplace(encrypted_z[3], relin_keys);
    evaluator.rescale_to_next_inplace(encrypted_z[3]); // encrypted_z[3]: depth 2, x**4

    evaluator.multiply(encrypted_z[1], encrypted_z[0], encrypted_z[2]);
    evaluator.relinearize_inplace(encrypted_z[2], relin_keys);
    evaluator.rescale_to_next_inplace(encrypted_z[2]); // encrypted_z[2]: depth 2, x**3

    evaluator.mod_switch_to_inplace(encrypted_z[1], encrypted_z[3].parms_id()); // encrypted_z[1]: depth 2, x**2

    // Dealing with depth = 3; compute x**8, ..., x**5
    for(int i = 8; i >=5; i--){
        int cur_index = i - 1;
        if(i % 2 == 0){
            int prev_index = i/2 -1;
            evaluator.square(encrypted_z[prev_index], encrypted_z[cur_index]);
        }
        else{
            int prev_index = i/2;
            evaluator.multiply(encrypted_z[prev_index], encrypted_z[prev_index-1], encrypted_z[cur_index]);
        }
        evaluator.relinearize_inplace(encrypted_z[cur_index], relin_keys);
        evaluator.rescale_to_next_inplace(encrypted_z[cur_index]); // encrypted_z[cur_index]: depth 3; x**(cur_index+1)
    }
    evaluator.mod_switch_to_inplace(encrypted_z[3], encrypted_z[4].parms_id()); // encrypted_z[3]: depth 3, x**4
    
    // Dealing with depth = 4; compute x**16, ..., x**9
    for(int i = 16; i >=9; i--){
        int cur_index = i - 1;
        if(i % 2 == 0){
            int prev_index = i/2 -1;
            evaluator.square(encrypted_z[prev_index], encrypted_z[cur_index]);
        }
        else{
            int prev_index = i/2;
            evaluator.multiply(encrypted_z[prev_index], encrypted_z[prev_index-1], encrypted_z[cur_index]);
        }
        evaluator.relinearize_inplace(encrypted_z[cur_index], relin_keys);
        evaluator.rescale_to_next_inplace(encrypted_z[cur_index]); // encrypted_z[cur_index]: depth 4; x**(cur_index+1)
    }

    evaluator.mod_switch_to_inplace(encrypted_z[7], encrypted_z[8].parms_id()); // encrypted_z[7]: depth 4, x**8
    
    // Dealing with depth = 5; compute x**32, ..., x**17
    for(int i = 32; i >=17; i--){
        int cur_index = i - 1;
        if(i % 2 == 0){
            int prev_index = i/2 -1;
            evaluator.square(encrypted_z[prev_index], encrypted_z[cur_index]);
        }
        else{
            int prev_index = i/2;
            evaluator.multiply(encrypted_z[prev_index], encrypted_z[prev_index-1], encrypted_z[cur_index]);
        }
        evaluator.relinearize_inplace(encrypted_z[cur_index], relin_keys);
        evaluator.rescale_to_next_inplace(encrypted_z[cur_index]); // encrypted_z[cur_index]: depth 5; x**(cur_index+1)
    }

    evaluator.mod_switch_to_inplace(encrypted_z[15], encrypted_z[16].parms_id()); // encrypted_z[15]: depth 5, x**16
    
    // Dealing with depth = 6; compute x**55, ..., x**33
    for(int i = 55; i >=33; i--){
        int cur_index = i - 1;
        if(i % 2 == 0){
            int prev_index = i/2 -1;
            evaluator.square(encrypted_z[prev_index], encrypted_z[cur_index]);
        }
        else{
            int prev_index = i/2;
            evaluator.multiply(encrypted_z[prev_index], encrypted_z[prev_index-1], encrypted_z[cur_index]);
        }
        evaluator.relinearize_inplace(encrypted_z[cur_index], relin_keys);
        evaluator.rescale_to_next_inplace(encrypted_z[cur_index]); // encrypted_z[cur_index]: depth 6; x**(cur_index+1)
    }

    // Dropping x^31, ... , x to depth = 6
    for(int i = 31; i >=1; i -= 2){
        int cur_index = i -1;
        evaluator.mod_switch_to_inplace(encrypted_z[cur_index], encrypted_z[54].parms_id());
    }
    double seal_time = time_from(cipher_start);

    // coeff[i] stores the coefficient of x**{2i-1}
    vector<double> coeff = {5.94422668923878, -53.498040203149, 417.284713584563, -2483.83758086049, 11591.2420440156, -43625.2200565679, 135350.041713967, 
        -351910.108456314, 776272.2980654, -1466292.11856798, 2387961.45023928, -3369574.06219534, 4133344.18295962, -4415966.00743549, 4111416.62761235,
        -3333342.08303195, 2348491.01304524, -1432776.87014357, 752960.817643015, -338375.104284918, 128747.600654749, -40919.7800530598,
        10663.9426804944, -2219.59954034342, 354.833940122927, -40.9102660377022, 3.02819095489523, -0.108076848895251};

    vector<vector<double>> vec_coeff(28);
    for(int i = 0; i < 28; ++i){
        vec_coeff[i].resize(slot_count);
        for(int j = 0; j < slot_count; ++j){
            vec_coeff[i][j] = coeff[i];
        }
    }
    

    // encode plaintext to depth = 0 
    vector<Plaintext> plain_coeff(28);
    for(int i = 0; i < 28; i ++){
        encoder.encode(vec_coeff[i], scale, plain_coeff[i]);
    }

    // dropping plaintext to depth 0
    for(int i = 0; i < 28; i ++){
        evaluator.mod_switch_to_inplace(plain_coeff[i], encrypted_z[0].parms_id());
    }
    
    cipher_start = clock_start();
    for(int i = 0; i < 28; i ++){
        encrypted_z[2*i].scale() = pow(2.0, 47);
        plain_coeff[i].scale() = pow(2.0, 47);
        evaluator.multiply_plain_inplace(encrypted_z[2*i], plain_coeff[i]);
    }


    for(int i = 1; i < 28; i++){
        encrypted_z[2*i].scale() = encrypted_z[0].scale();
        evaluator.add_inplace(encrypted_z[0],encrypted_z[2*i]);
    }
    seal_time += time_from(cipher_start);
    cout << "seal time: " << seal_time/1000.0 << " ms\n";
    
    // Plaintext result_plain;
    // decryptor.decrypt(encrypted_z[0], result_plain);
    
    // vector<double> results;
    // encoder.decode(result_plain, results);
    // cout << results[0] << " " << results[1] << endl;
    

    // prover's action
    FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree);
    
    // get input
    vector<vector<Bp>> x0_auth, x1_auth, y_auth;
    piop.process_input(NumFields-1, x0, x0_auth);
    piop.process_input(NumFields-1, x1, x1_auth);
    piop.process_input(NumFields-1, ydata, y_auth);

    // first prove Enc(x) - y
    time_mark(t0);
    vector<vector<Bp>> z0_auth[55], z1_auth[55];
    z0_auth[0].resize(NumFields - 1);
    z1_auth[0].resize(NumFields - 1);
    for(int j = 0; j < NumFields - 1; ++j){
        z0_auth[0][j].resize(N);
        z1_auth[0][j].resize(N);
    }
    for(int j = 0; j < NumFields-1; ++j){
        int pos = j+1;
		piop.SwitchMod(pos);
        for(int k = 0; k < N; ++k){
            sub(z0_auth[0][j][k], x0_auth[j][k], y_auth[j][k]);
            z1_auth[0][j][k] = x1_auth[j][k];
        }
    }
    time_mark(t1);
    piop.prover_time += time_diff(t0, t1);

    for(int j = 0; j < NumFields - 1; ++j){
        piop.num_polys_to_be_committed[j + 1] += 2;// x0_auth, y_auth; x1_auth is not counted, since z1_auth[0] equals x1_auth
    }

    // prove depth1
    vector<vector<Bp>> d0_auth[55], d1_auth[55], d2_auth[55];
    piop.ciphertext_mult(NumFields - 1, z0_auth[0], z1_auth[0], z0_auth[0], z1_auth[0], d0_auth[1], d1_auth[1], d2_auth[1]);

    auto rlk = relin_keys.key(2);
    piop.CKKS_relin(NumFields-1, d0_auth[1], d1_auth[1], d2_auth[1], z0_auth[1], z1_auth[1], context, parms, rlk);

    vector<vector<Bp>> z0_rescaled[55], z1_rescaled[55];
    vector<int> ms_fields_1(NumFields-1);
	for(int i = 0; i < NumFields-1; ++i){
		ms_fields_1[i] = i+1;
	}
    piop.CKKS_MS(ms_fields_1, NumFields - 1, z0_auth[1], z1_auth[1], z0_rescaled[1], z1_rescaled[1], context, parms);
    piop.CKKS_MS_drop(NumFields-1, 1, z0_auth[0], z1_auth[0], z0_rescaled[0], z1_rescaled[0]);

    // prove depth2
    auto ms_fields_2 = ms_fields_1;
    ms_fields_2.pop_back();
    for(int i = 4; i >=3; i--){
        int cur_index = i - 1;

        if(i % 2 == 0){
            int prev_index = i/2 - 1;
            piop.ciphertext_mult(NumFields-2, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index], z1_rescaled[prev_index],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }
        else{
            int prev_index = i/2;
            piop.ciphertext_mult(NumFields-2, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index-1], z1_rescaled[prev_index-1],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }

        piop.CKKS_relin(NumFields-2, d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index], z0_auth[cur_index], z1_auth[cur_index], context, parms, rlk);
        piop.CKKS_MS(ms_fields_2, NumFields - 2, z0_auth[cur_index], z1_auth[cur_index],  z0_rescaled[cur_index], z1_rescaled[cur_index], context, parms);
    }
    piop.CKKS_MS_drop(NumFields-2, 1, z0_rescaled[1], z1_rescaled[1]);

    // prove depth3
    auto ms_fields_3 = ms_fields_2;
    ms_fields_3.pop_back();
    for(int i = 8; i >= 5; i--){
        int cur_index = i - 1;

        if(i % 2 == 0){
            int prev_index = i/2 - 1;
            piop.ciphertext_mult(NumFields-3, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index], z1_rescaled[prev_index],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }
        else{
            int prev_index = i/2;
            piop.ciphertext_mult(NumFields-3, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index-1], z1_rescaled[prev_index-1],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }

        piop.CKKS_relin(NumFields-3, d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index], z0_auth[cur_index], z1_auth[cur_index], context, parms, rlk);
        piop.CKKS_MS(ms_fields_3, NumFields - 3, z0_auth[cur_index], z1_auth[cur_index],  z0_rescaled[cur_index], z1_rescaled[cur_index], context, parms);
    }
    piop.CKKS_MS_drop(NumFields-3, 1, z0_rescaled[3], z1_rescaled[3]);

    // prove depth4
    auto ms_fields_4 = ms_fields_3;
    ms_fields_4.pop_back();
    for(int i = 16; i >= 9; i--){
        int cur_index = i - 1;

        if(i % 2 == 0){
            int prev_index = i/2 - 1;
            piop.ciphertext_mult(NumFields-4, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index], z1_rescaled[prev_index],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }
        else{
            int prev_index = i/2;
            piop.ciphertext_mult(NumFields-4, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index-1], z1_rescaled[prev_index-1],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }

        piop.CKKS_relin(NumFields-4, d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index], z0_auth[cur_index], z1_auth[cur_index], context, parms, rlk);
        piop.CKKS_MS(ms_fields_4, NumFields - 4, z0_auth[cur_index], z1_auth[cur_index],  z0_rescaled[cur_index], z1_rescaled[cur_index], context, parms);
    }
    piop.CKKS_MS_drop(NumFields-4, 1, z0_rescaled[7], z1_rescaled[7]);

    // prove depth5
    auto ms_fields_5 = ms_fields_4;
    ms_fields_5.pop_back();
    for(int i = 32; i >= 17; i--){
        int cur_index = i - 1;

        if(i % 2 == 0){
            int prev_index = i/2 - 1;
            piop.ciphertext_mult(NumFields-5, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index], z1_rescaled[prev_index],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }
        else{
            int prev_index = i/2;
            piop.ciphertext_mult(NumFields-5, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index-1], z1_rescaled[prev_index-1],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }

        piop.CKKS_relin(NumFields-5, d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index], z0_auth[cur_index], z1_auth[cur_index], context, parms, rlk);
        piop.CKKS_MS(ms_fields_5, NumFields - 5, z0_auth[cur_index], z1_auth[cur_index],  z0_rescaled[cur_index], z1_rescaled[cur_index], context, parms);
    }
    piop.CKKS_MS_drop(NumFields-5, 1, z0_rescaled[15], z1_rescaled[15]);

    // prove depth5
    auto ms_fields_6 = ms_fields_5;
    ms_fields_6.pop_back();
    for(int i = 55; i >= 33; i--){
        int cur_index = i - 1;

        if(i % 2 == 0){
            int prev_index = i/2 - 1;
            piop.ciphertext_mult(NumFields-6, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index], z1_rescaled[prev_index],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }
        else{
            int prev_index = i/2;
            piop.ciphertext_mult(NumFields-6, z0_rescaled[prev_index], z1_rescaled[prev_index], z0_rescaled[prev_index-1], z1_rescaled[prev_index-1],d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index]);
        }

        piop.CKKS_relin(NumFields-6, d0_auth[cur_index], d1_auth[cur_index], d2_auth[cur_index], z0_auth[cur_index], z1_auth[cur_index], context, parms, rlk);
        piop.CKKS_MS(ms_fields_6, NumFields - 6, z0_auth[cur_index], z1_auth[cur_index],  z0_rescaled[cur_index], z1_rescaled[cur_index], context, parms);
    }
    
    // prove dropping
    for(int i = 1; i <= 5; i++){
        int start = int(pow(2, i-1));
        int end = int(pow(2, i));
        for(int j = start; j < end; j++){
            if(j%2 == 1){
                piop.CKKS_MS_drop(NumFields - i -1, 6-i, z0_rescaled[j], z1_rescaled[j]);
            }
        }
    }

    // prove multiply with plaintext
    vector<vector<Bp>> z0_final[28], z1_final[28];
    for(int i = 0; i < 28; ++i){
        z0_final[i].resize(NumFields-7);
        z1_final[i].resize(NumFields-7);
        for(int j = 0; j < NumFields-7; ++j){
            z0_final[i][j].resize(N);
            z1_final[i][j].resize(N);
        }

        auto pdata = plain_coeff[i].data();
        vector<vector<Bp>> pdata_auth;
        piop.process_input(NumFields - 7, pdata, pdata_auth);
        piop.ciphertext_mult_with_plain(NumFields - 7, z0_rescaled[2*i], z1_rescaled[2*i], pdata_auth, z0_final[i], z1_final[i]);
    }

    for(int i = 1; i < 28; i++){
        piop.ciphertext_add_inline(NumFields - 7, z0_final[0], z1_final[0],z0_final[i], z1_final[i]);
    }

    piop.NTT_proof();

    for(int j = 0; j < NumFields - 7; ++j){
        piop.num_polys_to_be_committed[j + 1] += 2;// z0_final[0], z1_final[0](output)
    }




    vector<int> mfpcs_count(NumFields+1, 0);
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        mfpcs_count[num_fields]++;
    }

    cout << "preprocessing time: " << piop.prep_time << " s\n";
    cout << "prover time: " << piop.prover_time << " s\n";
    cout << "verifier time: " << piop.verifier_time << " s\n";
    cout << "proof size: " << piop.proofs_bytes/1024.0 << " KB\n";

    int total_num_poly_pre = 0, total_num_poly = 0;
    for(int j = 0; j < NumFields; ++j){
        total_num_poly_pre += piop.num_polys_to_be_committed_prep[j];
        total_num_poly += piop.num_polys_to_be_committed[j];
    }
    cout << "PCS info:\n";
    cout << "Total #PCS needs to be invoked in preprocessing phase: " << total_num_poly_pre << endl;
    cout << "Total #PCS needs to be invoked in online phase: " << total_num_poly << endl;
    cout << "MF-PCS info:\n";
    for(int j = 0; j < mfpcs_count.size(); ++j){
        if(mfpcs_count[j]!=0){
            cout << "Total #MF-PCS needs to be invoked for " << j << " small fields: " << mfpcs_count[j] << endl;
        }
    }

    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-7, encrypted_z[0].data(0), z0_final[0])){
        cout << "result0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-7, encrypted_z[0].data(1), z1_final[0])){
        cout << "result0 is not correctly computed!\n";
    }

}