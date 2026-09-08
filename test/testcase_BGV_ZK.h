#pragma once

#include "piop/zk_fhe_piop.h"
#include <map>

using namespace std;
using namespace emp;
using namespace NTL;
using namespace seal;


void ZK_BGV_Mult_Test(){
    // set basic parameters for BGV
    EncryptionParameters parms(scheme_type::bgv);
    size_t poly_modulus_degree = 8192;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48,48,48,48 }));
    parms.set_plain_modulus(PlainModulus::Batching(poly_modulus_degree, 32));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 5; // 5 fields, since there is a field for plain_modulus
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[5] = {3,3,3,3,4}; 
    vector<long> num_rvole{338, 455, 455, 455, 0};

    cout << "Scaling field: ";
    cout << primefields[NumFields-2].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-2].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    cout << "Field for plain modulus: ";
    auto& plainfield = parms.plain_modulus();
    cout << plainfield.value() << endl;
    PrimeFields[NumFields-1] = static_cast<long>(plainfield.value());

    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-2];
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
    omega[NumFields-1] = -1; // NTT root is not needed for plain_modulus


    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

   
    BatchEncoder batch_encoder(context);
    size_t slot_count = batch_encoder.slot_count();
    size_t row_size = slot_count / 2;

    
    vector<uint64_t> pod_matrix_x(slot_count, 0ULL);
    pod_matrix_x[0] = 1ULL;
    pod_matrix_x[1] = 2ULL;
    pod_matrix_x[2] = 3ULL;
    pod_matrix_x[3] = 4ULL;
    vector<uint64_t> pod_matrix_y(slot_count, 0ULL);
    pod_matrix_x[0] = 4ULL;
    pod_matrix_x[1] = 3ULL;
    pod_matrix_x[2] = 2ULL;
    pod_matrix_x[3] = 1ULL;

   
    Plaintext x_plain, y_plain;
    batch_encoder.encode(pod_matrix_x, x_plain);
    batch_encoder.encode(pod_matrix_y, y_plain);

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
    
    
    auto cipher_start = clock_start();

    for(int i = 0; i < num_test; ++i){
        // perform ciphertext multiplications z = x*x
        evaluator.multiply(x_encrypted[i], y_encrypted[i], z_encrypted[i]);
        
        // perform relinearize operation on z
        evaluator.relinearize(z_encrypted[i], relin_keys, z_relin[i]);
    }
    
    auto rlk = relin_keys.key(2);
    

    double seal_time = time_from(cipher_start);
    cout << "seal time (amortized): " << seal_time/(1000.0*num_test) << " ms\n";

    ZK_FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree, 1);

    piop.ttp_init_vole(num_rvole);
    map<pair<int,bool>, int> mfpcs_count;
    for(int i = 0; i < num_test; ++i){
        // get ciphertext values of x_encrypted, y_encrypted
        auto x0_ntt = x_encrypted[i].data(0);
        auto x1_ntt = x_encrypted[i].data(1);
        auto y0_ntt = y_encrypted[i].data(0);
        auto y1_ntt = y_encrypted[i].data(1);

        vector<vector<Bp>> x0, x1, y0, y1, d0, d1, d2, z0, z1;
        piop.process_input(NumFields - 2, x0_ntt, x0);
        piop.process_input(NumFields - 2, x1_ntt, x1);
        piop.process_input(NumFields - 2, y0_ntt, y0);
        piop.process_input(NumFields - 2, y1_ntt, y1);

        // "bgv.multiply"
        piop.ciphertext_mult(NumFields - 2, x0, x1, y0, y1, d0, d1, d2);

        // "bgv.relin"
        piop.BGV_relin(NumFields - 2, d0, d1, d2, z0, z1, context, parms, rlk);
        
        // prove NTT relation
        piop.NTT_proof();

        // the following codes are for debug
        auto seal_results0 = z_relin[i].data(0);
        auto seal_results1 = z_relin[i].data(1);
        if(!piop.check_computed_results(NumFields-2, seal_results0, z0)){
            cout << "z0 is not correctly computed!\n";
        }
        if(!piop.check_computed_results(NumFields-2, seal_results1, z1)){
            cout << "z1 is not correctly computed!\n";
        }

        for(int j = 0; j < NumFields - 2; ++j){
            piop.num_polys_to_be_committed[j + 1] += 2;// z0, z1(output)
        }

        if(i == 0){
            for(int j = 0; j < piop.mfpcs_info.size(); ++j){
                int num_fields = piop.mfpcs_info[j].size();
                bool master_is_plain = (piop.mfpcs_info[j][0] == NumFields - 1);
                mfpcs_count[{num_fields, master_is_plain}]++;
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
    for(auto& [key, cnt] : mfpcs_count){
        auto [F, is_plain] = key;
        cout << "Total #MF-PCS needs to be invoked for " << F << " fields, master="
             << (is_plain ? "plain" : "coeff") << ": " << cnt << endl;
    }
    
}



void ZK_BGV_MatrixVectorMult_Test(){
    //set basic parameters for BGV
    EncryptionParameters parms(scheme_type::bgv);
    size_t poly_modulus_degree = 8192;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 48, 48, 48, 48 }));
    parms.set_plain_modulus(PlainModulus::Batching(poly_modulus_degree, 32));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 5; // 5 fields, since there is a field for plain_modulus
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[5] = {3,3,3,3,4}; 
    vector<long> num_rvole{3575, 5421, 5421, 5421, 0};

    cout << "Scaling field: ";
    cout << primefields[NumFields-2].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-2].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    cout << "Field for plain modulus: ";
    auto& plainfield = parms.plain_modulus();
    cout << plainfield.value() << endl;
    PrimeFields[NumFields-1] = static_cast<long>(plainfield.value());

    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-2];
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
    omega[NumFields-1] = -1; // NTT root is not needed for plain_modulus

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

    BatchEncoder batch_encoder(context);
    size_t slot_count = batch_encoder.slot_count();

    vector<uint64_t> pod_matrix_x(slot_count, 0ULL);
    vector<uint64_t> pod_matrix_y(slot_count, 0ULL);
    for(uint64_t i = 0; i < slot_count; ++i){
        pod_matrix_x[i] = 1ULL;
        pod_matrix_y[i] = 2ULL;
    }
    
    int dimension = 8;
    int num = slot_count/dimension;
    vector<Plaintext> matrix_plain(dimension);
    vector<Ciphertext> matrix_encrypted(dimension);
    Plaintext vector_plain;
    Ciphertext vector_encrypted;
    for(int i = 0; i < dimension; ++i){
        batch_encoder.encode(pod_matrix_x, matrix_plain[i]);
        encryptor.encrypt(matrix_plain[i], matrix_encrypted[i]);
    }
    batch_encoder.encode(pod_matrix_y, vector_plain);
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
        evaluator.rotate_rows_inplace(vector_encrypted, num, gal_keys);
        evaluator.multiply_inplace(matrix_encrypted[i], vector_encrypted);
        evaluator.relinearize_inplace(matrix_encrypted[i], relin_keys);
        evaluator.add_inplace(ans_encrypted, matrix_encrypted[i]);
    }
    
    double seal_time = time_from(seal_start);
    cout << "seal time: " << seal_time/(1000.0) << " ms\n";

    ZK_FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree,1);
    piop.ttp_init_vole(num_rvole);

    // get input
    vector<vector<Bp>> mat0[dimension], mat1[dimension], vec0, vec1;
    piop.process_input(NumFields - 2, vec_coe0, vec0);
    piop.process_input(NumFields - 2, vec_coe1, vec1);
    for(int i = 0; i < dimension; ++i){
        piop.process_input(NumFields - 2, mat_coe0[i], mat0[i]);
        piop.process_input(NumFields - 2, mat_coe1[i], mat1[i]);
    }
    auto rlk = relin_keys.key(2);

    vector<vector<Bp>> z0, z1;
    for(int i = 0; i < dimension; ++i){
        // "BGV.rotate"
        if(i != 0){
            piop.BGV_rotate(NumFields - 2, vec0, vec1, vec0, vec1, num, context, parms, gal_keys);
        }

        // "BGV.mult"
        vector<vector<Bp>> d0, d1, d2;
        piop.ciphertext_mult(NumFields - 2, mat0[i], mat1[i], vec0, vec1, d0, d1, d2);

        // "BGV.relin"
        if(i == 0){
            piop.BGV_relin(NumFields-2, d0, d1, d2, z0, z1, context, parms, rlk);
        }
        else{
            vector<vector<Bp>> tmp0, tmp1;
            piop.BGV_relin(NumFields-2, d0, d1, d2, tmp0, tmp1, context, parms, rlk);

            piop.ciphertext_add_inline(NumFields-2, z0, z1, tmp0, tmp1);
            for(int j = 0; j < NumFields-2; ++j){
                piop.num_polys_to_be_committed[j+1] += 2;//tmp0, tmp1
            }
        }
    }

    piop.NTT_proof();

    for(int j = 0; j < NumFields-2; ++j){
        piop.num_polys_to_be_committed[j+1] += 2;//z0, z1(output)
    }

    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-2, ans_encrypted.data(0), z0)){
        cout << "z0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-2, ans_encrypted.data(1), z1)){
        cout << "z1 is not correctly computed!\n";
    }

    map<pair<int,bool>, int> mfpcs_count;
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        bool master_is_plain = (piop.mfpcs_info[j][0] == NumFields - 1);
        mfpcs_count[{num_fields, master_is_plain}]++;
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
    for(auto& [key, cnt] : mfpcs_count){
        auto [F, is_plain] = key;
        cout << "Total #MF-PCS needs to be invoked for " << F << " fields, master="
             << (is_plain ? "plain" : "coeff") << ": " << 1.0*cnt << endl;
        
    }

    // output the useage of rvole
    for(int i = 0; i < NumFields; ++i){
        cout << "RVOLE consumed over Field[" << i << "] is: " << piop.volepool[i].ptrP << endl;
    }
}



void ZK_BGV_Basic_NN_Layers_Test(int NumInputs, vector<long> num_rvole){
    // set basic parameters for BGV
    EncryptionParameters parms(scheme_type::bgv);
    size_t poly_modulus_degree = 4096;
    parms.set_poly_modulus_degree(poly_modulus_degree);
    parms.set_coeff_modulus(CoeffModulus::Create(poly_modulus_degree, { 36, 36, 36 }));
    parms.set_plain_modulus(PlainModulus::Batching(poly_modulus_degree, 32));
    SEALContext context(parms);
    auto& primefields = parms.coeff_modulus();

    // set zkp parameters
    int N = static_cast<int>(poly_modulus_degree);
    int NumFields = 4; // 4 fields, since there is a field for plain_modulus
    long * PrimeFields = new long[NumFields];
    long * omega = new long[NumFields];
    int degree[4] = {4,4,4,4};

    cout << "Scaling field: ";
    cout << primefields[NumFields-2].value() << endl;
    PrimeFields[0] = static_cast<long>(primefields[NumFields-2].value());
    cout << "Other Fields: ";
    for(int i = 0; i < NumFields-1; ++i){
        cout << primefields[i].value() << " ";
        PrimeFields[i+1] = static_cast<long>(primefields[i].value());
    }
    cout << endl;
    cout << "Field for plain modulus: ";
    auto& plainfield = parms.plain_modulus();
    cout << plainfield.value() << endl;
    PrimeFields[NumFields-1] = static_cast<long>(plainfield.value());

    auto& context_data = * context.get_context_data(parms.parms_id());
    cout << "NTT roots of scaling field: ";
    auto& ntt_table = context_data.small_ntt_tables()[NumFields-2];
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
    omega[NumFields-1] = -1; // NTT root is not needed for plain_modulus

    KeyGenerator keygen(context);
    auto secret_key = keygen.secret_key();
    PublicKey public_key;
    keygen.create_public_key(public_key);
    RelinKeys relin_keys;
    keygen.create_relin_keys(relin_keys);
    Encryptor encryptor(context, public_key);
    Evaluator evaluator(context);
    Decryptor decryptor(context, secret_key);

    BatchEncoder batch_encoder(context);
    size_t slot_count = batch_encoder.slot_count();

    
    vector<uint64_t> pod_matrix_x(slot_count, 0ULL);
    vector<uint64_t> pod_matrix_y(slot_count, 0ULL);
    for(uint64_t i = 0; i < slot_count; ++i){
        pod_matrix_x[i] = i;
        pod_matrix_y[i] = i+1;
    }
   
    vector<Plaintext> inputs_plain;
    vector<Ciphertext> inputs_encrypted;
    inputs_plain.resize(NumInputs);
    inputs_encrypted.resize(NumInputs);
    for(int i = 0; i < NumInputs; ++i){
        batch_encoder.encode(pod_matrix_x, inputs_plain[i]);
        encryptor.encrypt(inputs_plain[i], inputs_encrypted[i]);
    }
    // generate some coeffcients for input layers
    vector<Plaintext> input_scalars_plain;
    input_scalars_plain.resize(NumInputs);
    Plaintext input_shift_plain;
    
    for(int i = 0; i < NumInputs; ++i){
        batch_encoder.encode(pod_matrix_x, input_scalars_plain[i]);
        evaluator.transform_to_ntt_inplace(input_scalars_plain[i], inputs_encrypted[i].parms_id());
    }
    batch_encoder.encode(pod_matrix_x, input_shift_plain);
    //evaluator.transform_to_ntt_inplace(input_shift_plain, inputs_encrypted[0].parms_id());

    // output of first layer (input layer)
    vector<Ciphertext> output_firstlayer;
    output_firstlayer.resize(3);
    
    auto cipher_start = clock_start();
    uint64_t correction_factor_first[3];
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
        correction_factor_first[i] = output_firstlayer[i].correction_factor();
        evaluator.add_plain_inplace(output_firstlayer[i], input_shift_plain);
    }
    Ciphertext ct_for_parmid0 = output_firstlayer[0];
    auto parmid0 = ct_for_parmid0.parms_id();

    for(int i = 0; i < 3; ++i){
        evaluator.square_inplace(output_firstlayer[i]);
        evaluator.relinearize_inplace(output_firstlayer[i], relin_keys);
        evaluator.mod_switch_to_next_inplace(output_firstlayer[i]);
    }

    double seal_time = time_from(cipher_start);

    // generate the coefficients for the second layer
    vector<Plaintext> second_scalars_plain;
    second_scalars_plain.resize(3);
    Plaintext second_shift_plain;
    for(int i = 0; i < 3; ++i){
        batch_encoder.encode(pod_matrix_y, second_scalars_plain[i]);
        evaluator.transform_to_ntt_inplace(second_scalars_plain[i], output_firstlayer[i].parms_id());
    }
    batch_encoder.encode(pod_matrix_y, second_shift_plain);

    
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

    
    uint64_t correction_factor_second = output_secondlayer.correction_factor();
    evaluator.add_plain_inplace(output_secondlayer, second_shift_plain);
    Ciphertext ct_for_parmid1 = output_secondlayer;
    auto parmid1 = ct_for_parmid1.parms_id();

    evaluator.square_inplace(output_secondlayer);
    evaluator.relinearize_inplace(output_secondlayer, relin_keys);

    seal_time += time_from(cipher_start);

    cout << "seal time: " << seal_time/1000.0 << " ms\n";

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
    //auto input_b_data = input_shift_plain.data();
    second_a_data.resize(3);
    for(int i = 0; i < 3; ++i){
        second_a_data[i] = second_scalars_plain[i].data();
    }
    //auto second_b_data = second_shift_plain.data();

    ZK_FHE_PIOP piop(N, NumFields, PrimeFields, omega, degree, 1);
    piop.ttp_init_vole(num_rvole);

    // get input
    vector<vector<Bp>> input_cipher0[NumInputs], input_cipher1[NumInputs], input_a[NumInputs];
    vector<vector<Bp>> input_b, second_a[3], second_b;
    for(int i = 0; i < NumInputs; ++i){
        piop.process_input(NumFields-2, input_cipher0_data[i], input_cipher0[i]);
        piop.process_input(NumFields-2, input_cipher1_data[i], input_cipher1[i]);
        piop.process_input(NumFields-2, input_a_data[i], input_a[i]);
    }
    //piop.process_input(NumFields-2, input_b_data, input_b);
    //piop.process_input(NumFields-3, second_b_data, second_b);
    for(int i = 0; i < 3; i++) piop.process_input(NumFields-3, second_a_data[i], second_a[i]);

    // prove the first layer
    vector<vector<Bp>> temp_cipher0[NumInputs], temp_cipher1[NumInputs], output_first0[3], output_first1[3];
    for(int i = 0; i < 3; ++i){
        for(int j = 0; j < NumInputs; ++j){
            piop.ciphertext_mult_with_plain(NumFields-2, input_cipher0[j], input_cipher1[j], input_a[j], temp_cipher0[j], temp_cipher1[j]);
        } 
        piop.ciphertext_add(NumFields-2, temp_cipher0[0], temp_cipher1[0], temp_cipher0[1], temp_cipher1[1], output_first0[i], output_first1[i]);
        
        for(int j = 2; j < NumInputs; ++j){
            piop.ciphertext_add_inline(NumFields-2, output_first0[i], output_first1[i], temp_cipher0[j], temp_cipher1[j]);
        }
        piop.BGV_add_plain_inline(NumFields-2, output_first0[i], output_first1[i], input_shift_plain, correction_factor_first[i], evaluator, parmid0);
    }
    for(int j = 0; j < NumFields-2; ++j){
        piop.num_polys_to_be_committed[j+1] += 2 * NumInputs + 1; // temp_cipher0, temp_cipher1, input_shift_plain
    }

    vector<int> modswitchfield(NumFields-2);
    for(int i = 0; i < NumFields-2; ++i) modswitchfield[i] = i+1;
    auto rlk = relin_keys.key(2);
    
    for(int i = 0; i < 3; ++i){
        vector<vector<Bp>> d0, d1, d2, z0, z1;
        // prove "bgv.square"
        piop.ciphertext_mult(NumFields-2, output_first0[i], output_first1[i], output_first0[i], output_first1[i], d0, d1, d2);
        for(int j = 0; j < NumFields-2; ++j){
            piop.num_polys_to_be_committed[j+1] -= 2;// output_first0[i], output_first1[i] are calculated for twice in ciphertext_mult
        }

        // prove "bgv.relin"
        piop.BGV_relin(NumFields-2, d0, d1, d2, z0, z1, context, parms, rlk);

        // prove "bgv.ms"
        piop.BGV_MS(modswitchfield, NumFields-2, z0, z1, output_first0[i], output_first1[i], context, parms);
    }

    // prove the second layer
    vector<vector<Bp>> output_second0, output_second1;
    for(int i = 0; i < 3; ++i){
        piop.ciphertext_mult_with_plain(NumFields-3, output_first0[i], output_first1[i], second_a[i], temp_cipher0[i], temp_cipher1[i]);
    }
    piop.ciphertext_add(NumFields-3, temp_cipher0[0], temp_cipher1[0], temp_cipher0[1], temp_cipher1[1], output_second0, output_second1);
    piop.ciphertext_add_inline(NumFields-3, output_second0, output_second1, temp_cipher0[2], temp_cipher1[2]);
    piop.BGV_add_plain_inline(NumFields-3, output_second0, output_second1, second_shift_plain, correction_factor_second, evaluator, parmid1);

    // prove "bgv.square"
    vector<vector<Bp>> d0, d1, d2, z0, z1;
    piop.ciphertext_mult(NumFields-3, output_second0, output_second1, output_second0, output_second1, d0, d1, d2);
    for(int j = 0; j < NumFields-3; ++j){
        piop.num_polys_to_be_committed[j+1] -= 2;// output_second0, output_second1 are calculated for twice in ciphertext_mult
    }

    // prove "bgv.relin"
    piop.BGV_relin(NumFields-3, d0, d1, d2, z0, z1, context, parms, rlk);

    piop.NTT_proof();

    for(int j = 0; j < NumFields-3; ++j){
        piop.num_polys_to_be_committed[j+1] += 2;//z0, z1(output)
    }

    // the following codes are for debug
    if(!piop.check_computed_results(NumFields-3, output_secondlayer.data(0), z0)){
        cout << "z0 is not correctly computed!\n";
    }
    if(!piop.check_computed_results(NumFields-3, output_secondlayer.data(1), z1)){
        cout << "z1 is not correctly computed!\n";
    }


    map<pair<int,bool>, int> mfpcs_count;
    for(int j = 0; j < piop.mfpcs_info.size(); ++j){
        int num_fields = piop.mfpcs_info[j].size();
        bool master_is_plain = (piop.mfpcs_info[j][0] == NumFields - 1);
        mfpcs_count[{num_fields, master_is_plain}]++;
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
    for(auto& [key, cnt] : mfpcs_count){
        auto [F, is_plain] = key;
        cout << "Total #MF-PCS needs to be invoked for " << F << " fields, master="
             << (is_plain ? "plain" : "coeff") << ": " << 1.0*cnt << endl;
    }
}