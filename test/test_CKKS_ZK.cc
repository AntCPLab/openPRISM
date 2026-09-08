#pragma once

#include "testcase_CKKS_ZK.h"

#include <cstdlib>

using namespace NTL;
using namespace std;
using namespace emp;
int main(int argc, char* argv[]){

    if (argc != 2) {
        cout << "Invalid Input!" << endl;
        return 1;
    }

    int choice = atoi(argv[1]);
    const string filePath = "../test_data/testFile1.txt"; // for lra test

    switch(choice){
        case 1:
            cout << "CKKS-based ZK-vHE for ciphertext-ciphertext multiplication test\n";
            ZK_Ciphertext_Mult_Test();
            break;
        case 2:
            cout << "CKKS-based ZK-vHE for matrix-vector multiplication test\n";
            ZK_Ciphertext_MatrixVectorMult_Test();
            break;
        case 3: {
            cout << "CKKS-based ZK-vHE for basic NN test\n";
            int num_input = 5;
            vector<long> num_vole{564,2292,1896};
            ZK_Basic_NN_Layers_Test(num_input, num_vole);
               
            break;
        }
        case 4:
            cout << "CKKS-based ZK-vHE for LRA test\n";
            lra_Test(filePath);
            break;
        case 5:
            cout << "CKKS-based ZK-vHE for compare test\n";
            comp_Test();
            break;
        default:
            cout << "Invalid Input!" << endl;
    }




    return 0;
}