#pragma once

#include "testcase_BGV_ZK.h"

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
    int num_input = 5;
    vector<long> num_vole{564,2292,1896,0};

    switch(choice){
        case 1:
            cout << "BGV-based ZK-vHE for ciphertext-ciphertext multiplication test\n";
            ZK_BGV_Mult_Test();
            break;
        case 2:
            cout << "BGV-based ZK-vHE for matrix-vector multiplication test\n";
            ZK_BGV_MatrixVectorMult_Test();
            break;
        case 3:
            cout << "BGV-based ZK-vHE for basic NN test\n";
            ZK_BGV_Basic_NN_Layers_Test(num_input, num_vole);
            break;
        default:
            cout << "Invalid Input!" << endl;
    }


    return 0;
}