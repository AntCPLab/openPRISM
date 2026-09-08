#include "piop/zk_sumcheck.h"

void run_sumcheck(){
    zz_p::init(281474976546817);
    int ext_deg = 3;
    zz_pX irred;
    BuildIrred(irred, ext_deg);
    zz_pE::init(irred);

    std::cout << "Field: F_{p^" << ext_deg << "}, p = "
              << zz_p::modulus() << std::endl;
    std::cout << "Irred: " << irred << std::endl << std::endl;

    std::cout << "===============SumCheck==============" << std::endl;
    for(int i = 5; i < 11; i++){
        run_test_sumcheck(2*i, 1, 0, ext_deg);
    }

    std::cout << "===============ZK SumCheck==============" << std::endl;
    for(int i = 5; i < 11; i++){
        run_test_zksumcheck(2*i, 1, 0, ext_deg);
    }

}

int main(){
    
    run_sumcheck();

    return 0;
}