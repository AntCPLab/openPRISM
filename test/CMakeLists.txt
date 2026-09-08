add_executable(test_CKKS test_CKKS.cc)
add_executable(test_CKKS_ZK test_CKKS_ZK.cc)
add_executable(test_BGV test_BGV.cc)
add_executable(test_BGV_ZK test_BGV_ZK.cc)
add_executable(test_pcs test_pcs.cc)
add_executable(test_piop test_piop.cc)
add_executable(test_ntt_piop_comparison test_ntt_piop_comparison.cc)

find_package(SEAL 4.1.2 EXACT REQUIRED)

if(TARGET SEAL::seal)
  target_link_libraries(test_CKKS PRIVATE SEAL::seal)
elseif(TARGET SEAL::seal_shared)
  target_link_libraries(test_CKKS PRIVATE SEAL::seal_shared)
else()
  message(FATAL_ERROR "Cannot find target SEAL::seal or SEAL::seal_shared")
endif()

target_link_libraries(test_CKKS
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)

if(TARGET SEAL::seal)
  target_link_libraries(test_CKKS_ZK PRIVATE SEAL::seal)
elseif(TARGET SEAL::seal_shared)
  target_link_libraries(test_CKKS_ZK PRIVATE SEAL::seal_shared)
else()
  message(FATAL_ERROR "Cannot find target SEAL::seal or SEAL::seal_shared")
endif()

target_link_libraries(test_CKKS_ZK
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)

if(TARGET SEAL::seal)
  target_link_libraries(test_BGV PRIVATE SEAL::seal)
elseif(TARGET SEAL::seal_shared)
  target_link_libraries(test_BGV PRIVATE SEAL::seal_shared)
else()
  message(FATAL_ERROR "Cannot find target SEAL::seal or SEAL::seal_shared")
endif()

target_link_libraries(test_BGV
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)


if(TARGET SEAL::seal)
  target_link_libraries(test_BGV_ZK PRIVATE SEAL::seal)
elseif(TARGET SEAL::seal_shared)
  target_link_libraries(test_BGV_ZK PRIVATE SEAL::seal_shared)
else()
  message(FATAL_ERROR "Cannot find target SEAL::seal or SEAL::seal_shared")
endif()

target_link_libraries(test_BGV_ZK
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)

if(TARGET SEAL::seal)
  target_link_libraries(test_pcs PRIVATE SEAL::seal)
elseif(TARGET SEAL::seal_shared)
  target_link_libraries(test_pcs PRIVATE SEAL::seal_shared)
else()
  message(FATAL_ERROR "Cannot find target SEAL::seal or SEAL::seal_shared")
endif()

target_link_libraries(test_pcs
PUBLIC
  pcs
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)

target_link_libraries(test_piop
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)

target_link_libraries(test_ntt_piop_comparison
PUBLIC
  piop
PRIVATE
  /usr/local/lib/libntl.a
  /usr/local/lib/libgmp.a
)
