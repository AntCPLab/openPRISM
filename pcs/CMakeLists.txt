add_library(pcs INTERFACE)


target_include_directories(pcs
INTERFACE
  ${CMAKE_CURRENT_SOURCE_DIR}/..
  /usr/local/include/SEAL-4.1/
)


target_link_libraries(pcs
INTERFACE
  piop
)

