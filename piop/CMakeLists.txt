add_library(piop INTERFACE)


target_include_directories(piop
INTERFACE
  ${CMAKE_CURRENT_SOURCE_DIR}/..
  /usr/local/include/SEAL-4.1/
)


target_link_libraries(piop
INTERFACE
  emp-zk
)

