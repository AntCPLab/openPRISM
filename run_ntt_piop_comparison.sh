#!/usr/bin/env bash

set -euo pipefail

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
BUILD_DIR="${BUILD_DIR:-${SCRIPT_DIR}/build}"
EXECUTABLE="${EXECUTABLE:-${BUILD_DIR}/test/test_ntt_piop_comparison}"
OUTPUT_CSV="${OUTPUT_CSV:-${SCRIPT_DIR}/ntt_piop_comparison.csv}"
LOG_DIR="${LOG_DIR:-${SCRIPT_DIR}/ntt_piop_logs}"
REPETITIONS="${REPETITIONS:-10}"
BASE_SEED="${BASE_SEED:-20260730}"
LOG_N_VALUES=(8 10 12 14 16)

if [[ "${SKIP_BUILD:-0}" != "1" ]]; then
    if ! command -v cmake >/dev/null 2>&1; then
        echo "error: cmake was not found; install it or rerun with SKIP_BUILD=1" >&2
        exit 1
    fi
    if [[ ! -d "${BUILD_DIR}" ]]; then
        echo "error: build directory does not exist: ${BUILD_DIR}" >&2
        echo "configure PRISM first, for example:" >&2
        echo "  cmake -S ${SCRIPT_DIR} -B ${BUILD_DIR} -DCMAKE_BUILD_TYPE=Release" >&2
        exit 1
    fi
    cmake --build "${BUILD_DIR}" --target test_ntt_piop_comparison -j
fi

if [[ ! -x "${EXECUTABLE}" ]]; then
    echo "error: benchmark executable was not found: ${EXECUTABLE}" >&2
    exit 1
fi

mkdir -p "$(dirname -- "${OUTPUT_CSV}")" "${LOG_DIR}"
printf '%s\n' \
    'log2_n,n,protocol,offline_ms,prover_ms,verifier_ms,proof_kib,repetitions' \
    > "${OUTPUT_CSV}"

extract_row() {
    local output_file="$1"
    local first_word="$2"
    awk -v protocol_start="${first_word}" \
        '$1 == protocol_start && $2 == "non-ZK" && NF == 7 {
            print $3 "," $4 "," $5 "," $6
            exit
        }' \
        "${output_file}"
}

for log_n in "${LOG_N_VALUES[@]}"; do
    n=$((1 << log_n))
    seed=$((BASE_SEED + log_n))
    log_file="${LOG_DIR}/ntt_piop_N_${n}.log"

    echo "Running N=2^${log_n} (${n}), repetitions=${REPETITIONS} ..."
    "${EXECUTABLE}" "${log_n}" "${REPETITIONS}" "${seed}" | tee "${log_file}"

    prism_values="$(extract_row "${log_file}" PRISM)"
    hasteboot_values="$(extract_row "${log_file}" HasteBoots)"
    if [[ -z "${prism_values}" || -z "${hasteboot_values}" ]]; then
        echo "error: failed to parse benchmark output in ${log_file}" >&2
        exit 1
    fi

    printf '%s,%s,%s,%s,%s\n' \
        "${log_n}" "${n}" "PRISM non-ZK" "${prism_values}" "${REPETITIONS}" \
        >> "${OUTPUT_CSV}"
    printf '%s,%s,%s,%s,%s\n' \
        "${log_n}" "${n}" "HasteBoots non-ZK" "${hasteboot_values}" "${REPETITIONS}" \
        >> "${OUTPUT_CSV}"
done

echo
echo "Saved benchmark table to ${OUTPUT_CSV}"
echo "Raw outputs are in ${LOG_DIR}"
