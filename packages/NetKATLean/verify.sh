#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH

smoke() {
    lake env lean test_netkatlean_import.lean
}

test_all() {
    lake build +NetKATLean.Full
    printf '\n=== NetKATLean full-history regressions ===\n'
    lake env lean test_full_netkat.lean
    for test in test_*.lean; do
        [[ "$test" == test_full_netkat.lean ]] && continue
        lake env lean "$test"
    done
}

case "${1:-verify}" in
    build) lake build ;;
    smoke) lake build; smoke ;;
    test-all) lake build; test_all ;;
    verify)
        # Audit both owned source trees so the check covers transitive imports.
        if grep -nHE '^import[[:space:]]+' NetKATLean.lean NetKATLean/*/*.lean test_*.lean |
            grep -vE ':import[[:space:]]+(NetKATLean|KATLean|Mathlib|Lean|Std|Init)([.[:space:]]|$)'; then
            echo 'Unexpected NetKATLean import' >&2
            exit 1
        fi
        if grep -nHE '^import[[:space:]]+' ../KATLean/KATLean.lean ../KATLean/KATLean/*.lean ../KATLean/KATLean/Native/*.lean |
            grep -vE ':import[[:space:]]+(KATLean|Mathlib|Lean|Std|Init)([.[:space:]]|$)'; then
            echo 'Unexpected KATLean import' >&2
            exit 1
        fi
        lake build
        test_all
        ;;
    consumer-test) lake build; python3 consumer-test.py ;;
    *) echo "Usage: $0 [build|smoke|test-all|verify|consumer-test]" >&2; exit 2 ;;
esac
