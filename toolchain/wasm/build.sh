#!/bin/sh
# Build the package generator host.
#   build.sh COMPILER NEW_DIRECTORY [PROGRAM ...]
# COMPILER is makoto-seed or makoto-checked. The programs are:
#   makoto-wasm        run a generator, or `generate` for a package
#   makoto-wasm-cases  run the cases of a case file (for check.sh)
#   makoto-wasm-bench  repeat the copy.wasm fixture in one process
# makoto-wasm-test runs the tests inside makoto-wasm, in a new directory.
# makoto-wasm reads Kamotsu.toml with the modules of toolchain/certify.
set -eu
if [ "$#" -lt 2 ]; then echo "usage: build.sh COMPILER NEW_DIRECTORY [PROGRAM ...]" >&2; exit 2; fi
compiler=$1
out=$2
shift 2
[ "$#" -gt 0 ] || set -- makoto-wasm makoto-wasm-cases
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tool=$here/../build-tool.sh
certify=$here/../certify
mkdir "$out"
interpreter="$here/wasm_vec $here/wasm_fault $here/wasm_num $here/wasm_module $here/wasm_body $here/wasm_fuel $here/wasm_load $here/wasm_exec $here/wasm_run"
common="bytes utf8 byte_index sha256 hex decimal little_endian"
files="fs file_args file_buffer file_snapshot path directory"
for program do
    case "$program" in
        makoto-wasm)
            manifest="$here/../base/diag"
            for name in text value codes names semver schema toml report manifest; do manifest="$manifest $certify/cert_$name"; done
            # The paths have no spaces that the programs do not have too.
            sh "$tool" "$compiler" "$here/main.mkt" "$out/$program" --tests "$out/$program-test" --host \
                --std "$common $files unicode" -- $interpreter "$here/wasm_generator" "$here/wasm_files" $manifest ;;
        makoto-wasm-cases)
            sh "$tool" "$compiler" "$here/cases.mkt" "$out/$program" --std "$common $files" -- $interpreter "$here/wasm_case" ;;
        makoto-wasm-bench)
            sh "$tool" "$compiler" "$here/bench.mkt" "$out/$program" --std "$common $files" -- $interpreter ;;
        *) echo "build.sh: unknown program $program" >&2; exit 2 ;;
    esac
done
