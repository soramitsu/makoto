#!/usr/bin/env bash
# Compile the actual canonical Rust writer, observe every Unicode scalar and
# check that the generated Lean table still matches the reviewed alphabet.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/runner/generate.sh"
source_dir="$root/crates/makoto-base/src"
cp "$source_dir/canon.rs" "$source_dir/digest.rs" "$here/runner/paths.txt" "$tmp/"

compile_writer() {
    "$NATIVE_PROOF_AUDIT" writer "$1" > writer.rs || {
        echo "Unrecognized Rust writer path or mutation site" >&2
        exit 1
    }
    cat "$here/runner/writer.rs" >> writer.rs
    rustc --edition=2021 -O writer.rs -o writer
}

compile_writer 0
./writer > observed
"$NATIVE_PROOF_AUDIT" table > generated || { echo "Incomplete Unicode traversal or escape table" >&2; exit 1; }
check_source CanonicalStringSource
if [[ $mutations = 1 ]]; then
    for mutation in 1 2 3; do
        compile_writer "$mutation"
        if ./writer > observed 2> observed.err &&
            "$NATIVE_PROOF_AUDIT" table > changed && cmp -s generated changed; then
            echo "Unobserved string-writer mutation $mutation" >&2
            exit 1
        fi
    done
fi
echo "Checked all 1,112,064 Unicode scalar values with the compiled Rust writer."
