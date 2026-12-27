# Sourced by the standalone probes. Run each compiler on files from the
# same private directory and use only the artifacts of this Cargo invocation.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/proof-probe.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
cp -R "$here/probes/src" "$here/probes/Kamotsu.toml" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
probe=$work/target/debug/proof_probe
lower=$root/crates/kamotsu/src/native_proof/lower.rs

library() {
    "$probe" library "$work/cargo.jsonl" "$1"
}

translator() {
    (cd "$root" && cargo build --locked --offline -p ukehi --message-format=json) > "$work/cargo.jsonl"
    ukehi=$(library ukehi)
    base=$(library makoto_base)
    cp "$lower" "$work/lower.rs"
    lower=$work/lower.rs
}

observe() {
    rustc --edition=2021 -Dwarnings "$work/observe.rs" --extern "ukehi=$ukehi" \
        -L "dependency=${base%/*}" -o "$work/observe"
    "$work/observe"
}

compile_defs() {
    "$lean" -Dlinter.unusedVariables=false -o MakotoPkg/Defs.olean MakotoPkg/Defs.lean
}

# The private work directory takes precedence over the audit library.
check_lean() {
    lean=$(cd "$formal" && lake env which lean)
    checker=$(cd "$formal" && lake env which leanchecker)
    # leanchecker invokes lean again from the disposable package directory.
    export PATH="${lean%/*}:$PATH"
    export LEAN_PATH="$work:$formal/.lake/build/lib/lean"
    compile_defs
    "$lean" -DwarningAsError=true -o "$1.olean" "$1.lean"
    "$checker" "$1"
}
