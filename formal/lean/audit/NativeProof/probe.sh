# Sourced by the standalone probes. Every check works in its own private
# directory.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/proof-probe.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
# PROOF_PROBE names a finished program of the probes package.
probe=${PROOF_PROBE:-}
if [ -z "$probe" ]; then
    cp -R "$here/probes/src" "$here/probes/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    probe=$work/target/debug/proof_probe
fi

compile_defs() {
    "$lean" -Dlinter.unusedVariables=false -o MakotoPkg/Defs.olean MakotoPkg/Defs.lean
}

# The private work directory takes precedence over the audit library.
check_lean() {
    lean=$(cd "$formal" && lake env which lean)
    checker=$(cd "$formal" && lake env which leanchecker)
    # leanchecker invokes lean again from the disposable package directory.
    export PATH="${lean%/*}:$PATH"
    export LEAN_PATH="$work:${LEAN_PATH:-$formal/.lake/build/lib/lean}"
    compile_defs
    "$lean" -DwarningAsError=true -o "$1.olean" "$1.lean"
    "$checker" "$1"
}
