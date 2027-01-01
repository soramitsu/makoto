# Shared by the literal and frame checksum audits. Keep generated definitions
# and audit object files out of the package and the checked-in Lean tree.
: "${root:?}"
formal=$root/formal/lean
checker=$formal/audit/Norito/checksum
work=$(mktemp -d)
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/audit/Norito"
defs=$work/MakotoPkg/Defs.lean

checksum_build() {
    mkdir -p "$work/checker"
    cp -R "$checker/src" "$checker/Kamotsu.toml" "$work/checker/"
    "${KAMOTSU:-kamotsu}" --package "$work/checker" build >&2
}

checksum_read() {
    "$work/checker/target/debug/norito_checksum" "$@"
}

checksum_prepare() {
    (cd "$formal" && lake build --wfail Makoto.Crc64Fold Makoto.Proof.Word "$@") >&2
    LEAN_PATH=$work:$formal/.lake/build/lib/lean
    export LEAN_PATH
}

checksum_lean() {
    (cd "$formal" && lean -DwarningAsError=true "$@")
}

checksum_module() {
    checksum_lean -o "$work/audit/Norito/$1.olean" "audit/Norito/$1.lean"
}

checksum_replay() {
    (cd "$formal" && leanchecker "audit.Norito.$1")
}

# CHECKSUM_DEFINITIONS names a program that definitions/build.sh made. Without
# it the program is built with makoto-seed from MAKOTO_TOOLS.
checksum_definitions() {
    package=$(CDPATH='' cd "$1" && pwd -P)
    mkdir -p "$work/MakotoPkg"
    generator=${CHECKSUM_DEFINITIONS:-$work/definitions}
    if [ ! -x "$generator" ]; then
        sh "$checker/definitions/build.sh" "${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed" "$generator" >&2 || return 1
    fi
    "$generator" "$root/std" "$package" > "$defs" || return 1
    checksum_lean -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 \
        -R "$work" -o "$work/MakotoPkg/Defs.olean" "$defs"
}
