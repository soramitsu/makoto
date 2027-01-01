#!/usr/bin/env bash
# Compare the production C emitter to the independent arithmetic reference.
# Never compile or execute the emitted C.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--mutations] [--lean-bin PATH]"; }
lean=lean
action=check
while (( $# )); do
    case "$1" in
        --mutations) action=mutations; shift ;;
        --lean-bin)
            [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
            lean=$(cd "$2" && pwd -P)/lean
            shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/wide-division.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
templates=$here/wide_division
if [[ -z ${WIDE_DIVISION:-} ]]; then
    mkdir "$work/reader"
    cp -R "$templates"/{Kamotsu.toml,src} "$work/reader/"
    "${KAMOTSU:-kamotsu}" --package "$work/reader" build >&2
    WIDE_DIVISION=$work/reader/target/debug/wide_division
elif [[ $WIDE_DIVISION != /* ]]; then WIDE_DIVISION=$PWD/$WIDE_DIVISION; fi

# Emit complete translation units through the compiler front end and the C
# emitter. These are compiler observations only.
. "$here/production/tools.sh"
production_makotoc
production_emitter
cd "$work"
for ty in u128 i128; do
    while read -r name expression; do
        package=$work/packages/$ty-$name
        production_package "$package" wide
        printf 'fn probe(a: %s, b: %s) -> bool { %s }\nfn main() -> u8 { if probe(17, 3) { 1 } else { 0 } }\n' \
            "$ty" "$ty" "$expression" > "$package/src/main.mkt"
        "$MAKOTOC" emit-core --std "$root/std" "$package" > "$package/core"
        "$CORE_EMIT_C" "$package/core" > "$ty-$name-Checked.c"
        "$CORE_EMIT_C" "$package/core" --release > "$ty-$name-Release.c"
    done <<'PROBES'
none a == b
div a / b == a
rem a % b == a
pair a / b == a % b
PROBES
done
shopt -s dotglob nullglob
units=(*.c)
[[ ${#units[@]} == 16 ]] || { echo 'wrong translation unit inventory' >&2; exit 1; }
"$WIDE_DIVISION" "$action" "$templates/division.c.in" "$templates/edits.json"

cp "$here/../../lean-toolchain" .
pin=$(<lean-toolchain)
version=$("$lean" --version)
[[ $version == "Lean (version ${pin##*:v},"* ]] ||
    { echo "unexpected Lean version $version" >&2; exit 1; }
digest=$("$WIDE_DIVISION" contract "$templates/contract.lean.in" "$here/../WideDivision.lean")
"$lean" -DwarningAsError=true WideDivisionAudit.lean
echo "Lean model SHA-256 $digest"
