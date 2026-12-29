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

# Resolve exactly the one .rlib for each crate in this offline build.
(cd "$root" && cargo build --locked --offline --message-format=json \
    -p makoto-front -p makoto-cgen) > "$work/cargo.jsonl"
library() {
    jq -ser --arg name "$1" '
        [.[] | select(.reason=="compiler-artifact" and .target.name==$name)
         | .filenames[] | select(endswith(".rlib"))]
        | if length == 1 then .[0] else error("missing or ambiguous " + $name) end
    ' "$work/cargo.jsonl"
}
front=$(library makoto_front)
cgen=$(library makoto_cgen)
rustc --edition=2021 -Dwarnings "$here/wide_division.rs" \
    -L "dependency=${cgen%/*}/deps" --extern "makoto_front=$front" \
    --extern "makoto_cgen=$cgen" -o "$work/observe"
cd "$work"
./observe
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
