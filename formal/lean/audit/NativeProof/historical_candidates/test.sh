#!/usr/bin/env bash
# Compare a disposable build pinned to reduced fixtures with the independent
# cache inventory. Production has no flag to override the archive digests.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-candidate-fixture.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here"/{Kamotsu.toml,src} "$work/"
sed -f "$here/fixture/pins.sed" "$here/src/main.mkt" > "$work/src/main.mkt"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
export HISTORICAL_CANDIDATES="$work/target/debug/historical_candidates"
cp -R "$here/fixture" "$work/input"
cd "$work/input"
mkdir -p lean/Makoto/Proof packages/sha2/proofs/deep
for module in Auto Seq SeqSimp Termination Word WordSimp; do
    printf 'module %s\n' "$module" > "lean/Makoto/Proof/$module.lean"
done
for name in norito sha2 simdutf8; do
    mkdir -p "packages/$name"
    printf '[package]\nname = "%s"\n' "$name" > "packages/$name/Kamotsu.toml"
done
printf '%s\r\n' 'preamble' \
    '-- @goal frame::seal_frame#s30.postcondition.1 sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb' \
    'exact h  ' '' \
    '-- @goal frame::@example11#d.example.1 sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc' \
    'decide' '    ' > packages/sha2/proofs/deep/frame.proof

seed() {
    bash "$here/../historical_lean_candidates.sh" --native native.json --old old.json --recent recent.json \
        --packages packages --lean-sources lean --cache "$1"
}
seed valid > report
grep -qx 'Prepared 5 untrusted candidates and left 3 goals for Saniwa production.' report
(cd valid && shasum -a 256 -c ../cache.sha256)
[[ $(find valid -type f | wc -l) -eq 14 ]] || exit 1
[[ $(find valid -type f -links 4 | wc -l) -eq 12 ]] || exit 1
[[ $(find valid -type f -links 1 | wc -l) -eq 2 ]] || exit 1

refuse() {
    if seed "$1" > report 2> error; then
        echo 'Accepted an existing cache, missing input or modified archive' >&2
        exit 1
    fi
    [[ ! -s report && -s error ]] || exit 1
    [[ ! -e invalid && ! -L invalid ]]
}
refuse valid
ln -s absent dangling
refuse dangling
[[ -L dangling && ! -e absent ]] || exit 1
for file in native.json old.json recent.json old.evidence/* recent.evidence/*; do
    cp "$file" saved
    printf x >> "$file"
    refuse invalid
    mv saved "$file"
done
for file in packages/norito/Kamotsu.toml lean/Makoto/Proof/Termination.lean; do
    mv "$file" saved
    refuse invalid
    mv saved "$file"
done
(cd valid && shasum -a 256 -c ../cache.sha256 > /dev/null)
echo 'Reproduced 14 plan entries for five terms and rejected 12 altered inputs or destinations.'
