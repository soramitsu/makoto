#!/usr/bin/env bash
# Synthetic records exercise classification only. No fixture verifier runs.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paired-reader.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${PAIRED_SOURCES:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    PAIRED_SOURCES=$work/target/debug/paired_sources
fi
prepare() {
    cp -R "$here/fixture" "$work/$1"
    cd "$work/$1"
    cp native.json native.ofuda
    cp lean.json lean.ofuda
    "$PAIRED_SOURCES" sample "$PWD" model model
}
check() {
    "$PAIRED_SOURCES" compare "$PWD" model model native.evidence lean.evidence controls selectors
}
reject() {
    if check > summary 2> error; then
        echo 'Accepted altered cross-profile input' >&2
        exit 1
    fi
    [[ ! -s summary && ! -e selectors.json ]] || exit 1
    grep -q 'Cross-profile verification' error
}
prepare correct
check > summary
cmp selectors.json expected.json
grep -qx 'Independently verified 3 identical ordered source obligations.' summary
prepare swapped
cp native.events lean.events
reject
prepare changed
printf '\n' >> model
reject
prepare altered-evidence
printf '\n' >> lean.evidence/cf5a45bd3a1f6d7137d6828be291103817bb7437c067a52b56a754b48368a1a4
reject
n=0
for edit in 's/"status":"proved"/"status":"open"/' 's/"core":"core"/"core":"other"/' \
    's/"Quot.sound"/"extra"/' 's/"assumptions":\[\]/"assumptions":["extra"]/' \
    's/"id":"demo::z"/"id":"demo::a"/'; do
    # Recompute the model event so the changed bytes reach the comparison.
    n=$((n+1))
    prepare "mutation-$n"
    sed "$edit" lean.json > lean.ofuda
    digest=$({ printf 'makoto.ofuda.v1\0'; cat lean.ofuda; } | shasum -a 256 | cut -d' ' -f1)
    printf '{"kind":"verify","ofuda":"sha256:%s","outcome":"accepted"}\n' "$digest" > lean.events
    reject
done
echo 'Matched the mixed proof report and rejected eight altered inputs.'
