#!/usr/bin/env bash
# The digest reader on both declarations of the audited Core, and on changed
# ones. The stored program is the one that the maintainers reviewed.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/kernel-model.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${KERNEL_MODEL:-} ]]; then
    mkdir "$work/reader"
    cp -R "$here"/{Kamotsu.toml,src} "$work/reader/"
    "${KAMOTSU:-kamotsu}" --package "$work/reader" build >&2
    KERNEL_MODEL=$work/reader/target/debug/kernel_model
fi
core=$here/../scalar_sources/fixture/core.json
digest=db6860d9d492a2278cf94b849b62ee0dbff425b088c700edca29baa2206c5001
read_pin() {
    mkdir "$work/out"
    "$KERNEL_MODEL" "$1" "$core" "$2" "$here/Header.lean.in" "$work/out" > "$work/report"
    grep -Fq "sha256:$digest" "$work/report"
    rm -r "$work/out"
}
refuse() {
    mkdir "$work/out"
    if "$KERNEL_MODEL" "$1" "$core" "$2" "$here/Header.lean.in" "$work/out" > "$work/report" 2> "$work/error"; then
        echo "Accepted the pin of $2" >&2
        cat "$2" >&2
        exit 1
    fi
    grep -Fq 'Invalid Core framing, digest or executable kernel declaration' "$work/error"
    [[ ! -s $work/report && -z $(ls -A "$work/out") ]] || exit 1
    rm -r "$work/out"
}
current=$root/toolchain/nativeproof/np_audited.mkt
grep -Fxq "const AUDITED: [u8;64] = b\"$digest\";" "$current"
read_pin pinned "$current"
# The earlier host holds the same digest for as long as it exists.
earlier=$root/crates/kamotsu/src/native_proof/kernel.rs
if [[ -e $earlier ]]; then
    [[ $(grep -c "\"$digest\"" "$earlier") == 1 ]] || exit 1
    read_pin pinned "$earlier"
fi
printf 'const AUDITED: [u8; 64] = b"%s";\n' "$digest" > "$work/makoto"
printf 'const AUDITED_CORE_DIGEST: &str =\n    "%s";\n' "$digest" > "$work/rust"
for form in makoto rust; do
    pin=$work/$form
    read_pin pinned "$pin"
    sed 's/db6860d9/0b6860d9/' "$pin" > "$work/pin"
    refuse pinned "$work/pin"
    read_pin candidate "$work/pin"
    # Without one readable pin the candidate mode refuses as well.
    for edit in 's/db6860d9/db6860d/' 's/db6860d9/db6860d90/' 's/db6860d9/DB6860D9/' 's/db6860d9/gb6860d9/' \
        's/^/\/\/ /' 's/";/"/' 's/const //' 's/"/'"'"'/g'; do
        sed "$edit" "$pin" > "$work/pin"
        refuse candidate "$work/pin"
    done
    { echo '/*'; cat "$pin"; echo '*/'; } > "$work/pin"
    refuse candidate "$work/pin"
    { printf 'const TEXT: &str = r#"'; cat "$pin"; echo '"#;'; } > "$work/pin"
    refuse candidate "$work/pin"
    cat "$pin" "$pin" > "$work/pin"
    refuse candidate "$work/pin"
done
cat "$work/makoto" "$work/rust" > "$work/pin"
refuse candidate "$work/pin"
cat "$work/rust" "$work/makoto" > "$work/pin"
refuse candidate "$work/pin"
for edit in 's/64/32/' 's/ = b"/ = "/' 's/ = b"/ = b "/' 's/u8/i8/'; do
    sed "$edit" "$work/makoto" > "$work/pin"
    refuse candidate "$work/pin"
done
{ cat "$work/makoto"; echo 'const AUDITED: [u8;2] = b"12";'; } > "$work/pin"
refuse candidate "$work/pin"
{ echo 'const AUDITED: [u8;2] = b"12";'; cat "$work/makoto"; } > "$work/pin"
refuse candidate "$work/pin"
{ cat "$work/makoto"; echo '/* unclosed'; } > "$work/pin"
refuse candidate "$work/pin"
echo 'Read the reviewed digest from both declarations and refused every changed one.'
