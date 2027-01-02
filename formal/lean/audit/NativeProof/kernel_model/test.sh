#!/usr/bin/env bash
# Exercise both layouts of the Makoto pin and their refusal cases.
# With --archives also check both host objects and independently lower
# both kernel sources. FRONT names a build of toolchain/front/main.mkt.
# Set MAKOTOC to check the current kernel through the audit launcher too.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --archives ]]; then
    echo "usage: $0 [--archives]" >&2
    exit 2
fi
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
if [[ -n ${MAKOTOC:-} ]]; then
    . "$here/../production/tools.sh"
    production_kernel_core "$work/current.core"
    cmp "$core" "$work/current.core"
    echo 'The kernel emitted by the supplied compiler matches the reviewed Core.'
fi
printf 'const AUDITED: [u8; 64] = b"%s";\n' "$digest" > "$work/makoto"
printf 'const AUDITED: [u8;64] =\n    b"%s";\n' "$digest" > "$work/multiline"
for form in makoto multiline; do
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
    { printf 'r#"'; cat "$pin"; echo '"#;'; } > "$work/pin"
    refuse candidate "$work/pin"
    cat "$pin" "$pin" > "$work/pin"
    refuse candidate "$work/pin"
done
cat "$work/makoto" "$work/multiline" > "$work/pin"
refuse candidate "$work/pin"
cat "$work/multiline" "$work/makoto" > "$work/pin"
refuse candidate "$work/pin"
printf 'const AUDITED_CORE_DIGEST: [u8;2] = b"12";\n' > "$work/other-name"
cat "$work/makoto" "$work/other-name" > "$work/pin"
refuse candidate "$work/pin"
cat "$work/other-name" "$work/makoto" > "$work/pin"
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
echo 'Read both Makoto layouts and refused every changed pin.'

if [[ $# == 1 ]]; then
    # The two revisions carry the same host format but different Core pins.
    # No checkout or temporary source file is needed for either revision.
    blob() {
        git -C "$root" --no-replace-objects cat-file blob "$1:crates/kamotsu/src/native_proof/kernel.rs"
    }
    old=d049ba5efbd9b0e7f837b645bf3caf30cdea07438f23aa91cbcb56937ea90657
    last=b8d5510453523f5f4c27e178952c3f75f71b231eb873d95938fa2f27dfafc49d
    old_hash=940db309c8441733487d083352e0ab19d035977698c8a0188cb98d4805b80135
    last_hash=d08fe4dde448a0c9e26987802d30f1c93241695efbaa95a07e3ba6b040d74732
    blob "$old" | "$KERNEL_MODEL" archive-pin "$old_hash" > "$work/old.mkt"
    blob "$last" | "$KERNEL_MODEL" archive-pin "$last_hash" > "$work/last.mkt"
    grep -Fxq 'const AUDITED: [u8;64] = b"35206dc8d79181cc94530134a50e351600455515041b3d8b0393482498aff0c8";' "$work/old.mkt"
    read_pin pinned "$work/last.mkt"
    refuse pinned "$work/old.mkt"
    read_pin candidate "$work/old.mkt"
    for first in old last; do
        cat "$work/$first.mkt" "$work/makoto" > "$work/pin"
        refuse candidate "$work/pin"
        cat "$work/makoto" "$work/$first.mkt" > "$work/pin"
        refuse candidate "$work/pin"
    done
    reject_archive() {
        if "$KERNEL_MODEL" archive-pin "$1" > "$work/partial" 2> "$work/error"; then
            echo 'accepted an invalid archive binding' >&2
            exit 1
        fi
        [[ ! -s $work/partial && -s $work/error ]]
    }
    blob "$old" | reject_archive "$last_hash"
    blob "$last" | reject_archive "$old_hash"
    reject_archive "$old_hash" < /dev/null
    { blob "$old"; echo; } | reject_archive "$old_hash"

    if [[ -z ${FRONT:-} ]]; then
        KEEP=$work/front sh "$root/toolchain/front/check.sh" \
            "${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}" makotoc
        FRONT=$work/front/makotoc
    fi
    mkdir -p "$work/source/src"
    cat > "$work/source/Kamotsu.toml" <<'HEADER'
[package]
name = "native_arithmetic_kernel"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
HEADER
    for rev in "$last" "$old"; do
        git -C "$root" --no-replace-objects cat-file blob \
            "$rev:crates/kamotsu/src/native_proof/kernel.mkt" > "$work/source/src/main.mkt"
        "$FRONT" emit-core --std "$root/std" "$work/source" > "$work/$rev.frame"
    done
    cmp "$core" "$work/$last.frame"
    core=$work/$old.frame
    digest=35206dc8d79181cc94530134a50e351600455515041b3d8b0393482498aff0c8
    read_pin pinned "$work/old.mkt"
    refuse pinned "$work/last.mkt"
    echo 'Checked both archived hosts, both independently lowered kernels and both crossed pins.'
fi
