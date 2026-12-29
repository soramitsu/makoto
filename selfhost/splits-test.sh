#!/bin/sh
# Recheck a released arithmetic class split proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/class-splits
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-class-splits.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        result=$(sha256sum < "$1")
    else
        result=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${result%% *}"
}
# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
sed 's/^fn split_plan(/pub fn split_plan(/;s/^fn component_plan(/pub fn component_plan(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focus::split_plan;
use focus::component_plan;
use claim::matches_statement;
use files::argument;
use files::read_file;
use files::bytes_equal;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut sample: Vec<u8> = vec_new();
    if !argument(4, &mut sample) { return 2; }
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    if bytes_equal(&sample, b"lex") {
        return inspect(&s, &evidence, &mode, b"sha256:e090859c4091018805cfa0ae0cd6a8418958dc5a1b742bf36d8b8a8ad2d57b39", b"sha256:e7934fee3abab4f230a0574133f0c2ec8bb21a79f331379660a52671d89ec696", b"lex::skip#s7.termination.1");
    }
    if bytes_equal(&sample, b"number") {
        return inspect(&s, &evidence, &mode, b"sha256:e090859c4091018805cfa0ae0cd6a8418958dc5a1b742bf36d8b8a8ad2d57b39", b"sha256:3f2f059087a113244becaef1abbd20afdaa4b5755b93add48793c1cda9154c10", b"number::number_read#s72.invariant_preserved.1");
    }
    if bytes_equal(&sample, b"load") {
        return inspect(&s, &evidence, &mode, b"sha256:e090859c4091018805cfa0ae0cd6a8418958dc5a1b742bf36d8b8a8ad2d57b39", b"sha256:5531a2b6ff8645e88c1f417edd73a9aec2ba0ffb40d1bb2bcd571d5f8145ebba", b"resolver::resolver_load#s113.overflow.1");
    }
    if bytes_equal(&sample, b"decimal") {
        return inspect(&s, &evidence, &mode, b"sha256:e090859c4091018805cfa0ae0cd6a8418958dc5a1b742bf36d8b8a8ad2d57b39", b"sha256:835af3a60a814762f7d16d626c96e256eb28b7e64e4c0bce1c4609b66fb4e616", b"files::put_decimal#s32.postcondition.1");
    }
    if bytes_equal(&sample, b"lemma") {
        return inspect_pair(&s, &evidence, &mode, b"sha256:8f2686a6d02dd68dabee78a18567c1afb74fc882f8020e9956f479c0a295ea98", b"sha256:f1702565c51df926037f76ec920578fb797f9b52fef00fc78aaee0bc8fa75e85", b"compiler::lemma_body#s8.termination.1");
    }
    if bytes_equal(&sample, b"catalog") {
        return inspect_pair(&s, &evidence, &mode, b"sha256:8f2686a6d02dd68dabee78a18567c1afb74fc882f8020e9956f479c0a295ea98", b"sha256:0aafca82e8d3a5229cf1aafb1860e21b1d79a6afffb7640d34e8c634168a73b3", b"catalog::verify_catalog#s26.termination.1");
    }
    2
}
fn inspect_pair(s: &[u8], cert: &[u8], mode: &[u8], base: &[u8], goal: &[u8], id: &[u8]) -> u8 uses io, alloc {
    if !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 13;
    if bytes_equal(&mode, b"original") { level = 12; }
    if bytes_equal(&mode, b"default") { level = 0; }
    let kind = receipt_kind(&s, &cert, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 21 { return 1; }
        let mut plan: Vec<u8> = vec_new();
        if !component_plan(&s, &mut plan) { return 1; }
        print_bytes(&plan);
    } else { print_uint(kind as u64); }
    0
}
fn inspect(s: &[u8], cert: &[u8], mode: &[u8], base: &[u8], goal: &[u8], id: &[u8]) -> u8 uses io, alloc {
    if !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 11;
    if bytes_equal(&mode, b"original") { level = 10; }
    let kind = receipt_kind(&s, &cert, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 20 { return 1; }
        let mut plan: Vec<u8> = vec_new();
        if !split_plan(&s, &mut plan) { return 1; }
        print_bytes(&plan);
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe

evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded "$label")
    if [ "$actual" != "$2" ]; then
        echo "Unexpected $label split result $actual for $3" >&2
        exit 1
    fi
}
check() {
    label=$1
    result=${6:-20}
    statement=$fixtures/$label.statement
    cert=$fixtures/$label.certificate
    [ "$(sha "$statement")" = "$2" ]
    [ "$(sha "$cert")" = "$3" ]
    "$probe" "$statement" "$cert" matrix "$label" > "$work/matrix"
    [ "$(sha "$work/matrix")" = "$4" ]
    [ "$("$probe" "$statement" "$cert" original "$label")" = 1 ]
    [ "$("$probe" "$statement" "$cert" expanded "$label")" = "$result" ]
    if [ "$result" = 21 ]; then
        [ "$("$probe" "$statement" "$cert" default "$label")" = 1 ]
        evidence "$(sed 's/"arithmetic_classes","arithmetic_classes"/"grounded","arithmetic_classes"/' "$cert")" 1 left-selector
        evidence "$(sed 's/"arithmetic_classes","arithmetic_classes"/"arithmetic_classes","grounded"/' "$cert")" 1 right-selector
        evidence "$(sed 's/"arithmetic_classes"/"unknown"/' "$cert")" 0 unknown-selector
    fi
    prefix=$(sed 's/\[\[.*$//' "$cert")
    # Remove an active coefficient in every branch, including each
    # one-row contradiction. A rescaling remains a valid certificate.
    body=$(sed 's/^.*\[\[//;s/\]\]}$//' "$cert")
    twice=$(printf '%s' "$body" | tr '1' '2')
    evidence "${prefix}[[$twice]]}" "$result" rescale
    i=1
    while [ "$i" -le "$5" ]; do
        changed=$(printf '%s' "$body" | awk -F '\\],\\[' -v i="$i" 'BEGIN{OFS="],["} {if(!sub(/1/, "0", $i)) exit 1; print}')
        evidence "${prefix}[[$changed]]}" 0 "leaf $i"
        i=$((i+1))
    done
    reversed=$(printf '%s' "$body" | awk -F '\\],\\[' '{for(i=NF;i>0;i--) printf "%s%s",$i,(i>1?"],[":"")}')
    evidence "${prefix}[[$reversed]]}" 0 reversed
    evidence "${prefix}[[$body],[1]]}" 0 extra
    evidence "${prefix}[[1]]}" 0 truncated
    evidence "${prefix}[[1],[$body]]}" 0 prefixed
    evidence "${prefix}[[0],[$body]]}" 0 zero
    evidence "$(sed 's/}$//' "$cert")" 0 malformed
    evidence "$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")" 1 prepared
    evidence "$(sed 's/linear\/4/linear\/3/' "$cert")" 0 profile
}
check lex 80d135e0d0d8abb84335d1d4bbf79fdf81cc498a996e8fd7dfc85c62188658c5 e75c0f6f292533835bd7c6266968c2d66e5757bb075842f4401fd6f1ebe87d82 c86604c45a3f2979c89bfc933a89a846f47dd4a1e116cf68d85808c115e2ef31 19
check number 915665287ae372f782f3ba718c038412c246c4f568f52a27b9ef81bc818a0c4b 183c7c3a22cfcf70904702499d4ef667041091703a9f7f29939515c7af3ed1ba 51ef2c1cc0342cbfb06a62dc147d3690fd7a10cc6aaea44f3fa45975f4bd4046 15
check load 6ee59c97991eb0e6d12a97df156a7bfc4babf6fb5c04182d0bd9182c339410e2 c3a396911fcebff96d0257e5cf54d35eaa48a59252e9052cae7c0abb68da5a75 705bb1608259c632ed31f52d5d38baf3e79e7c61c86387cb0928e878622aed16 7
check decimal 1bf1191f6d97baec1e388bc9172700cb62e2aafc820a666c6ac25352179ecbd7 c04e1481b62edb1e2d4ac23b5a1ac4e6b16a54389807f820ee8f5e0748e33696 f5b665660969f6e9f6fb631d53b4b03a0b2e87b4054b475c8a8c36e1004e23a4 3
echo "Class split replay passed, including all 44 leaves and every signed matrix cell."
check lemma 82b144970788e9cebf10b2b75ea10d4a0ea4889e9b899b64166ea93e35654135 04fb07872e9d98778316893bd5ce0e581a8f1ac1f5bfa501719580f110b17855 9eba38a3b6e0634061dba0afff8e5cb51473f2fcae6e7f8e99219be5044eb846 9 21
check catalog cf7161925c6ea489445aae3f5ecc39133541916a9c5640178ce997b32a47ee69 729be7e6337bb8a3b5ac47915eabdd7db6e1b82bc9155b6b757487b2d0b32472 a3b00ad02fa82f13b973dae4c5fa063df3bfbe6eb5a9973d86e3e4ddc6bbd34f 8 21
echo "Paired class replay passed, including 17 leaves and 64,368 signed matrix cells."
