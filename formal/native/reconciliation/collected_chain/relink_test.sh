#!/bin/sh
# usage: relink_test.sh
# Run qualify_collected.sh --relink on synthetic links. The retained Rust
# and C sources are not in the repository, so short texts and small links
# take their place, and two shell scripts answer as clang and rustc. A copy
# of the driver, its plan and the package collected_chain gets the digests
# of these stand-ins. Nothing else in the copy differs. The test says
# nothing about the measured links or about a real compiler.
#
# Needs Apple clang, jq, xxd, MAKOTO_DRIVER, and KAMOTSU or finished builds in
# MACHO_IMAGE, TIMED_CLOSURE, BATCH_ADAPTER and STUDY_REPORTS. RELINK_WORK
# names a new folder that is kept.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
readers=$(CDPATH='' cd -- "$here/.." && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
: "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}"
finished=
if [ -n "${RELINK_WORK:-}" ]; then
    mkdir "$RELINK_WORK"
    work=$(CDPATH='' cd -- "$RELINK_WORK" && pwd -P)
    trap 'status=$?; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/relink.XXXXXXXX")
    trap 'status=$?; rm -rf "${work:?}"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
    work=$(CDPATH='' cd -- "$work" && pwd -P)
fi
trap 'exit 1' HUP INT TERM
fail() { echo "relink: $1" >&2; exit 1; }
digest() { shasum -a 256 "$1" | cut -c1-64; }
bytes() { xxd -r -p "$1"; }
# repin FILE OLD NEW ; replace one digest that stands in the file once.
repin() {
    [ "$(grep -o "$2" "$1" | wc -l)" -eq 1 ] || fail "expected one digest $2"
    sed "s/$2/$3/" "$1" >"$work/repinned"
    cp "$work/repinned" "$1"
}
cd "$work"
mkdir tools evidence prepared
if [ -z "${MACHO_IMAGE:-}" ] || [ -z "${TIMED_CLOSURE:-}" ] || [ -z "${BATCH_ADAPTER:-}" ] ||
   [ -z "${STUDY_REPORTS:-}" ]; then
    for name in image timed_closure batch_adapter study_reports; do
        src=$readers/$name
        if [ "$name" = image ]; then src=$readers/../image; fi
        mkdir "tools/$name.build"
        cp -R "$src/src" "$src/Kamotsu.toml" "tools/$name.build/"
        "${KAMOTSU:-kamotsu}" --package "tools/$name.build" build >&2
    done
    MACHO_IMAGE=$work/tools/image.build/target/debug/image
    TIMED_CLOSURE=$work/tools/timed_closure.build/target/debug/timed_closure
    BATCH_ADAPTER=$work/tools/batch_adapter.build/target/debug/batch_adapter
    STUDY_REPORTS=$work/tools/study_reports.build/target/debug/study_reports
fi
for name in path_controls grouped_source segment_files; do
    sh "$readers/../selfhost.sh" --ordinary "$MAKOTO_DRIVER" "$readers/$name" "$work/tools/$name" >&2
done
export MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER STUDY_REPORTS
export PATH_CONTROLS="$work/tools/path_controls" GROUPED_SOURCE="$work/tools/grouped_source"
export SEGMENT_FILES="$work/tools/segment_files"

# The modeled closure of the timed_closure tests and the adapter of the
# batch_adapter tests, with calls to the functions of this link. The batch
# has a fixed frame of 112 bytes, so the driver needs no scalar fallback.
sed -n "/<<'WORDS'\$/,/^WORDS\$/p" "$readers/timed_closure/test.sh" | sed '1d;$d' | tr -s ' \n' '\n\n' >words
[ "$(grep -c '^[0-9a-f]\{8\}$' words)" = 281 ] || fail 'different modeled closure'
bytes "$readers/batch_adapter/fixtures/after.hex" >adapter
[ "$(wc -c <adapter)" -eq 308 ] || fail 'different modeled adapter'
{ printf '\377\303\001\321'; head -c 724 /dev/zero; } >batch
# assembly KIND ADDEND ; the text of one link.
assembly() {
    echo '.text'
    constant=1
    if [ "$1" = chain ]; then constant=2; fi
    body() { printf '.p2align 2\n.globl %s\n%s:\n' "$1" "$1"; }
    body _main; printf '    mov w0, #0\n    ret\n'
    body _fixture_4main6corpus3runs_0B5_
    awk '{ if (NR == 281) print "    bl _fixture4core9panicking13assert_failedTyhE"
           else if ($1 ~ /^9400/) print "    bl _fixture_4main6corpus3ffi12record_batch"
           else print "    .long 0x" $1 }' words
    body _fixture_4main6corpus3ffi12record_batch
    printf '    .incbin "adapter", 0, 284\n    bl _makoto_23niue_fee_reconciliation_14reconciliation_record_batch\n'
    printf '    .incbin "adapter", 288, 20\n'
    body _fixture4core9panicking13assert_failedTyhE; printf '    brk #1\n'
    body _fixture_4main6corpus10ref_record; printf '    add x0, x0, #%s\n    ret\n' "$((constant+$2))"
    body _makoto_23niue_fee_reconciliation_14reconciliation_record_batch
    printf '    .incbin "batch"\n'
    body _after; printf '    ret\n'
}
# linked OUT KIND ADDEND
linked() {
    assembly "$2" "$3" >link.s
    /usr/bin/clang -arch arm64 -c link.s -o link.o
    /usr/bin/clang -arch arm64 link.o -o "$1" -Wl,-no_fixup_chains -Wl,-export_dynamic -Wl,-headerpad,0x800 2>/dev/null
}
cat >emitted <<'C'
static mk_s3 mk_fn7(const mk_slice_uint8_t *v0) {
    return mk_fn7(v0,1);
}
__attribute__((visibility("default"))) mk_s3 makoto_batch(mk_s1 *v0,
    uint64_t v1) {
    uint64_t v2 = v1;
    return mk_fn7(v0,
        v1,v2);
}
int last(void) { return 1; }
C
bench=crates/makoto-cgen/benchmarks/reconciliation
{
    sed -n 1,3p emitted
    cat "$root/$bench/blocked.h"
    echo
    sed -n 4,6p emitted
    echo '    return vector_batch(v0,v1,v2,v3,v4,v5,v6,v7,v8);'
    sed -n 9,10p emitted
} >grouped
echo 'compiled kernel' >prepared/kernel.o
mkdir -p evidence/niuepay-machine/collected
cp emitted evidence/niuepay-machine/collected/kernel.c
for kind in chain slices; do
    mkdir -p "evidence/niuepay-vector/$kind" "evidence/niuepay-vector-rebuild/$kind"
    linked "prepared/$kind" "$kind" 0
    cp "prepared/$kind" "evidence/niuepay-vector/$kind/measure"
    cp "prepared/$kind" "evidence/niuepay-vector-rebuild/$kind/measure"
    for part in oracles.rs selfcheck.rs timing.rs; do echo "$part of both links" >"evidence/niuepay-vector/$kind/$part"; done
    echo "main.rs of $kind" >"evidence/niuepay-vector/$kind/main.rs"
done

# The copy of the driver with the digests of the stand-ins.
farm=$work/farm/formal/native/reconciliation
mkdir -p "$farm/study_reports" "$farm/image_fields" "$work/farm/$bench"
cp "$readers/qualify_collected.sh" "$readers/ask_checker.sh" "$readers/Timed.lean.in" "$farm/"
cp "$readers/study_reports/plan.json" "$farm/study_reports/"
cp "$readers/image_fields/links.sha256" "$farm/image_fields/"
cp "$root/$bench/blocked.h" "$work/farm/$bench/"
mkdir "$farm/collected_chain"
cp -R "$here/src" "$here/Kamotsu.toml" "$farm/collected_chain/"
repin "$farm/qualify_collected.sh" 41930ec098fd8b8d4d531bd22d15e8990cfc7ccc5668a635fe8fd79f7c51e306 "$(digest emitted)"
repin "$farm/qualify_collected.sh" c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 "$(digest grouped)"
pins=$farm/collected_chain/src/rebuild.mkt
source=evidence/niuepay-vector
repin "$pins" c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 "$(digest grouped)"
repin "$pins" 1e3c0a8aebb40489160e4dd2378d9af81560c05340c88843e95dd9a56ca0e96d "$(digest prepared/kernel.o)"
repin "$pins" 9e5ed0892610d08f1a4675a9a7662d32065998cd4ee962cd79e9ad45e9aa5e96 "$(digest "$source/chain/oracles.rs")"
repin "$pins" f603fdbc75e29f8aee87b1c8f0a1b75d2d1ae51803971ccd1769c54d4ef1b2cd "$(digest "$source/chain/selfcheck.rs")"
repin "$pins" b04d064a35269e89ef6a2b6c0290e2bfe4ef26ece08e13077ab42f2ea1c6681e "$(digest "$source/chain/timing.rs")"
repin "$pins" efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45 "$(digest "$source/chain/main.rs")"
repin "$pins" 558543d5244f7b1804a7f2ad04bbc61366b630e91acc33246a056436497edb9d "$(digest "$source/slices/main.rs")"
# texts KIND ; print the digests of the text section and of the control.
texts() {
    "$MACHO_IMAGE" index "prepared/$1" >index
    jq -r '.sections[.text]|"\(.[4]) \(.[3])"' index >place
    read -r start size <place
    tail -c +"$((start+1))" "prepared/$1" | head -c "$size" >text
    printf '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","*_4main6corpus10ref_record"]' >names
    "$MACHO_IMAGE" code "prepared/$1" names >code
    jq -j '.[1][1]' code >control.hex
    bytes control.hex >control
    echo "$(digest text) $(digest control)"
}
batch=$(digest batch)
texts slices >found
read -r text control <found
repin "$pins" 95ab82ffdddcbb24ea1e43c5c05578cd04afb07a7a061ef382edad4377c48d44 "$text"
repin "$pins" 33e8f46e22dae499a1fcae832635998f09d51731ded88809836bae92f71cf550 "$control"
texts chain >found
read -r text control <found
repin "$pins" 927d787cb1d3115c8d1b633e31535abbf69246fc3b69884a05d69211a24ad9cd "$text"
repin "$pins" 8f3aec809a6cbe9f0454a175dae93fc1f0e8af638d24f00248f7881762a1aba8 "$control"
repin "$pins" f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d "$batch"
repin "$pins" 22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814 "$batch"
jq --arg chain "$(digest prepared/chain)" --arg slices "$(digest prepared/slices)" \
    '.images|=map({slices:$slices,chain:$chain})' "$farm/study_reports/plan.json" >replaced
cp replaced "$farm/study_reports/plan.json"

# The digest of the timed call, from jq and Apple's nm. The guard comes from
# the independent fixture of the adapter.
address() { nm prepared/chain | awk -v n="$1" '$3==n { print $1 }' >address.hex && printf '%d\n' "0x$(cat address.hex)"; }
start=$(address _fixture_4main6corpus3runs_0B5_)
wrapper=$(address _fixture_4main6corpus3ffi12record_batch)
panic=$(address _fixture4core9panicking13assert_failedTyhE)
printf '["*_4main6corpus3runs_0B5_"]' >names
"$MACHO_IMAGE" code prepared/chain names >code
jq -j '.[0][1]' code >closure.hex
bytes closure.hex >closure
"$TIMED_CLOSURE" lift closure "$start" "$wrapper" "$panic" "$readers/Timed.lean.in" 112 >lifted
# Python writes a space after each comma of these arrays.
jq -a '.expression' "$readers/batch_adapter/fixtures/after.json" | tr -d '\n' >expression
jq -a '.source' lifted | tr -d '\n' >model
jq -c '.report.calls' lifted | tr -d '\n' | sed 's/,/, /g' >calls
{ printf '['; cat expression; printf ', '; cat model; printf ', '; cat calls; printf ']'; } >harness
repin "$pins" 170fab9ad6d8ee93d3ba95ae72dbfbfad8afca3bdedf199b16d14288daa95cf9 "$(digest harness)"
# reader NAME ; build the copy of the package.
reader() {
    sh "$readers/../selfhost.sh" --ordinary "$MAKOTO_DRIVER" "$farm/collected_chain" "$work/tools/$1" >&2
}
reader joins

# The two compilers. Each one checks its command and its folder.
mkdir compilers
cat >compilers/clang <<'P'
#!/bin/sh
if [ "$*" = --version ]; then printf 'stand-in clang "1"\nsecond line\n'; exit 0; fi
[ "$*" = '-std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -c kernel.c -o kernel.o' ] || exit 9
cmp -s kernel.c "$RELINK_PREPARED/../grouped" || exit 9
cp "$RELINK_PREPARED/kernel.o" kernel.o
P
cat >compilers/rustc <<'P'
#!/bin/sh
if [ "$*" = --version ]; then echo 'stand-in rustc 1'; exit 0; fi
[ "$*" = '--edition=2021 --cfg inline_port --cfg thread_cpu -C opt-level=3 -C codegen-units=1 -C lto=fat -C link-arg=kernel.o main.rs -o measure' ] || exit 9
[ -s kernel.o ] && [ -s oracles.rs ] && [ -s selfcheck.rs ] && [ -s timing.rs ] || exit 9
[ "$(cat main.rs)" = "main.rs of ${PWD##*/}" ] || exit 9
cp "$RELINK_PREPARED/${PWD##*/}" measure
P
chmod +x compilers/clang compilers/rustc
RELINK_PREPARED=$work/prepared
COLLECTED_CHAIN=$work/tools/joins
export RELINK_PREPARED COLLECTED_CHAIN
pair=compilers
# relink [EVIDENCE] ; run the copied driver with the pair of compilers.
relink() { PATH="$work/$pair:$PATH" "${BASH:-sh}" "$farm/qualify_collected.sh" --relink --evidence "${1:-evidence}"; }

# The report repeats the versions, the commands, the inputs and the links.
relink >report 2>log || { cat log >&2; fail 'refused the stand-in links'; }
jq -n --arg chain "$(digest prepared/chain)" --arg slices "$(digest prepared/slices)" --arg batch "$batch" \
    --arg kernel "$(digest grouped)" --arg object "$(digest prepared/kernel.o)" --arg oracles "$(digest "$source/chain/oracles.rs")" \
    --arg selfcheck "$(digest "$source/chain/selfcheck.rs")" --arg timing "$(digest "$source/chain/timing.rs")" \
    --arg first "$(digest "$source/chain/main.rs")" --arg second "$(digest "$source/slices/main.rs")" '
    def inputs($main): {"kernel.c":$kernel,"oracles.rs":$oracles,"selfcheck.rs":$selfcheck,"timing.rs":$timing,
        "main.rs":$main,"kernel.o":$object};
    def link($file;$main): {images:[range(2)|{image_sha256:$file,rebuild_sha256:$file,function_sha256:$batch}],
        compiler:("clang -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -c kernel.c -o kernel.o"|split(" ")),
        linker:("rustc --edition=2021 --cfg inline_port --cfg thread_cpu -C opt-level=3 -C codegen-units=1 -C lto=fat -C link-arg=kernel.o main.rs -o measure"|split(" ")),
        inputs:inputs($main)};
    {versions:{clang:"stand-in clang \"1\"",rustc:"stand-in rustc 1"},chain:link($chain;$first),slices:link($slices;$second)}' >expected
jq '(.chain,.slices).images|=map({image_sha256,rebuild_sha256,function_sha256})' report >shown
cmp expected shown || fail 'different report'
jq -e '[.chain,.slices|.images[].whole_file_identical]==[true,true,true,true]' report >/dev/null || fail 'different links'

# refused REASON ; no report and exactly this line among the messages.
refused() {
    code=0
    relink >out 2>why || code=$?
    if [ "$code" != 1 ] || [ -s out ]; then fail "accepted: $1"; fi
    grep -Fxq "$1" why || { cat why >&2; fail "wrong reason instead of: $1"; }
}
for kind in chain slices; do
    for part in main.rs oracles.rs selfcheck.rs timing.rs; do
        cp "$source/$kind/$part" kept
        echo changed >>"$source/$kind/$part"
        refused 'wrong rebuild input'
        mv "$source/$kind/$part" moved
        refused 'invalid driver'
        ln -s "$work/kept" "$source/$kind/$part"
        refused 'invalid driver'
        mv -f kept "$source/$kind/$part"
    done
done
cp "$source/slices/timing.rs" kept
head -c 524289 /dev/zero >"$source/slices/timing.rs"
refused 'invalid driver'
cp kept "$source/slices/timing.rs"
machine=evidence/niuepay-machine/collected/kernel.c
echo '/* changed */' >>"$machine"
refused 'unexpected Makoto release'
head -c 65537 /dev/zero >"$machine"
refused 'invalid emitted C'
cp emitted "$machine"
echo changed >>prepared/kernel.o
refused 'changed Mach object'
echo 'compiled kernel' >prepared/kernel.o
for kind in chain slices; do
    cp "prepared/$kind" kept
    linked "prepared/$kind" "$kind" 7
    refused 'different linked instructions'
    head -c 4096 kept >"prepared/$kind"
    code=0
    relink >out 2>why || code=$?
    if [ "$code" != 1 ] || [ -s out ]; then fail 'accepted a shortened link'; fi
    # A link with the same code and another byte after its sections.
    { cat kept; echo; } >"prepared/$kind"
    relink >longer 2>log || { cat log >&2; fail 'refused a link with the same sections'; }
    jq -e --arg kind "$kind" --arg d "$(digest "prepared/$kind")" \
        '.[$kind].images|map([.whole_file_identical,.rebuild_sha256])==[[false,$d],[false,$d]]' longer >/dev/null ||
        fail 'different report of a longer link'
    cp kept "prepared/$kind"
    # Another retained link, first with other code, then only another file.
    for base in niuepay-vector niuepay-vector-rebuild; do
        linked "evidence/$base/$kind/measure" "$kind" 7
        refused 'changed section __text'
        { cat kept; echo; } >"evidence/$base/$kind/measure"
        refused 'unbound rebuild'
        cp kept "evidence/$base/$kind/measure"
    done
done
# The pins of the batch, the control and the timed call, each changed alone.
cp "$pins" kept.mkt
# changed NAME REASON ; build the changed pins and restore them.
changed() {
    reader "$1"
    COLLECTED_CHAIN=$work/tools/$1
    refused "$2"
    COLLECTED_CHAIN=$work/tools/joins
    cp kept.mkt "$pins"
}
zero=0000000000000000000000000000000000000000000000000000000000000000
sed "s/let batch = if chain { b\"$batch\" }/let batch = if chain { b\"$zero\" }/" kept.mkt >"$pins"
changed batch 'different Makoto batch'
repin "$pins" "$control" "$zero"
changed control 'different Rust control'
repin "$pins" "$(digest harness)" "$zero"
changed timed 'different timed call sites'

# The compilers themselves.
mkdir other
pair=other
# edit PROGRAM COMMAND ; run this command in place of the compilation.
edit() {
    cp compilers/clang compilers/rustc other/
    { sed -n 1,2p "compilers/$1"; echo "$2"; } >"other/$1"
}
edit clang 'exit 1'
refused 'clang failed'
edit rustc 'exit 1'
refused 'rustc failed'
edit clang 'exit 0'
refused 'changed Mach object'
edit rustc 'exit 0'
refused 'missing or indirect measure'
edit rustc 'ln -s "$RELINK_PREPARED/${PWD##*/}" measure'
refused 'missing or indirect measure'
edit rustc 'cp "$RELINK_PREPARED/${PWD##*/}" measure; echo changed >>timing.rs'
refused 'changed Mach object'
edit clang 'cp "$RELINK_PREPARED/kernel.o" kernel.o; echo changed >>timing.rs'
refused 'changed Mach object'
for name in clang rustc; do
    cp compilers/clang compilers/rustc other/
    printf '#!/bin/sh\nexit 0\n' >"other/$name"
    refused "no version of $name"
done
finished=yes
echo 'relink tests passed'
