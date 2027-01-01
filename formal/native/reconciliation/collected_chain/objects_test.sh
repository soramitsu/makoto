#!/bin/sh
# usage: objects_test.sh
# Run qualify_collected.sh --objects on synthetic links. The retained Rust
# and C sources are not in the repository, so short texts and small links
# take their place, and a shell script answers as clang. A copy of the
# driver, its plan and the package collected_chain gets the digests of these
# stand-ins. Nothing else in the copy differs. The test says nothing about
# the measured links or about a real compiler.
#
# Needs Apple clang, jq, MAKOTO_DRIVER, and KAMOTSU or finished builds in
# MACHO_IMAGE and STUDY_REPORTS. OBJECTS_WORK names a new folder that is kept.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
readers=$(CDPATH='' cd -- "$here/.." && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
: "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}"
finished=
if [ -n "${OBJECTS_WORK:-}" ]; then
    mkdir "$OBJECTS_WORK"
    work=$(CDPATH='' cd -- "$OBJECTS_WORK" && pwd -P)
    trap 'status=$?; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/objects.XXXXXXXX")
    trap 'status=$?; rm -rf "${work:?}"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
    work=$(CDPATH='' cd -- "$work" && pwd -P)
fi
trap 'exit 1' HUP INT TERM
fail() { echo "objects: $1" >&2; exit 1; }
digest() { shasum -a 256 "$1" | cut -c1-64; }
# repin FILE OLD NEW ; replace one digest that stands in the file once.
repin() {
    [ "$(grep -o "$2" "$1" | wc -l)" -eq 1 ] || fail "expected one digest $2"
    sed "s/$2/$3/" "$1" >"$work/repinned"
    cp "$work/repinned" "$1"
}
cd "$work"
mkdir tools evidence prepared
built() {
    src=$readers/$1
    if [ "$1" = image ]; then src=$readers/../image; fi
    mkdir "tools/$1.build"
    cp -R "$src/src" "$src/Kamotsu.toml" "tools/$1.build/"
    "${KAMOTSU:-kamotsu}" --package "tools/$1.build" build >&2
}
if [ -z "${MACHO_IMAGE:-}" ]; then built image; MACHO_IMAGE=$work/tools/image.build/target/debug/image; fi
if [ -z "${STUDY_REPORTS:-}" ]; then
    built study_reports
    STUDY_REPORTS=$work/tools/study_reports.build/target/debug/study_reports
fi
for name in path_controls grouped_source segment_files; do
    sh "$readers/../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$readers/$name" "$work/tools/$name" >&2
done
export MACHO_IMAGE STUDY_REPORTS
export PATH_CONTROLS="$work/tools/path_controls" GROUPED_SOURCE="$work/tools/grouped_source"
export SEGMENT_FILES="$work/tools/segment_files"

# assembly KIND ADDEND ; the text of one link.
assembly() {
    echo '.text'
    constant=1
    if [ "$1" = chain ]; then constant=2; fi
    body() { printf '.p2align 2\n.globl %s\n%s:\n' "$1" "$1"; }
    body _main; printf '    mov w0, #0\n    ret\n'
    body _fixture_4main6corpus3ffi12record_batch
    printf '    bl _makoto_23niue_fee_reconciliation_14reconciliation_record_batch\n    ret\n'
    body _makoto_23niue_fee_reconciliation_14reconciliation_record_batch
    printf '    add x0, x0, #%s\n    ret\n' "$((constant+$2))"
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
source=evidence/niuepay-vector
for kind in chain slices; do
    mkdir -p "$source/$kind" "$source-rebuild/$kind"
    linked "prepared/$kind" "$kind" 0
    cp "prepared/$kind" "$source/$kind/measure"
    # The second build has the same sections in another file.
    { cat "prepared/$kind"; echo; } >"$source-rebuild/$kind/measure"
    for part in oracles.rs selfcheck.rs timing.rs; do echo "$part of both links" >"$source/$kind/$part"; done
    echo "main.rs of $kind" >"$source/$kind/main.rs"
done

# The copy of the driver with the digests of the stand-ins.
farm=$work/farm/formal/native/reconciliation
mkdir -p "$farm/study_reports" "$farm/image_fields" "$work/farm/$bench"
cp "$readers/qualify_collected.sh" "$readers/ask_checker.sh" "$farm/"
cp "$readers/study_reports/plan.json" "$farm/study_reports/"
cp "$readers/image_fields/links.sha256" "$farm/image_fields/"
cp "$root/$bench/blocked.h" "$work/farm/$bench/"
mkdir "$farm/collected_chain"
cp -R "$here/src" "$here/Kamotsu.toml" "$farm/collected_chain/"
repin "$farm/qualify_collected.sh" 41930ec098fd8b8d4d531bd22d15e8990cfc7ccc5668a635fe8fd79f7c51e306 "$(digest emitted)"
repin "$farm/qualify_collected.sh" c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 "$(digest grouped)"
pins=$farm/collected_chain/src/rebuild.mkt
repin "$pins" c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 "$(digest grouped)"
repin "$pins" 1e3c0a8aebb40489160e4dd2378d9af81560c05340c88843e95dd9a56ca0e96d "$(digest prepared/kernel.o)"
repin "$pins" 9e5ed0892610d08f1a4675a9a7662d32065998cd4ee962cd79e9ad45e9aa5e96 "$(digest "$source/chain/oracles.rs")"
repin "$pins" f603fdbc75e29f8aee87b1c8f0a1b75d2d1ae51803971ccd1769c54d4ef1b2cd "$(digest "$source/chain/selfcheck.rs")"
repin "$pins" b04d064a35269e89ef6a2b6c0290e2bfe4ef26ece08e13077ab42f2ea1c6681e "$(digest "$source/chain/timing.rs")"
repin "$pins" efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45 "$(digest "$source/chain/main.rs")"
repin "$pins" 558543d5244f7b1804a7f2ad04bbc61366b630e91acc33246a056436497edb9d "$(digest "$source/slices/main.rs")"
jq --arg chain "$(digest "$source/chain/measure")" --arg slices "$(digest "$source/slices/measure")" \
    --arg chain2 "$(digest "$source-rebuild/chain/measure")" --arg slices2 "$(digest "$source-rebuild/slices/measure")" \
    '.images=[{slices:$slices,chain:$chain},{slices:$slices2,chain:$chain2}]' "$farm/study_reports/plan.json" >replaced
cp replaced "$farm/study_reports/plan.json"
sh "$readers/../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$farm/collected_chain" "$work/tools/joins" >&2

# The compiler checks its command and its folder.
mkdir compilers
cat >compilers/clang <<'P'
#!/bin/sh
if [ "$*" = --version ]; then printf 'stand-in clang "1"\nsecond line\n'; exit 0; fi
[ "$*" = '-std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -c kernel.c -o kernel.o' ] || exit 9
cmp -s kernel.c "$OBJECTS_PREPARED/../grouped" || exit 9
cp "$OBJECTS_PREPARED/kernel.o" kernel.o
P
# The archived Rust driver is never linked again.
printf '#!/bin/sh\necho "rustc was started" >&2\nexit 9\n' >compilers/rustc
chmod +x compilers/clang compilers/rustc
OBJECTS_PREPARED=$work/prepared
COLLECTED_CHAIN=$work/tools/joins
export OBJECTS_PREPARED COLLECTED_CHAIN
pair=compilers
# objects ; run the copied driver with the stand-in compiler.
objects() { PATH="$work/$pair:$PATH" "${BASH:-sh}" "$farm/qualify_collected.sh" --objects --evidence evidence; }

# The report repeats the version, the command, the inputs and both links.
objects >report 2>log || { cat log >&2; fail 'refused the stand-in links'; }
jq -n --arg kernel "$(digest grouped)" --arg object "$(digest prepared/kernel.o)" --arg oracles "$(digest "$source/chain/oracles.rs")" \
    --arg selfcheck "$(digest "$source/chain/selfcheck.rs")" --arg timing "$(digest "$source/chain/timing.rs")" \
    --arg first "$(digest "$source/chain/main.rs")" --arg second "$(digest "$source/slices/main.rs")" --slurpfile plan replaced '
    def inputs($main): {"kernel.c":$kernel,"oracles.rs":$oracles,"selfcheck.rs":$selfcheck,"timing.rs":$timing,
        "main.rs":$main,"kernel.o":$object};
    def link($kind;$main): {inputs:inputs($main),
        compiler:("clang -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -c kernel.c -o kernel.o"|split(" ")),
        images:{image_sha256:$plan[0].images[0][$kind],rebuild_sha256:$plan[0].images[1][$kind],whole_file_identical:false}};
    {versions:{clang:"stand-in clang \"1\""},chain:link("chain";$first),slices:link("slices";$second)}' >expected
jq '(.chain,.slices).images|={image_sha256,rebuild_sha256,whole_file_identical}' report >shown
cmp expected shown || fail 'different report'

# refused REASON ; no report and exactly this line among the messages.
refused() {
    code=0
    objects >out 2>why || code=$?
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
    for link in "$source/$kind/measure" "$source-rebuild/$kind/measure"; do
        cp "$link" kept
        linked "$link" "$kind" 7
        refused 'changed section __text'
        # The same sections in a file with another digest.
        { cat kept; echo; } >"$link"
        refused 'changed grouped image'
        cp kept "$link"
    done
    # Two exchanged builds have the same sections too.
    mv "$source/$kind/measure" moved
    mv "$source-rebuild/$kind/measure" "$source/$kind/measure"
    mv moved "$source-rebuild/$kind/measure"
    refused 'changed grouped image'
    mv "$source/$kind/measure" moved
    mv "$source-rebuild/$kind/measure" "$source/$kind/measure"
    mv moved "$source-rebuild/$kind/measure"
done

# The compiler itself.
mkdir other
pair=other
# edit COMMAND ; run this command in place of the compilation.
edit() {
    cp compilers/clang compilers/rustc other/
    { sed -n 1,2p compilers/clang; echo "$1"; } >other/clang
}
edit 'exit 1'
refused 'clang failed'
edit 'exit 0'
refused 'changed Mach object'
edit 'cp "$OBJECTS_PREPARED/kernel.o" kernel.o; echo changed >>timing.rs'
refused 'changed Mach object'
printf '#!/bin/sh\nexit 0\n' >other/clang
refused 'no version of clang'
pair=compilers
objects >again 2>log || { cat log >&2; fail 'refused the restored links'; }
cmp report again || fail 'different second report'
finished=yes
echo 'object tests passed'
