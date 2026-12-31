#!/bin/sh
# Replay the grouped proofs on the linked batch. With Z3 installed, ask
# every question again. The recorded answers cover the rest.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_proof
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
shell=${BASH:-sh}
cd "$dir"
gzip -dc "$fixtures/chain.gz" >chain
# Both links hold the same batch apart from the call at word 411.
{ head -c 1644 chain; printf '\013\000\000\224'; tail -c 40 chain; } >slices
digest() { openssl dgst -sha256 -r "$1" | cut -c1-64; }
test "$(digest chain)" = f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d
test "$(digest slices)" = 22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814
refused() {
    reason=$1
    shift
    status=0
    "$bin" "$@" >out 2>err || status=$?
    if test "$status" = 0; then echo "accepted: $reason" >&2; fi
    test "$status" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

echo prove >step
echo prove >entry
printf 'merge\nsuffix\nhead\n' >commit
"$bin" plan commit chain >commit-edits
ask() {
    if test -n "${Z3:-}"; then "$Z3" -in <"$1" >"$2"; else gzip -dc "$fixtures/$3.gz" >"$2"; fi
}
prove() {
    code=$1 base=$2 target=$3
    for suite in step entry commit; do
        "$bin" questions "$suite" "$suite" "$code" "$base" "$target" >script
        ask script answers "$suite"
        "$bin" results "$suite" "$suite" "$code" "$base" "$target" answers >rows
        cmp rows "$fixtures/$suite.json"
        # A missing, unknown or invented answer never passes.
        sed -e '$d' answers >short
        refused '' results "$suite" "$suite" "$code" "$base" "$target" short
        sed -e 's/^unsat$/unknown/' answers >unknown
        "$bin" results "$suite" "$suite" "$code" "$base" "$target" unknown >rows
        if cmp -s rows "$fixtures/$suite.json"; then echo 'accepted unknown answers' >&2; exit 1; fi
        { echo '(error "line 1")'; cat answers; } >error
        refused '' results "$suite" "$suite" "$code" "$base" "$target" error
    done
}
prove chain 4295248336 4295250556
prove slices 4295185840 4295187528
# The recorded answers belong to the questions of the changed code.
"$bin" questions commit commit-edits chain 4295248336 4295250556 >script
ask script answers commit-edits
"$bin" results commit commit-edits chain 4295248336 4295250556 answers >rows
cmp rows "$fixtures/commit-rejections.json"
"$bin" rejections commit rows >accepted
cmp rows accepted
sed -e 's/overflow 286/overflow 305/' rows >bad
refused 'unexpected rejection at 286: overflow 305 payments failed (sat)' rejections commit bad
sed -e 's/"advance failed (sat)"/null/' rows >bad
refused 'unobserved commit edit 358' rejections commit bad
sed -e 's/advance failed (sat)/advance failed (unknown)/' rows >bad
refused 'unexpected rejection at 358: advance failed (unknown)' rejections commit bad
# Two exchanged stack slots break the layout at the start of the merge.
echo 'swap 88 96' >swap
"$bin" questions commit swap chain 0 0 >script
ask script answers swap
"$bin" results commit swap chain 0 0 answers >rows
test "$(cat rows)" = '["reduction layout failed (sat)"]'
echo rewrite >wrong
refused '' questions entry wrong chain 4295248336 4295250556
echo end >none
head -c 828 chain >cut
"$bin" results step step cut 0 0 none >rows
test "$(cat rows)" = '["wrong vector fragment length"]'
# The step selects the batch alone. The other parts need the fallback, too.
echo "[[1,\"$(od -An -v -tx1 chain | tr -d ' \n')\"]]" >selected
{ echo '1 0'; cat chain; } >expected
"$bin" bodies step chain selected | cmp - expected
refused 'wrong batch' bodies step slices selected
refused '' bodies entry chain selected
refused '' bodies commit chain selected
if test -n "${Z3:-}" && test -n "${VECTOR_PATHS:-}"; then
    export VECTOR_PROOF="$bin"
    for suite in step entry; do
        "$shell" "$here/run.sh" "$suite" --controls >rows
        printf '%s\n' "$(cat "$here/../vector_paths/fixtures/$suite.json")" | cmp - rows
    done
fi
# A linked file with the pinned batch and an unrelated fallback. The entry
# and commit checks also bind the fallback and have to refuse it.
if test -n "${Z3:-}" && test -n "${IMAGE_TOOL:-}" && test "$(uname)" = Darwin; then
    export VECTOR_PROOF="$bin"
    cat >link.s <<'S'
.text
.globl _main
.p2align 12
_main: ret
.org 0x449d0-0x1000
.globl _makoto_23niue_fee_reconciliation_14reconciliation_record_batch
_makoto_23niue_fee_reconciliation_14reconciliation_record_batch:
.incbin "chain"
.globl _between
_between: ret
.org 0x4527c-0x1000
.globl _mk_fn7
_mk_fn7: ret
S
    clang -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic link.s -o linked 2>/dev/null
    run() { "$shell" "$here/run.sh" "$@" --kind chain; }
    run step --image linked >report
    test "$(jq -c '[.kind,.entry,.words,.iterations,.accumulators,.rejected]' report)" = '["chain",4295248336,208,32,11,{}]'
    test "$(jq -r .image_sha256 report)" = "$(digest linked)"
    no() {
        status=0
        run "$@" >out 2>err || status=$?
        test "$status" = 1
        test "$(tail -n 1 err)" = "$reason"
    }
    reason='wrong batch'
    printf x | dd of=linked bs=1 seek=281200 conv=notrunc 2>/dev/null
    no step --image linked
    reason='grouped image'
    ln -s linked alias
    no entry --image alias
    reason='ambiguous or absent timing symbol _makoto_23niue_fee_reconciliation_14reconciliation_record_batch'
    sed -e 's/_between/_twin_makoto_23niue_fee_reconciliation_14reconciliation_record_batch/' link.s >twin.s
    clang -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic twin.s -o twin 2>/dev/null
    no entry --image twin
    run step --image twin >report
    # grouped_observe.sh refuses that link as well, even with its digest pinned.
    if test -n "${PATH_CONTROLS:-}"; then
        tree=$PWD/tree/formal/native/reconciliation
        mkdir -p "$tree/study_reports" tree/evidence/niuepay-vector/chain tree/out
        cp "$here/../grouped_observe.sh" "$here/../ask_checker.sh" "$tree/"
        echo 'echo {}' >"$tree/vector_control.sh"
        jq -n --arg twin "$(digest twin)" '{images: [{chain: $twin}]}' >"$tree/study_reports/plan.json"
        cp twin tree/evidence/niuepay-vector/chain/measure
        status=0
        MACHO_IMAGE="$IMAGE_TOOL" VECTOR_TRIALS=false TIMED_CLOSURE=false VECTOR_CHECKS=false IMAGE_FIELDS=false \
            RETAIL_LINK=false LINKED_CALLER=false UNICORN_SDK=none \
            "$shell" "$tree/grouped_observe.sh" chain tree/evidence tree/out sail proofs >out 2>err || status=$?
        test "$status" = 1
        test "$(tail -n 1 err)" = "$reason"
        test -z "$(ls tree/out)"
    fi
    # Only the entry and the commit part read the scalar fallback.
    sed -e 's/_mk_fn7/_mk_fn8/' link.s >alone.s
    clang -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic alone.s -o alone 2>/dev/null
    run step --image alone >report
    reason='missing or ambiguous symbol _mk_fn7'
    no commit --image alone
    reason='missing or ambiguous symbol _makoto_23niue_fee_reconciliation_14reconciliation_record_batch'
    sed -e 's/_makoto_23niue/_other_23niue/' link.s >other.s
    clang -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic other.s -o other 2>/dev/null
    no step --image other
    reason='invalid or unsupported Mach-O image, export or Core entry table'
    head -c 5000 linked >short
    for suite in step entry commit; do no "$suite" --image short; done
    # The reference in C is read as one regular file, too.
    reason='invalid vector source'
    ln -s "$here/../../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.h" header
    export VECTOR_SOURCE="$PWD/header"
    no step --image twin
fi
echo 'vector proof tests passed'
finished=yes
