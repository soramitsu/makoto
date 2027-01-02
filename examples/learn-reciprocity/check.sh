#!/bin/sh
# Search and replay use separate Makoto programs. Only replay can release
# a candidate, and verify does not build or read the search code.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
shard=0
shards=4
case "${1:-test}/$#" in
    test-part/2|test-part/3)
        shards=${3-4}
        for n in "$2" "$shards"; do
            case "$n" in ''|0*|*[!0-9]*) echo "Expected a positive decimal integer" >&2; exit 2 ;; esac
        done
        [ "$2" -le "$shards" ] || { echo "Expected a test part from 1 to $shards" >&2; exit 2; }
        shard=$2
        shift "$#" ;;
    test/0|test/1|prove/1|verify/2|verify/3|euler/1|euler/2|foundations/1|rebuild/1) ;;
    kernel/2|dependent/1|native/1|square/1|cubic/1|inert/1|pentagonal/1|scope/1|artin/1|export-euler/1|ring/1|joint/1|metatheory/1) ;;
    metatheory-book/2)
        if [ -z "$2" ] || [ -e "$2" ] || [ -L "$2" ]; then
            echo "metatheory-book requires a new output file" >&2
            exit 2
        fi ;;
    *) echo "usage: $0 [test | test-part N [TOTAL] | prove | verify PROOF [LAWS] | euler [FILE] | kernel FILE | dependent | native | square | cubic | inert | pentagonal | scope | artin | joint | export-euler | ring | metatheory | metatheory-book FILE | foundations | rebuild]" >&2; exit 2 ;;
esac
mode=${1:-test}
case "$mode" in cubic|joint) mode=native ;; esac
laws=${3:-$here/prime.laws}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reciprocity.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
if [ -z "${MAKOTO_SEED:-}" ] && [ ! -x "$seed" ]; then
    # A fresh checkout has only the pinned C11 translation.
    gzip -dc "$root/toolchain/seed.c.gz" > "$tmp/seed.c"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$tmp/seed.c")
    else
        hash=$(shasum -a 256 < "$tmp/seed.c")
    fi
    test "${hash%% *}" = "$(cat "$root/toolchain/seed.sha256")"
    seed=$tmp/makoto-seed
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/seed.c" -o "$seed"
fi

build_program() {
    name=$1
    stage=$2
    cp "$3" "$stage/main.mkt"
    shift 3
    sh "$root/toolchain/input.sh" "$stage" "$@" > "$tmp/input"
    "$seed" < "$tmp/input" > "$tmp/$name.c"
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/$name.c" -o "$tmp/$name"
    if { [ "$mode" = test ] || [ "$mode" = rebuild ] || [ "$mode" = dependent ] || [ "$mode" = metatheory ]; } && [ "$name" != produce ]; then
        "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/$name.c" -o "$tmp/$name-tests"
        "$tmp/$name-tests"
    fi
}

verify_proof() {
    cat < "$laws" > "$tmp/request"
    printf '\000' >> "$tmp/request"
    cat < "$1" >> "$tmp/request"
    "$tmp/replay" < "$tmp/request"
}

kernel=$root/toolchain/reciprocity
case "$mode" in
    test|metatheory|metatheory-book)
        # Project the exact translation unit used by dependent replay.
        mkdir "$tmp/core"
        build_program dependent "$tmp/core" "$kernel/kernel.mkt"
        mkdir "$tmp/meta-src"
        build_program meta "$tmp/meta-src" "$kernel/meta.mkt"
        cp "$kernel/prooflex.mkt" "$tmp/meta-src/"
        for reader in reflect telescopes recursor evaluate jointread reductions rows generation \
            frameread lexread spellread parseread archiveread graphread \
            scoperead atomread noderead digitsread requestread pathread stateread declread jdeclread moderead \
            storeread limitread entryread appendread nameread seekread hostread; do
            build_program "$reader" "$tmp/meta-src" "$kernel/$reader.mkt" prooflex
        done
        cp "$kernel/cpattern.mkt" "$tmp/meta-src/"
        for reader in mainread runread skipread initread telread primread nodestore headread; do
            build_program "$reader" "$tmp/meta-src" "$kernel/$reader.mkt" prooflex cpattern
        done
        if [ "$mode" = metatheory-book ]; then
            sh "$here/meta-test.sh" "$tmp" "$kernel/meta" --book
            (set -C; cat "$tmp/valid" > "$2")
            exit 0
        fi
        sh "$here/meta-test.sh" "$tmp" "$kernel/meta" "$shard" "$shards"
        if [ "$mode" = metatheory ] || [ "$shard" -gt 1 ]; then exit 0; fi ;;
esac
case "$mode" in
    test|dependent|scope|artin|export-euler|native)
        mkdir "$tmp/scope-src"
        cp "$kernel/universe.mkt" "$kernel/levelread.mkt" "$tmp/scope-src/"
        build_program scope "$tmp/scope-src" "$kernel/scope.mkt" universe levelread
        if [ "$mode" = scope ]; then
            exports=${MAKOTO_FOUNDATIONS_DIR:-$root/target/reciprocity}/exports
            for name in euler norm; do
                cp "$exports/$name.ndjson" "$tmp/$name.ndjson"
                (cd "$tmp" && ./scope "$name.ndjson")
            done
            exit 0
        fi ;;
esac
case "$mode" in
    artin|export-euler|native)
        target_name=norm
        if [ "$mode" = export-euler ]; then target_name=euler; fi
        exports=${MAKOTO_FOUNDATIONS_DIR:-$root/target/reciprocity}/exports
        if [ ! -r "$exports/$target_name.ndjson" ]; then
            echo "Missing proof data in $exports/$target_name.ndjson" >&2
            exit 1
        fi
        cp "$exports/$target_name.ndjson" "$tmp/$target_name.ndjson"
        mkdir "$tmp/terms-src" "$tmp/closure-src" "$tmp/statement-src"
        for module in universe levelread graph indcheck boundary joint; do
            cp "$kernel/$module.mkt" "$tmp/terms-src/"
        done
        build_program terms "$tmp/terms-src" "$kernel/terms.mkt" universe levelread graph indcheck boundary joint
        if [ "$mode" = export-euler ]; then
            build_program inductive "$tmp/terms-src" "$kernel/inductive.mkt" universe levelread graph indcheck boundary
            sh "$here/inductive-test.sh" "$tmp"
        fi
        cp "$root/toolchain/tools/digest.mkt" "$root/toolchain/tools/digest.spec.mkt" "$tmp/closure-src/"
        build_program closure "$tmp/closure-src" "$kernel/closure.mkt" digest
        cp "$kernel/backward.mkt" "$tmp/statement-src/"
        build_program statement "$tmp/statement-src" "$kernel/statement.mkt" backward
        if [ "$mode" = native ]; then
            sh "$here/dependent.sh" frame "$tmp"
        fi
        sh "$here/export-test.sh" "$tmp" "$target_name" "$mode"
        if [ "$mode" = native ]; then echo 'Both native all-prime laws verified'; fi
        exit 0 ;;
    ring|test|dependent)
        mkdir "$tmp/ring-src"
        build_program ring "$tmp/ring-src" "$kernel/ring.mkt"
        for set_name in identities triples qf atlas spectrum ideal canonical triring idealinverse comaximal degreeone cycle integral conjugate hermite; do
            case "$set_name" in
                atlas|spectrum|ideal|canonical|triring|idealinverse|comaximal|degreeone|cycle|integral|conjugate|hermite) output=${set_name}identities ;;
                *) output=$set_name ;;
            esac
            "$tmp/ring" < "$here/native/$set_name.ring" > "$tmp/$output.proof"
            cmp "$tmp/$output.proof" "$here/native/$output.proof"
        done
        if printf 'Invalid + x 1 = x\n' | "$tmp/ring" > "$tmp/bad" 2>/dev/null; then
            echo 'Ring writer accepted a false identity' >&2
            exit 1
        fi
        if [ "$mode" = ring ]; then mode=dependent; fi ;;
esac
case "$mode" in
    kernel|dependent|test|square|inert|pentagonal)
        if [ "$mode" != test ]; then
            mkdir "$tmp/core"
            build_program dependent "$tmp/core" "$kernel/kernel.mkt"
        fi
        if [ "$mode" = kernel ]; then
            "$tmp/dependent" < "$2"
            exit 0
        fi
        sh "$here/dependent.sh" "$mode" "$tmp"
        if [ "$mode" != test ]; then exit 0; fi ;;
esac
mkdir "$tmp/series-src"
cp "$kernel/indices.mkt" "$kernel/linear.mkt" "$tmp/series-src/"
build_program series "$tmp/series-src" "$kernel/series.mkt" indices linear
if [ "$mode" = euler ]; then
    "$tmp/series" < "${2:-$here/euler.proof}"
    exit 0
fi
"$tmp/series" < "$here/euler.proof" > "$tmp/series-report"
if [ "$mode" = test ] || [ "$mode" = rebuild ]; then
    sh "$here/series-test.sh" "$tmp" "$here/euler.proof"
fi

if [ "$mode" = foundations ] || [ "$mode" = rebuild ] || [ "$mode" = test ]; then
    mkdir "$tmp/closure-src" "$tmp/artin-src" "$tmp/statement-src"
    cp "$root/toolchain/tools/digest.mkt" "$root/toolchain/tools/digest.spec.mkt" "$tmp/closure-src/"
    build_program closure "$tmp/closure-src" "$kernel/closure.mkt" digest
    cp "$kernel/paths.mkt" "$tmp/artin-src/"
    build_program artin "$tmp/artin-src" "$kernel/artin.mkt" paths
    cp "$kernel/backward.mkt" "$tmp/statement-src/"
    build_program statement "$tmp/statement-src" "$kernel/statement.mkt" backward
    if [ "$mode" != foundations ]; then
        sh "$here/statement-test.sh" "$tmp"
    fi
    sh "$here/foundations.sh" "$mode" "$tmp"
fi

mkdir "$tmp/verify"
for module in wire lift action cubic classes pentagonal; do
    cp "$kernel/$module.mkt" "$tmp/verify/"
done
build_program replay "$tmp/verify" "$kernel/replay.mkt" wire lift action cubic classes pentagonal
if [ "$mode" = verify ] || [ "$mode" = foundations ] || [ "$mode" = rebuild ]; then
    verify_proof "${2:-$here/prime.proof}" > "$tmp/prime-report"
    cat "$tmp/series-report" "$tmp/prime-report"
    if [ "$mode" != verify ]; then
        echo "makoto-prime-foundations/1: both theorem dependencies replayed"
    fi
    exit 0
fi

lib=$root/crates/makoto-learn/native/reciprocity
mkdir "$tmp/learn"
cp "$here/teacher.mkt" "$lib/residues.mkt" "$lib/eta.mkt" "$tmp/learn/"
build_program produce "$tmp/learn" "$here/produce.mkt" teacher residues eta
"$tmp/produce" > "$tmp/candidate"
if [ "$mode" = prove ]; then
    verify_proof "$tmp/candidate" >&2
    cat "$tmp/candidate"
    exit 0
fi
cat "$tmp/series-report"
verify_proof "$tmp/candidate"
cmp "$here/prime.proof" "$tmp/candidate"
sh "$here/refusals.sh" "$tmp" "$laws"

build_program study "$tmp/learn" "$here/main.mkt" residues eta teacher
"$tmp/study" > "$tmp/results"
diff -u - "$tmp/results" <<'EXPECTED'
Training primes 165
Quadratic, modulus 12  1 -> 2  5 -> 0  7 -> 0  11 -> 2
Cubic, eta pair (1, 23), slope 1, intercept 1
Cubic, no supported period through 256
Both rules matched all 1061 held-out primes
Cubic, constant 1 matched 540
EXPECTED
cat "$tmp/results"
