#!/bin/sh
# Compare the writer with the production compiler, byte for byte.
#   sh check.sh SEED [OUTPUT_DIRECTORY]
# MAKOTOC names that compiler (target/makoto/bin/makotoc by default) and JOBS
# limits the parallel processes (3 by default).
#
# tests/proved   programs with all proofs: the same JSON and digest
# tests/open     programs with open proofs: the same digest
# tests/waiting  programs that the builder or the writer refuses so far.
#                One that is accepted must also agree.
# tests/refused  programs with no reference or no meaning
#
# Statuses: 1 if something fails, and 4 if nothing does but there is no
# production compiler to compare with.
set -eu
seed=${1:?expected a seed compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tests=$here/tests
makotoc=${MAKOTOC:-$root/target/makoto/bin/makotoc}
jobs=${JOBS:-3}
OPTIMIZE=${OPTIMIZE:--O0}
export OPTIMIZE
case $seed in /*) ;; *) seed=$PWD/$seed ;; esac
if [ $# -gt 1 ]; then
    mkdir -p "$2"
    out=$(CDPATH='' cd "$2" && pwd -P)/work
else
    base=$(mktemp -d "${TMPDIR:-/tmp}/json-check.XXXXXXXX")
    trap 'rm -rf "$base"' EXIT
    out=$base/work
fi
trap 'exit 1' HUP INT TERM
rm -rf "$out"
mkdir -p "$out"
log=$out/log
: > "$log"

say() { echo "$*" | tee -a "$log"; }

# Run the writer on a package. Its digest goes to PACKAGE.own.
run() {
    status=0
    "$1" < "$2.in" > "$2.out" 2> "$2.msg" || status=$?
    sed -n 's/^Core sha256://p' "$2.msg" > "$2.own"
}

# Whether the writer refused: a status, a message and no text.
refused() { [ "$status" != 0 ] && [ -s "$1.msg" ] && [ ! -s "$1.out" ]; }

same_text() { [ -s "$1.json" ] && cmp -s "$1.out" "$1.json"; }
same_digest() { [ -s "$1.digest" ] && cmp -s "$1.digest" "$1.own"; }

# The production compiler prints the digest even if a proof is open.
reference() {
    printf '%s\0' "$@" | xargs -0 -P "$jobs" -n 1 sh "$tests/reference.sh" "$makotoc"
    for package do
        sed -n 's/.*Core sha256:\([0-9a-f]*\).*/\1/p' "$package.err" | head -n 1 > "$package.digest"
    done
}

# All programs use the same builder, even if core/ changes meanwhile.
mkdir "$out/core"
cp "$here"/../core/*.mkt "$out/core/"
CORE=$out/core
export CORE

names=$(cut -d '|' -f 1 "$tests/mutants.txt")
printf '%s\n' writer errors $names | xargs -P "$jobs" -n 1 sh "$tests/program.sh" "$seed" "$out" >> "$log"
if [ ! -x "$out/writer" ] || [ ! -x "$out/errors" ]; then
    cat "$log" >&2
    exit 1
fi

for kind in proved open waiting refused; do
    mkdir -p "$out/$kind"
    for source in "$tests/$kind"/*; do
        sh "$tests/package.sh" "$source" "$out/$kind/$(basename "$source" .mkt)"
    done
done

# Refusals.
count=0
while IFS='|' read -r name wanted message; do
    package=$out/refused/$name
    run "$out/writer" "$package"
    if ! refused "$package"; then say "FAIL $name was not refused: status $status"
    elif [ "$status" != "$wanted" ] || ! grep -qF ": $message" "$package.msg"; then say "FAIL $name: status $status, $(cat "$package.msg")"
    else count=$((count + 1)); fi
done < "$tests/refused.txt"
[ "$count" = "$(ls "$tests/refused" | wc -l | tr -d ' ')" ] || say "FAIL tests/refused.txt does not name every program"
for first in '' 'fn main() { }' '#package ' '#package 9a' '#package a b'; do
    printf '%s\nfn main() { }\n' "$first" > "$out/refused/heading.in"
    run "$out/writer" "$out/refused/heading"
    if refused "$out/refused/heading"; then count=$((count + 1)); else say "FAIL the first line '$first' was not refused"; fi
done
say "refused: $count"

# The packages behind the golden files.
accepted=0
for name in codec divrem fill ledger mask norito search transfer; do
    package=$out/golden.$name
    src=$root/examples/$name/src
    echo "#package $name" > "$package.in"
    if ! sh "$here/../../input.sh" "$src" $(sed -n 's/^mod \([a-z_0-9]*\);.*/\1/p' "$src/main.mkt") >> "$package.in" 2> "$package.msg"; then
        say "golden $name is not compared, its modules cannot be framed: $(tail -n 1 "$package.msg")"
        continue
    fi
    cp "$root/crates/makoto-core/tests/golden/$name.core.json" "$package.json"
    run "$out/writer" "$package"
    if refused "$package"; then say "golden $name is not accepted: $(cat "$package.msg")"
    elif same_text "$package"; then accepted=$((accepted + 1))
    else say "FAIL golden $name differs"; fi
done
say "golden: $accepted of 8 accepted and equal"

if [ ! -x "$makotoc" ]; then
    grep '^FAIL' "$log" >&2 && exit 1
    echo "json check open: no $makotoc, so nothing was compared with it"
    exit 4
fi

# Programs that are refused so far.
for package in "$out"/waiting/*.in; do
    package=${package%.in}
    run "$out/writer" "$package"
    name=$(basename "$package")
    if refused "$package"; then say "waiting $name: $(cat "$package.msg")"
    else
        reference "$package"
        if ! same_digest "$package"; then say "FAIL $name is accepted and its digest differs"
        elif [ -s "$package.json" ] && ! same_text "$package"; then say "FAIL $name is accepted and its text differs"
        else say "waiting $name is accepted now and agrees: move it"; fi
    fi
done

set --
for package in "$out"/proved/*.in "$out"/open/*.in; do set -- "$@" "${package%.in}"; done
reference "$@"

texts=0 digests=0
for package do
    name=$(basename "$(dirname "$package")")/$(basename "$package")
    run "$out/writer" "$package"
    if [ "$status" != 0 ]; then say "FAIL $name: status $status, $(cat "$package.msg")"; continue; fi
    if same_digest "$package"; then digests=$((digests + 1)); else say "FAIL $name: the digest differs"; fi
    case $name in
    proved/*)
        if [ ! -s "$package.json" ]; then say "FAIL $name: no reference text, see $package.err"
        elif same_text "$package"; then texts=$((texts + 1))
        else say "FAIL $name: the text differs"; fi ;;
    esac
done
say "compared: $texts texts and $digests digests of $# programs"

# Errors in the Core that the writer receives.
set --
for package in "$out"/proved/*.in; do set -- "$@" "${package%.in}"; done
kinds=$(sed -n 's/^const \([A-Z_]*\): usize = [0-9]*;.*/\1/p' "$tests/errors.mkt")
printf '%s\n' $kinds | xargs -P "$jobs" -I KIND sh "$tests/errors.sh" "$out/errors" KIND "$@" | sort | tee -a "$log"

# Errors in the source of the writer. The digest one changes no text.
for name in $names; do
    noticed=0
    for package do
        run "$out/mutant.$name" "$package"
        if [ "$status" != 0 ] || ! same_text "$package" || ! same_digest "$package"; then noticed=$((noticed + 1)); fi
    done
    if [ "$noticed" = 0 ]; then say "FAIL the error in the writer's $name was not noticed"
    else say "writer's $name: $noticed of $# programs differ"; fi
done

if grep -q '^FAIL' "$log"; then
    grep '^FAIL' "$log" >&2
    echo "json check failed" >&2
    exit 1
fi
echo "json check passed: $texts texts, $digests digests"
