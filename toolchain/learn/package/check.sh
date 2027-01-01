#!/bin/sh
# Check the package functions of `kamotsu learn` against recordings of the
# original command.
#   check.sh [COMPILER]        (default target/toolchain/makoto-seed)
# Set PROGRAM and TESTS to programs that build.sh made before.
#
# The files in cases/ come from runs of the command built from revision
# 48cecfbf, with layout.sh as the working directory: options.txt, paths.txt,
# publications.txt, standalone.txt, library.toml, learn.json, tone.mkt and
# the *-learned files. options-source.txt has the lines where the checkout
# is newer than that revision, with the texts of
# crates/kamotsu/src/commands/learn/options.rs. In each table a line has the
# arguments, the exit status and the first line of the standard error.
set -eu
umask 022
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=$root/toolchain/learn/package
cases=$here/cases
compiler=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lpkg-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
program=${PROGRAM:-$tmp/lpkg_test}
tests=${TESTS:-$tmp/lpkg_unit}
if [ ! -x "$program" ] || [ ! -x "$tests" ]; then sh "$here/build.sh" "$compiler" "$program" "$tests"; fi
TMPDIR=$tmp
export TMPDIR
tab=$(printf '\t')
failed=0
fail() { echo "check.sh: $*" >&2; failed=1; }
# A user who may write everywhere sees no read-only directory.
reads_only() { [ "$(id -u)" -ne 0 ]; }
new_layout() {
    layouts=$((layouts+1))
    # Some paths name the working directory from the one above.
    mkdir "$tmp/$layouts"
    sh "$here/layout.sh" "$tmp/$layouts/w"
    cd "$tmp/$layouts/w"
}
layouts=0

"$tests" || fail "a unit test failed"

# Options. The second file has what the checkout's source says where it is
# newer than the recorded command.
options=0
new_layout
while IFS="$tab" read -r line status text; do
    set -f; set --
    for word in $line; do [ "$word" != "<empty>" ] || word=; set -- "$@" "$word"; done
    set +f
    code=0
    "$program" options "$@" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$status" = ok ]; then
        if [ "$code" -ne 0 ] || [ -s "$tmp/err" ] || [ ! -s "$tmp/out" ]; then fail "options $line: exit status $code"; fi
    elif [ "$code" -ne "$status" ] || [ -s "$tmp/out" ] || [ "$(cat "$tmp/err")" != "$text" ]; then
        fail "options $line: exit status $code, $(cat "$tmp/err")"
    fi
    options=$((options+1))
done <<EOF
$(cat "$cases/options.txt" "$cases/options-source.txt")
EOF

# Destinations. The check creates nothing.
paths=0
find . | LC_ALL=C sort > "$tmp/before"
while IFS="$tab" read -r line status text; do
    case $line in *@*) path=${line%%@*}$tmp/$layouts/w${line#*@} ;; *) path=$line ;; esac
    code=0
    "$program" output pkg "$path" > "$tmp/out" 2> "$tmp/err" || code=$?
    shown=$(sed "s|$tmp/$layouts/w|@|g" "$tmp/err")
    if [ "$code" -ne "$status" ] || [ "$shown" != "$text" ]; then fail "output $line: exit status $code, $shown"; fi
    paths=$((paths+1))
done < "$cases/paths.txt"
find . | LC_ALL=C sort > "$tmp/after"
cmp -s "$tmp/before" "$tmp/after" || fail "the check of a destination changed a directory"
[ "$(cat taken/learn.json)" = keep ] || fail "the check of a destination changed a file"

# Publications, with every name and mode below the working directory.
publications=0
listing() {
    find . | LC_ALL=C sort | while IFS= read -r file; do
        if [ -L "$file" ]; then echo "$file -> $(readlink "$file")"; else echo "$file $(ls -ld "$file" | cut -c1-10)"; fi
    done
}
same_package() {
    for name in Kamotsu.toml src/other.mkt src/other.spec.mkt src/tone.spec.mkt; do
        cmp -s "pkg/$name" "$1/$name" || fail "publish $1: $name differs"
    done
    cmp -s "$cases/tone.mkt" "$1/src/tone.mkt" || fail "publish $1: src/tone.mkt differs"
    cmp -s "$cases/learn.json" "$1/learn.json" || fail "publish $1: learn.json differs"
}
sed -n 's/^== //p' "$cases/publications.txt" > "$tmp/list"
while IFS="$tab" read -r path status text; do
    case $path in closed/*) reads_only || { echo "check.sh: $path needs a user who is not root" >&2; continue; } ;; esac
    new_layout
    code=0
    "$program" publish pkg "$path" "$cases/learn.json" "src/tone.mkt=$cases/tone.mkt" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$status" ] || [ "$(cat "$tmp/err")" != "$text" ]; then fail "publish $path: exit status $code, $(cat "$tmp/err")"; fi
    listing > "$tmp/after"
    awk -v path="$path" -F "$tab" '/^== / { on = $1 == "== " path; next } on' "$cases/publications.txt" > "$tmp/before"
    cmp -s "$tmp/before" "$tmp/after" || { fail "publish $path: other files"; diff "$tmp/before" "$tmp/after" >&2 || :; }
    if [ "$code" -eq 0 ]; then same_package "$path"; fi
    publications=$((publications+1))
done < "$tmp/list"

# What happens between the staging and the rename. The first four answers
# are those of the original. It has no second look at the inputs.
races=0
race() {
    path=$1; text=$2; action=$3
    new_layout
    mkdir work/a
    ln -s a work/link
    sh -c "$action; find . | LC_ALL=C sort > ../../before"
    new_layout
    mkdir work/a
    ln -s a work/link
    code=0
    "$program" publish pkg "$path" "$cases/learn.json" -- /bin/sh -c "$action" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ] || [ "$(cat "$tmp/err")" != "error[K0603]: could not publish $path: $text" ]; then fail "$action: exit status $code, $(cat "$tmp/err")"; fi
    find . | LC_ALL=C sort > "$tmp/after"
    cmp -s "$tmp/before" "$tmp/after" || { fail "$action: other files"; diff "$tmp/before" "$tmp/after" >&2 || :; }
    races=$((races+1))
}
race new "File exists (os error 17)" 'mkdir new'
race new "File exists (os error 17)" 'mkdir new; echo own > new/learn.json'
[ "$(cat new/learn.json)" = own ] || fail "a new learn.json was overwritten"
race new "File exists (os error 17)" 'echo file > new'
[ "$(cat new)" = file ] || fail "a new file was overwritten"
race new "File exists (os error 17)" 'ln -s nowhere new'
race work/link/x "output would change the input package" 'rm work/link; ln -s ../pkg/src work/link'
race work/link/Kamotsu.lock "output would change the input package" 'rm work/link; ln -s ../pkg work/link'

# One more file beside learn.json.
new_layout
"$program" publish pkg new "$cases/learn.json" "src/tone.mkt=$cases/tone.mkt" "+synthesis.json=$cases/library.toml" || fail "an extra file"
same_package new
cmp -s new/synthesis.json "$cases/library.toml" || fail "synthesis.json differs"
[ "$(find new -type f | wc -l)" -eq 7 ] || fail "an extra file changed the package"

# Bodies, helpers and new declarations.
bodies=0
part() { sed -n "$1p" "$2"; }
part 7,9 "$cases/comments-learned.mkt" | sed -e '1s/.*{$/{/' -e '$s/}.*/}/' > "$tmp/text"
printf '%s' "$(cat "$tmp/text")" > "$tmp/body"
"$program" body "$cases/comments.mkt" tone preview "$tmp/body" > "$tmp/out"
cmp "$tmp/out" "$cases/comments-learned.mkt" || fail "a body differs"
echo 'pub fn y_learned(input: u8, target: u8) -> u8 { 0 }' > "$tmp/text"
"$program" append "$cases/warm.mkt" "$tmp/text" > "$tmp/start.mkt"
part 24,37 "$cases/warm-learned.mkt" | sed '1s/.*{$/{/' > "$tmp/text"
printf '%s' "$(cat "$tmp/text")" > "$tmp/body"
printf '%s' "$(part '39,$' "$cases/warm-learned.mkt")" > "$tmp/helper"
"$program" body "$tmp/start.mkt" x y_learned "$tmp/body" "$tmp/helper" > "$tmp/out"
cmp "$tmp/out" "$cases/warm-learned.mkt" || fail "a body with a helper differs"
lines=$(wc -l < "$cases/warm.spec.mkt")
part "$((lines+2)),\$" "$cases/warm-learned.spec.mkt" > "$tmp/text"
"$program" append "$cases/warm.spec.mkt" "$tmp/text" > "$tmp/out"
cmp "$tmp/out" "$cases/warm-learned.spec.mkt" || fail "a new declaration differs"
bodies=3

# A package of its own.
mkdir "$tmp/s"
cd "$tmp/s"
own() {
    mkdir "$1" "$1/src"
    sed -e 's/"learned"/"own"/' -e "s/\"model\"/\"$2\"/" "$cases/library.toml" > "$1/Kamotsu.toml"
    : > "$1/src/$2.mkt"
}
mkdir empty link locked
own cost cost
own model model
own broken cost
echo nonsense >> broken/Kamotsu.toml
echo nonsense > locked/Kamotsu.sources.lock
ln -s missing link/Kamotsu.toml
decisions=0
while read -r package target answer; do
    module=${target%%::*}
    kind=named
    if [ "$target" = implicit ]; then module=model; kind=implicit; fi
    [ "$("$program" standalone "$package" "$module" "$kind")" = "$answer" ] || fail "standalone $package $target"
    decisions=$((decisions+1))
done < "$cases/standalone.txt"
made=$("$program" library model)
cmp "$made/Kamotsu.toml" "$cases/library.toml" || fail "the package of its own differs"
if [ ! -f "$made/src/model.mkt" ] || [ -s "$made/src/model.mkt" ] || [ "$(find "$made" -type f | wc -l)" -ne 2 ]; then fail "the sources of the package of its own"; fi

[ "$failed" -eq 0 ] || exit 1
echo "learn package: $options option lines, $paths destinations, $publications publications, $races races, $bodies sources, $decisions decisions"
