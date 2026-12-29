#!/bin/sh
# Bind local Lean literals to the independently pinned reservation words.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
sources=$here/..
build() {
    mkdir "$dir/$1"
    cp -R "$sources/$1/src" "$sources/$1/Kamotsu.toml" "$dir/$1/"
    "$compiler" --package "$dir/$1" build >&2
}
compiler=${KAMOTSU:-kamotsu}
if [ "$#" -ge 1 ]; then bin=$1
else
    build acquire_words
    bin=$dir/acquire_words/target/debug/acquire_words
fi
if [ "$#" -ge 2 ]; then reservation=$2
else
    build reservation_words
    reservation=$dir/reservation_words/target/debug/reservation_words
fi
"$reservation" bind "$sources/reservation_words/binding.json" >"$dir/image"
printf %s '12695dd04eadc95caa62f1f9233ef2372a59b9f0eea8e5d6344bc6e8d0c10947' >"$dir/pin"
bind() {
    "$bin" "$1" "$dir/image" "$2" "$sources/AcquireGrow.lean" "$sources/AcquireCopy.lean" "$dir/pin"
}
test "$(bind bind "$sources/AcquireImage.lean")" = true
test "$(bind tests "$sources/AcquireImage.lean")" = '{"image_changes":8,"report_controls":2}'
sed 's/def growBase : Nat := 0x100039da8/def growBase : Nat := 0x100039dac/' "$sources/AcquireImage.lean" >"$dir/changed"
if bind bind "$dir/changed" >"$dir/output" 2>"$dir/error"; then exit 1; fi
test ! -s "$dir/output"
grep -Fx 'different linked address growBase' "$dir/error" >/dev/null
printf '%s\n' '["LifetimeImage","stubWords",[3489661104,4181754384,3592356352]]' >"$dir/words"
test "$("$bin" literal "$sources/LifetimeImage.lean" "$dir/words")" = true
test "$("$bin" literal-controls "$sources/LifetimeImage.lean" "$dir/words")" = '["Lean LifetimeImage.stubWords 0","Lean LifetimeImage.stubWords 1","Lean LifetimeImage.stubWords 2"]'
reject() {
    printf '%s\n\n' "$1" >"$dir/literal"
    if "$bin" literal "$dir/literal" "$dir/words" >"$dir/output" 2>"$dir/error"; then exit 1; fi
    test ! -s "$dir/output"
    grep -Fx "$2 stubWords" "$dir/error" >/dev/null
}
reject 'def stubWords : List Nat := [0xd00000b0,]' 'unexpected Lean syntax'
reject 'def stubWords : List Nat := [0xD00000B0]' 'unexpected Lean syntax'
reject "$(printf 'def stubWords : List Nat := [\0340xd00000b0,0xf9408210,0xd61f0200]')" 'unexpected Lean syntax'
reject 'def stubWords : List Nat := [0x00000000]' 'different Lean words'
reject 'def stubWords : List Nat := [] def stubWords : List Nat := []' 'ambiguous Lean words'
echo 'Matched the acquisition lists and addresses. Rejected eight image edits and two changed reports.'

# This local report fixture substitutes an empty module set for the
# archived proof. It must match the independent serialization and fail
# both production pins.
printf '{"machine":{},"modules":{},"lifetime_report_sha256":"%064d"}\n' 0 >"$dir/extension"
"$reservation" projection "$dir/image" "$sources/reservation_words/allocation.json" >"$dir/observed"
"$reservation" paths "$dir/image" >"$dir/paths"
"$bin" assemble "$dir/extension" "$dir/image" "$dir/observed" "$dir/paths" >"$dir/report"
test "$(shasum -a 256 "$dir/report" | cut -c1-64)" = 1159dcebf5222f093878e53df6cac64b127db4469d9107fcbc9b978012cf0dbf
if "$bin" report "$dir/report" "$dir/report" "$dir/pin" >"$dir/output" 2>"$dir/error"; then exit 1; fi
test ! -s "$dir/output"
grep -Fxq 'unqualified acquisition report' "$dir/error"
echo '{}' >"$dir/inventory"
if "$bin" pin "$dir/inventory" >"$dir/output"; then exit 1; fi
test ! -s "$dir/output"
echo 'Matched report bytes and rejected unqualified evidence.'
