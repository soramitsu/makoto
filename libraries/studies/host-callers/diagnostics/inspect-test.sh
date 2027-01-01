#!/bin/sh
# Check inspect.sh and its program with a library of one function.
#   inspect-test.sh TOOLS
# TOOLS is a directory that ../../core.sh has filled. BIN names the toolchain
# directory.
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: inspect-test.sh TOOLS" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../../.." && pwd -P)
tools=$(CDPATH='' cd "$1" && pwd -P)
BIN=$(CDPATH='' cd "${BIN:-$root/target/toolchain}" && pwd -P)
export BIN
script=$root/libraries/studies/host-callers/diagnostics/inspect.sh
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inspect-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
count=0
fail() { echo "inspect-test.sh: $1" >&2; [ ! -f err ] || cat err >&2; exit 1; }
# want STATUS TEXT NAME COMMAND...  TEXT is in the messages of a refusal.
want() {
    wanted=$1 text=$2 name=$3
    shift 3
    code=0
    "$@" < inventory > out 2> err || code=$?
    [ "$code" = "$wanted" ] || fail "$name: status $code"
    [ -z "$text" ] || grep -qF -- "$text" err || fail "$name: another message"
    count=$((count + 1))
}

fresh() {
    rm -rf "$tmp/export"
    mkdir -p "$tmp/export/tiny/src"
    printf '[package]\nname = "tiny"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n\n[library]\nmodules = ["tiny"]\n' > export/tiny/Kamotsu.toml
    printf 'pub fn half(n: u8) -> u8 {\n    n / 2\n}\n' > export/tiny/src/tiny.mkt
    printf '/// Half of the number, rounded down.\npub fn half(n: u8) -> u8\n    ensures result == n / 2;\n\nexample half(5) == 2;\nexample half(5) != 3;\n' > export/tiny/src/tiny.spec.mkt
}

# The steps of inspect.sh, to have their files
fresh
mkdir -p steps/src
cp export/tiny/src/*.mkt steps/src
printf 'fn main() {}\n' > steps/src/main.mkt
: > verdicts
"$tools/makotoc" emit-core --std "$root/std" export/tiny > core.json 2> err || fail 'the front end'
"$tools/core-obligations" --rules=2 --sources=steps --report=verdicts core.json > goals 2> err || fail 'the goals'
"$BIN/makoto-package" lock export/tiny > tiny.lock
"$BIN/makoto-package" locked export/tiny tiny.lock > linked
tr '{' '\n' < goals | awk -F '"' '{
    goal = id = ""
    for (i = 1; i + 2 <= NF; i++) {
        if ($i == "goal") goal = $(i + 2)
        else if ($i == "id") id = $(i + 2)
        else if ($i == "kind" && goal != "" && id != "") { print id "\t" $(i + 2) "\t" goal "\tproved"; break }
    }
}' > inventory
[ -s inventory ] || fail 'no goals'
head=$(printf 'tiny\t%s goals\t1 public functions' "$(awk 'END { print NR }' inventory)")

# A library without src/main.mkt
want 0 '' 'a library' sh "$script" "$tools" export tiny
[ "$(cat out)" = "$head" ] || fail 'a library: wrong lines'
want 0 '' 'its cases' sh "$script" "$tools" export tiny --run
grep -q '^all cases	0 tests	2 examples	' out || fail 'its cases: wrong lines'
want 0 '' 'its outcomes' sh "$script" "$tools" export tiny --outcomes
grep -q '^all outcomes	2 examples	1 compared	' out || fail 'its outcomes: wrong lines'

# One line end may follow the JSON of both files, and nothing else.
step() { "$tools/inspect" "$1" "$2" linked -; }
for file in core.json goals; do
    printf '%s' "$(cat "$file")" > "$file.none"
    { cat "$file"; echo; } > "$file.two"
    { cat "$file.none"; printf ' '; } > "$file.space"
    { cat "$file.none"; printf ' \n'; } > "$file.space-end"
    { cat "$file.none"; printf '\r\n'; } > "$file.return"
    { cat "$file"; printf '{}'; } > "$file.more"
    sed "s/half/ha$(printf '\377')f/" "$file" > "$file.bytes"
    if cmp -s "$file" "$file.bytes"; then fail "$file: no change"; fi
done
want 0 '' 'both line ends' step core.json goals
want 0 '' 'no line end' step core.json.none goals.none
for end in two space space-end return more; do
    want 2 'usage' "Core program, $end" step "core.json.$end" goals
    want 1 'unreadable goal report' "goal report, $end" step core.json "goals.$end"
done
want 1 'unreadable Core program: invalid utf-8' 'Core program, a wrong byte' step core.json.bytes goals
want 1 'unreadable goal report: invalid utf-8' 'goal report, a wrong byte' step core.json goals.bytes

# The export must stay as it was. A wrapper changes it after one of the tools.
mkdir wrapped
for tool in makotoc core-obligations cases inspect; do ln -s "$tools/$tool" "wrapped/$tool"; done
# altered TOOL COMMAND NAME
altered() {
    fresh
    rm "wrapped/$1"
    printf '#!/bin/sh\n"%s/%s" "$@" || exit\ncd "%s/export/tiny/src" && %s\n' "$tools" "$1" "$tmp" "$2" > "wrapped/$1"
    chmod +x "wrapped/$1"
    want 1 'the export changed during the run' "$3" sh "$script" wrapped export tiny
    rm "wrapped/$1"
    ln -s "$tools/$1" "wrapped/$1"
}
altered makotoc 'echo "// more" >> tiny.mkt' 'a file changed after the front end read it'
altered inspect 'echo "// more" >> tiny.mkt' 'a file changed at the end'
altered inspect 'echo "// more" > other.mkt' 'a new file'
altered inspect 'rm tiny.spec.mkt' 'a missing file'
altered inspect 'mv tiny.spec.mkt tiny.proof.mkt' 'a renamed file'
fresh
want 0 '' 'the wrappers without a change' sh "$script" wrapped export tiny

# A contract can admit an outcome that the function does not return. The goals
# are the same, so only the run shows the difference. Its message is checked.
outcome() {
    fresh
    printf '/// At most the number.\npub fn half(n: u8) -> u8\n    ensures result <= n;\n\nexample half(5) == %s;\n' "$1" \
        > export/tiny/src/tiny.spec.mkt
    "$tools/makotoc" emit-core --std "$root/std" export/tiny > core.json 2> err || fail 'the front end'
    echo tiny > modules
}
outcome 2
want 0 '' 'the returned outcome' "$tools/cases" outcomes core.json modules
outcome 3
want 0 '' 'another outcome against the contract' "$tools/cases" run core.json
want 1 'did not return the stated outcome' 'another outcome' "$tools/cases" outcomes core.json modules
fresh

# Two linked files with one name
mkdir -p export/other/src
cp export/tiny/src/tiny.mkt export/other/src
want 1 'duplicate linked file tiny.mkt' 'one name twice' sh "$script" "$tools" export tiny
echo "inspect.sh and its program passed $count cases"
