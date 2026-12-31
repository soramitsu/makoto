#!/bin/sh
# Cut, change and count the functions of an extracted listing. The model has
# the real flag and body functions among 3,901 short decoders. The retired
# semantics_bodies.py, semantics_flags.py and semantics_threaded.py gave the
# digests in edits.tsv and the counts.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
plan=$here/../semantics_controls/plan.json
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_listing
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() { shasum -a 256 | cut -c1-64; }
cd "$tmp"
for name in model sail failure; do gzip -dc "$here/fixtures/$name.ll.gz" >"$name"; done
for name in bodies flags; do jq -c ".$name" "$here/fixtures/packets.json" >"$name.json"; done
refuse() {
    reason=$1
    shift
    code=0
    rm -f changed
    "$reader" "$@" >partial 2>log || code=$?
    test "$code" = 1 && test ! -s partial && test ! -e changed && printf '%s\n' "$reason" | cmp - log
}

n=0
while read -r section kind number which want rest; do
    if [ "$section" = narrow ]; then
        mkdir "small-$kind"
        if [ "$kind" = bodies ]; then set -- "$plan" bodies.json; else set -- "$plan"; fi
        test "$("$reader" narrow "$kind" "$@" model sail failure "small-$kind")" = ok &&
            test "$(digest <"small-$kind/armv9.ll") $(digest <"small-$kind/sail.c.ll")" = "$which $want" &&
            test "$(digest <"small-$kind/sail_failure.c.ll")" = "$rest"
    else
        rm -f changed
        edited=$("$reader" change "$section" "$kind" "$number" "$plan" model sail failure changed) &&
            test "$edited" = "$which" &&
            test "$(digest <changed)" = "$want"
    fi || { echo "$section $kind $number differs" >&2; exit 1; }
    n=$((n+1))
done <"$here/fixtures/edits.tsv"
test "$n" = 46

# An edit has to find its text in the function once.
sed 's/zexecute_aarch64/zexecute_aarch65/' model >renamed
refuse 'control function cfinv' change bodies changes 0 "$plan" renamed sail failure changed

# What the decoders reach and what each group of library functions adds.
sed -n 's/^define .*@\(zdecode_[A-Za-z0-9_]*\)(.*/  "\1",/p' model >names
test "$(wc -l <names)" -eq 3909
"$reader" facts "$plan" flags.json names model sail failure >facts
test "$(digest <facts)" = 182fca8352d52af59cb09ba0d07a09fb212ae8e48c03187dc282c5e256fef951
sort -r names >other
"$reader" facts "$plan" flags.json other model sail failure | cmp facts -
sed '$d' names >other
counts="['bits and memory', 15, 848], ['division and text', 15, 1688], [\"the emulator's memory\", 15, 2528]"
counts="$counts, ['xor', 1, 2584], ['rationals', 16, 3468], ['abs', 1, 3523], ['set_str', 1, 3578]"
counts="[['modelled', 0, 8], $counts, ['rational abs', 1, 3633], ['rational parts', 5, 3908]]"
refuse "decoder counts $counts" facts "$plan" flags.json other model sail failure
jq -c '.summary.functions |= .[1:]' flags.json >less.json
refuse 'reached functions' facts "$plan" less.json names model sail failure
echo "Matched $n listings and the reach of 3,909 decoders."
finished=yes
