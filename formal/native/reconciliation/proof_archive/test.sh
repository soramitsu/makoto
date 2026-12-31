#!/bin/sh
# Compare sealed reports with fixtures written by the original host and
# check the refusals of the archive transport. No proof tool runs here.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    checker=$1
else
    mkdir "$work/package"
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/package/"
    "${KAMOTSU:-kamotsu}" --package "$work/package" build >&2
    checker=$work/package/target/debug/proof_archive
fi
fail() { echo "$1" >&2; exit 1; }
refusals=0
refuse() {
    refusals=$((refusals+1))
    expected=$1
    shift
    if "$checker" "$@" >"$work/reply" 2>"$work/error"; then fail "accepted: $*"; fi
    test ! -s "$work/reply" || fail "output on refusal: $*"
    test "$(cat "$work/error")" = "$expected" || {
        echo "different refusal for $*" >&2
        cat "$work/error" >&2
        exit 1
    }
}
cases=$here/cases
cp -R "$cases/data" "$work/data"
for style in compact pretty; do
    root=$work/$style
    cp -R "$cases/data" "$root"
    "$checker" seal "$style" "$root" "$cases/stats.json" negative "$cases/negative.json" \
        logs "$cases/logs.json" >"$work/pin"
    cmp "$cases/$style.json" "$root/report.json"
    printf '%s' "$(shasum -a 256 <"$root/report.json" | cut -d' ' -f1)" | cmp - "$work/pin"
done
# The keys of a counted member follow their numbers.
for style in compact pretty; do
    root=$work/counted-$style
    cp -R "$cases/data" "$root"
    "$checker" seal "$style:sizes" "$root" "$cases/sizes.json" >"$work/counted"
    expected=$cases/counted.json
    [ "$style" = compact ] || expected=$cases/counted-pretty.json
    cmp "$expected" "$root/report.json"
done
refuse "" seal compact:others/9 "$work/data" "$cases/sizes.json"
refuse "" seal compact:none "$work/data" "$cases/sizes.json"
refuse "" seal other:sizes "$work/data" "$cases/sizes.json"
pin=$(cat "$work/pin")
root=$work/pretty

"$checker" publish out "$work/new" "$root" "$pin" >/dev/null
diff -r "$root" "$work/new"
"$checker" publish archive "$work/new" "$root" "$pin" >/dev/null
refuse "different proof report" publish archive "$work/new" "$root" "0${pin#?}0"
refuse "cannot create $work/new" publish out "$work/new" "$root" "$pin"
: >"$work/new/extra"
refuse "archive inventory" publish archive "$work/new" "$root" "$pin"
"$checker" publish archive "$work/new" "$root" "$pin" partial >/dev/null
rm "$work/new/extra"
printf x >>"$work/new/table.json"
refuse "changed table.json" publish archive "$work/new" "$root" "$pin"
refuse "different bytes for table.json" pinned "$work/new" "$pin" "$work/changed"
refuse "different bytes for report.json" pinned "$root" "0${pin#?}" "$work/other"
rm "$work/new/table.json"
refuse "archive inventory" publish archive "$work/new" "$root" "$pin"
refuse "bad input table.json" pinned "$work/new" "$pin" "$work/missing"

"$checker" pinned "$root" "$pin" "$work/copy" >"$work/reply"
cmp "$root/report.json" "$work/reply"
diff -r "$root" "$work/copy"
# A listed name must stay inside the archive even when its digest is right.
for name in ../outside sub/file .. report.json ''; do
    rm -rf "$work/escape"
    mkdir -p "$work/escape/sub"
    printf outside >"$work/outside"
    printf outside >"$work/escape/sub/file"
    jq -cjn --arg name "$name" --arg pin "$(shasum -a 256 <"$work/outside" | cut -d' ' -f1)" \
        '{files:{($name):$pin}}' >"$work/escape/report.json"
    refuse "bad input $name" pinned "$work/escape" \
        "$(shasum -a 256 <"$work/escape/report.json" | cut -d' ' -f1)" "$work/escaped"
    rm -rf "$work/escaped"
done

"$checker" modules "$cases/data" >"$work/modules"
jq -e --rawfile a "$cases/data/Alpha.lean" --rawfile b "$cases/data/Beta.lean" \
    '. == {Alpha:$a,Beta:$b}' "$work/modules" >/dev/null
"$checker" logs "$cases/data" "$cases/logs.json" "$work/logs" >"$work/names"
printf 'Alpha\nBeta\n' | cmp - "$work/names"
jq -j .Beta "$cases/logs.json" | cmp - "$work/logs/Beta.log"
"$checker" modules "$work/logs" .log | cmp - "$cases/logs.json"
printf 'one\r\ntwo\rthree' >"$work/logs/Alpha.log"
test "$("$checker" modules "$work/logs" .log | jq -c .Alpha)" = '"one\ntwo\nthree"'
for edit in 'del(.Beta)' '. + {Gamma:""}' '. + {Gamma:""} | del(.Alpha)'; do
    jq -c "$edit" "$cases/logs.json" >"$work/edited"
    rm -rf "$work/logs"
    refuse "proof module inventory" logs "$cases/data" "$work/edited" "$work/logs"
done

"$checker" read "$cases/stats.json" 4096 >"$work/reply"
cmp "$cases/stats.json" "$work/reply"
refuse "bad input stats.json" read "$cases/stats.json" 3
refuse "different bytes for stats.json" read "$cases/stats.json" 4096 "$pin"
refuse "bad input none" read "$work/none" 4096
refuse "bad input data" read "$work/data" 4096
ln -s "$cases/stats.json" "$work/link"
refuse "bad input link" read "$work/link" 4096
test "$("$checker" get "$cases/stats.json" /sizes/1)" = 7
test "$("$checker" text "$cases/stats.json" /label)" = 'Größe "a/b"'
test "$("$checker" count "$cases/stats.json" /sizes)" = 3
refuse "missing value /absent" get "$cases/stats.json" /absent
refuse "missing value /sizes" text "$cases/stats.json" /sizes
"$checker" object z "$cases/negative.json" a "$cases/stats.json" >"$work/reply"
jq -ce --slurpfile z "$cases/negative.json" --slurpfile a "$cases/stats.json" \
    '. == {z:$z[0],a:$a[0]} and (keys_unsorted == ["z","a"])' "$work/reply" >/dev/null
# Reports use one digest per line and unique table names.
printf 'Alpha %s\nBeta %s\n' "$(shasum -a 256 <"$cases/data/Alpha.lean" | cut -d' ' -f1)" \
    "$(shasum -a 256 <"$cases/data/Beta.lean" | cut -d' ' -f1)" >"$work/rows"
"$checker" manifest "$cases/data" | cmp "$work/rows" -
cp "$cases/data/Alpha.lean" "$work/data/Al pha.lean"
refuse "invalid module name" manifest "$work/data"
mkdir "$work/tables"
test "$("$checker" overlay "$cases/stats.json" "$cases/logs.json" | jq -c '[.sizes,.Beta]')" = \
    "$(jq -c '[[1,7,2],.Beta]' "$cases/logs.json")"
printf '{"x":{"b":2,"a":[{"d":1,"c":"\303\251"}]}}' >"$work/nested.json"
"$checker" tables "$work/nested.json" /x "$work/tables" >"$work/names"
printf 'a.json\nb.json\n' | cmp - "$work/names"
printf '[{"c":"\\u00e9","d":1}]\n' | cmp - "$work/tables/a.json"
printf '{"../b":2}' >"$work/nested.json"
refuse "" tables "$work/nested.json" / "$work/tables"
printf '["one","two words"]' >"$work/list.json"
"$checker" lines "$work/list.json" | cmp - "$here/cases/lines"
printf '["one","two\\nwords"]' >"$work/list.json"
refuse "multi-line control" lines "$work/list.json"
refuse "" object a "$cases/negative.json" a "$cases/stats.json"
"$checker" array "$cases/negative.json" "$cases/stats.json" |
    jq -e --slurpfile z "$cases/negative.json" --slurpfile a "$cases/stats.json" \
        '. == [$z[0],$a[0]]' >/dev/null
"$checker" strings "$cases/data/Alpha.lean" |
    jq -e --rawfile a "$cases/data/Alpha.lean" '. == [$a]' >/dev/null
"$checker" named Alpha "$cases/data/Alpha.lean" |
    jq -e --rawfile a "$cases/data/Alpha.lean" '. == [["Alpha",$a]]' >/dev/null
echo "Checked four sealed reports, three archive copies and $refusals refusals."
finished=yes
