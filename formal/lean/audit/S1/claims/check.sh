#!/bin/sh
# Compare exact coverage, refusal controls and, when supplied, the five
# inventories produced by the S1 Rust observer with --statements.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case $# in
    0) source_dir=;;
    2) [ "$1" = --observed ] || exit 2; source_dir=$2;;
    *) echo "usage: sh claims/check.sh [--observed DIR]" >&2; exit 2;;
esac
if [ -n "${S1_CLAIMS_DRIVER:-}" ]; then driver=$S1_CLAIMS_DRIVER
else
    sh "$here/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_claims
fi
plans=$here/plans.json
reject() {
    if "$driver" "$1" "$2" "$plans" > "$tmp/unexpected" 2> "$tmp/error"; then
        echo "accepted changed $1 input" >&2
        exit 1
    fi
    grep -q '^invalid S1 claim inventory' "$tmp/error"
}

# An overlapping proof is legitimate. Missing, extra or repeated
# identifiers are errors even if the claimed totals agree.
cat > "$tmp/account" <<'JSON'
{"rows":[{"id":"call","goal":"digest-call"},{"id":"example","goal":"digest-example"},
         {"id":"read","goal":"digest-read"}],
 "matched_ids":["call"],"declaration_ids":["example"],"direct":["read","call"]}
JSON
"$driver" account "$tmp/account" > "$tmp/accounted"
jq -e 'map(.id)==["call","example","read"] and map(.direct)==[true,false,true] and
       map(.general)==[true,true,false] and map(.goal)==["digest-call","digest-example","digest-read"]' \
       "$tmp/accounted" >/dev/null
for edit in '.direct=[]' '.direct=["example"]' '.direct=["write"]' '.direct=["read","write"]' \
    '.rows|= .+.' '.matched_ids=["call","example"]' '.direct=["read","read"]'; do
    jq "$edit" "$tmp/account" > "$tmp/changed"
    reject account "$tmp/changed"
done
echo "Checked coverage order, overlap and 7 omission, replacement and duplicate controls."

# Synthetic statements exercise binder recovery, counter selection and
# TLS module boundaries independently of the release archives.
for mode in stats tls; do
    jq -cn --slurpfile plan "$plans" --arg mode "$mode" '
        {rows:[$plan[0][$mode].sites[][0] | split("#") as $s |
          {id:., item:$s[0], class:($s[1]|split(".")[1]),
           kind:(if $s[0]|contains("@example") then "example" else "function" end),
           raw:"∀ (x : Int) (y : Int),\n  (h1 : x < y) →\n  (h2 : y > 0) →\n  True"}]}' > "$tmp/$mode"
    "$driver" "$mode" "$tmp/$mode" "$plans" > "$tmp/plan"
    jq -e '(.generated|to_entries|.[0].value|contains("  intro x y h1 h2\n")) and
           (.ids|length)==(if .generated.StatsReleased then 21 else 119 end)' "$tmp/plan" > /dev/null
    for edit in 'del(.rows[0])' '.rows|=reverse' '.rows[0].kind="example"' '.rows[0].id="wrong"'; do
        jq "$edit" "$tmp/$mode" > "$tmp/changed"
        reject "$mode" "$tmp/changed"
    done
done
jq -e '(.generated|length)==8 and (.targets|length)==129 and
       (.generated.TlsReleased1 | contains("rw [h2]\n  exact status h1"))' "$tmp/plan" >/dev/null
jq '.rows[0].class="wrong"' "$tmp/tls" > "$tmp/changed"
reject tls "$tmp/changed"
jq -cn --slurpfile plan "$plans" '{rows:[$plan[0].echo.counts[] | . as $pair | range(0;.[1]) |
    {id:($pair[0]+"#s"+tostring),item:$pair[0],kind:"function",raw:"∀ (x : Int), True"}]}' > "$tmp/echo"
"$driver" echo "$tmp/echo" "$plans" > "$tmp/plan"
jq -e '(.ids|length)==53 and (.targets|length)==55' "$tmp/plan" > /dev/null
jq '.rows[0].item="main::main"' "$tmp/echo" > "$tmp/changed"
reject echo "$tmp/changed"
jq -cn --slurpfile plan "$plans" '{core:$plan[0].crypto.core,
    rows:[range(0;43)|{id:("goal"+tostring), item:"main::sign",kind:"function",class:"bounds",
      raw:"∀ (x : Int), True"}]}' > "$tmp/crypto"
"$driver" crypto "$tmp/crypto" "$plans" > "$tmp/plan"
jq -e '(.ids|length)==43 and (.targets|length)==48' "$tmp/plan" > /dev/null
for edit in '.core="different"' '.rows[0]=.rows[1]'; do
    jq "$edit" "$tmp/crypto" > "$tmp/changed"
    reject crypto "$tmp/changed"
done
echo "Checked Stats, Echo, Crypto and TLS theorem generation and input refusals."
[ -n "$source_dir" ] || exit 0

# These hashes cover complete generated declarations, targets, support
# modules and root lists from the earlier independent implementation.
while read -r mode expected; do
    name=$mode
    if [ "$mode" = stats ]; then name=echo; fi
    if [ "$mode" = files ]; then
        jq -cn --rawfile core "$source_dir/files.json" --slurpfile obs "$source_dir/files.ukehi" \
            --rawfile prelude "$here/../../../Makoto/Prelude.lean" --rawfile v2 "$here/../../../Makoto/V2.lean" \
            --rawfile source "$here/../FilesReleased.lean" --slurpfile plan "$plans" \
            '{core:$core,observed:$obs[0],prelude:$prelude,v2:$v2,source:$source,
              ofuda:{base:$plan[0].files.base,obligations:[$obs[0].goals[]|{axioms:[],depends_on:[]}]}}' > "$tmp/payload"
        for edit in '.core+=" "' '.ofuda.base="wrong"' '.ofuda.obligations[0].depends_on=["extra"]' \
            '.observed.goals|=reverse' '.prelude+=" "' '.v2+=" "' '.source=""'; do
            jq "$edit" "$tmp/payload" > "$tmp/changed"
            reject files "$tmp/changed"
        done
    else
        jq -cn --slurpfile obs "$source_dir/$name.ukehi" --slurpfile exact "$source_dir/$name.statements" \
            '$obs[0].goals as $rows | $exact[0].claims as $claims |
             if ($rows|length)!=($claims|length) then error("incomplete statements") else
             {core:$obs[0].core, rows:[range(0;$rows|length)|$rows[.] + {raw:$claims[.]}]} end' > "$tmp/payload"
    fi
    "$driver" "$mode" "$tmp/payload" "$plans" > "$tmp/plan"
    jq -cS . "$tmp/plan" > "$tmp/ordered"
    [ "$(shasum -a 256 "$tmp/ordered" | cut -d ' ' -f 1)" = "$expected" ] || {
        echo "changed $mode declarations or audit inventory" >&2
        exit 1
    }
    echo "Matched $mode source and audit inventory."
done < "$here/goldens.txt"
