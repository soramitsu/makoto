#!/bin/sh
# A two-record integrity fixture with independently computed digests. Its
# sample envelopes exercise binding only. They do not prove source claims.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler or --native ARTIFACT}
here=$(dirname "$0")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bundle.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

if [ "$compiler" = --native ]; then
    integrity=${2:?supply the path to an independently verified artifact}
    shift
else
    integrity=$tmp/integrity
    cp "$here/tools/integrity.mkt" "$tmp/main.mkt"
    for module in inventory bundle digest files; do
        cp "$here/tools/$module.mkt" "$tmp/"
    done
    cp "$here/tools/files.spec.mkt" "$here/tools/digest.spec.mkt" "$tmp/"
    cp "$here/tools/inventory.spec.mkt" "$here/tools/bundle.spec.mkt" "$tmp/"
    cp "$here/src/lex.mkt" "$here/src/lex.spec.mkt" "$tmp/"
    sh "$here/input.sh" "$tmp" inventory bundle digest files lex > "$tmp/input.mkt"
    "$compiler" < "$tmp/input.mkt" > "$tmp/integrity.c"
    "${CC:-cc}" -std=c11 -O2 "$tmp/integrity.c" -o "$tmp/integrity"
fi

# Hash the exact bytes, including NUL after the domain.
bundle_hash() {
    {
        printf 'makoto.%s.v1\000' "$1"
        cat "$2"
    } > "$tmp/domain"
    if command -v sha256sum >/dev/null 2>&1; then
        answer=$(sha256sum < "$tmp/domain")
    else
        answer=$(shasum -a 256 < "$tmp/domain")
    fi
    printf '%s' "${answer%% *}"
}

dir="$tmp/objects"
mkdir "$dir"
printf 'ABC\000\377' > "$tmp/bin"
artifact=$(bundle_hash artifact "$tmp/bin")
base=$(bundle_hash base "$tmp/bin")
goal=$(bundle_hash goal "$tmp/bin")
evidence() {
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"main::main#s%s.assert.1","profile":"makoto-linear/4","translation":"direct","weights":[[1]]}' \
        "$base" "$goal" "$1" > "$tmp/object"
    object=$(bundle_hash evidence "$tmp/object")
    mv "$tmp/object" "$dir/$object"
    printf '%s' "$object"
}
first=$(evidence 1)
second=$(evidence 2)
obligation() {
    printf '{"axioms":[],"class":"assert","depends_on":[],"evidence":"sha256:%s","goal":"sha256:%s","id":"main::main#s%s.assert.1","span":"src/main.mkt:1:4","status":"proved"}' \
        "$2" "$goal" "$1"
}
{
    printf '{"artifact":{"digest":"sha256:%s","name":"demo","size":5},"assumptions":[],"base":"sha256:%s",' "$artifact" "$base"
    printf '"obligations":['
    obligation 1 "$first"
    printf ','
    obligation 2 "$second"
    printf '],"ofuda":1,"package_policy":{"verdict":"pass"},"summary":{"assumed":0,"open":0,"proved":2,"total":2},"toolchain":{"saniwa_profile":"makoto-linear/4"}}'
} > "$tmp/sample.ofuda"
pin=$(bundle_hash ofuda "$tmp/sample.ofuda")
"$integrity" "$tmp/sample.ofuda" "$pin" "$tmp/bin" "$dir"

# With the combined graph auditor, check only the actual node/edge
# inputs. The producer's illustrative "branches" array is not trusted.
if [ "$#" = 2 ]; then
    auditor=$2
    graph_record() {
        printf '{"evidence":"sha256:%s","graph":{"branches":[[["-1"]]],"columns":[],"included":[],"nodes":[["atom",["%s"]]],"roots":[[0,true]]},"id":"main::main#s%s.assert.1"}\n' "$2" "$3" "$1"
    }
    audit() {
        if command -v sha256sum >/dev/null 2>&1; then
            sum=$(sha256sum < "$tmp/graphs")
        else
            sum=$(shasum -a 256 < "$tmp/graphs")
        fi
        status=0
        "$auditor" "$tmp/sample.ofuda" "$pin" "$tmp/bin" "$dir" "$tmp/graphs" "${3:-${sum%% *}}" > "$tmp/report" 2> "$tmp/diag" || status=$?
        if [ "$status" != "$2" ]; then
            echo "Graph audit failed for $1" >&2
            cat "$tmp/diag" >&2
            exit 1
        fi
        if [ "$2" = 0 ]; then
            grep -q '^2 direct witnesses replayed' "$tmp/report"
        else
            [ ! -s "$tmp/report" ] || exit 1
        fi
    }
    graph_record 1 "$first" -1 > "$tmp/a"
    graph_record 2 "$second" -170141183460469231731687303715884105728 > "$tmp/b"
    cat "$tmp/a" "$tmp/b" > "$tmp/graphs"
    audit valid 0
    audit wrong-pin 1 "$first"
    cat "$tmp/b" "$tmp/a" > "$tmp/graphs"
    audit reversed 1
    cat "$tmp/a" "$tmp/b" "$tmp/a" > "$tmp/graphs"
    audit trailing 1
    cp "$tmp/a" "$tmp/graphs"
    audit incomplete 1
    for value in 0 1 -0 -01 -170141183460469231731687303715884105729; do
        graph_record 1 "$first" "$value" > "$tmp/graphs"
        cat "$tmp/b" >> "$tmp/graphs"
        audit "invalid cell $value" 1
    done
    graph_record 1 "$second" -1 > "$tmp/graphs"
    cat "$tmp/b" >> "$tmp/graphs"
    audit evidence 1
    # Authenticate the changed certificate, its Ofuda and the new graph
    # record so the prepared receipt reaches the same arithmetic checker.
    cp "$tmp/sample.ofuda" "$tmp/unprepared"
    original=$pin
    prepared() {
        cert=$(sed 's/"profile"/"prepared":true,"profile"/' "$dir/$first" | sed "$3")
        printf '%s' "$cert" > "$tmp/object"
        digest=$(bundle_hash evidence "$tmp/object")
        mv "$tmp/object" "$dir/$digest"
        sed "s/$first/$digest/" "$tmp/unprepared" > "$tmp/sample.ofuda"
        pin=$(bundle_hash ofuda "$tmp/sample.ofuda")
        graph_record 1 "$digest" "$4" > "$tmp/graphs"
        cat "$tmp/b" >> "$tmp/graphs"
        audit "$1" "$2"
    }
    prepared prepared 0 '' -1
    grep -q '2 fresh direct witnesses generated' "$tmp/report"
    prepared prepared-false 1 's/true/false/' -1
    prepared prepared-zero-weight 1 's/\[1\]/[0]/' -1
    prepared prepared-wrong-row-count 1 's/\[1\]/[1,1]/' -1
    prepared prepared-false-graph 1 '' 1
    cp "$tmp/unprepared" "$tmp/sample.ofuda"
    pin=$original
    echo 'Pinned graph audit passed for direct and prepared direct receipts with 14 refusals'
fi

reject() {
    label=$1
    shift
    status=0
    "$integrity" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then
        printf 'Expected integrity refusal for %s, got status %s\n' "$label" "$status" >&2
        exit 1
    fi
}

# Recompute the test pin for these mutations so a pin mismatch alone
# cannot account for the refusals.
mutate() {
    changed=$(sed "$2" "$tmp/sample.ofuda")
    printf '%s' "$changed" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/sample.ofuda"; then exit 1; fi
    reject "$1" "$tmp/changed" "$(bundle_hash ofuda "$tmp/changed")" "$tmp/bin" "$dir"
}
mutate assumptions 's/"assumptions":\[\]/"assumptions":[{}]/'
mutate axioms 's/"axioms":\[\]/"axioms":["unexpected"]/'
mutate status 's/"status":"proved"/"status":"open"/'
mutate summary 's/"total":2/"total":3/'
mutate policy 's/"pass"/"fail"/'
mutate duplicate 's/"open":0/"open":0,"open":0/'
mutate size 's/"size":5/"size":6/'
mutate identity "s/$second/$first/"
mutate base "s/$base/$goal/"
mutate filename "s/$first/..\//"

# Change the evidence and both enclosing digests to test profile checks.
constructor() {
    field='"prepared":true,"profile":"makoto-linear/4-closed-constructor/1","translation":"contextual","weights":[[1]]'
    if [ "${3:-}" = lifted ]; then
        field='"prepared":true,"profile":"makoto-linear/4-big-integers/1","translation":"lifted_products","weights":[[1]]'
    fi
    modified=$(printf '%s' "$field" | sed "$2")
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"main::main#s1.assert.1",%s}' "$base" "$goal" "$modified" > "$tmp/object"
    digest=$(bundle_hash evidence "$tmp/object")
    mv "$tmp/object" "$dir/$digest"
    sed "s/$first/$digest/" "$tmp/sample.ofuda" > "$tmp/changed"
    new_pin=$(bundle_hash ofuda "$tmp/changed")
    if [ "$1" = valid ]; then
        "$integrity" "$tmp/changed" "$new_pin" "$tmp/bin" "$dir"
    else
        reject "$1" "$tmp/changed" "$new_pin" "$tmp/bin" "$dir"
    fi
}
constructor valid ''
constructor preparation 's/"prepared":true,//'
constructor false 's/true/false/'
constructor translation 's/contextual/direct/'
constructor profile 's|constructor/1|constructor/2|'
constructor weights 's/\[1\]/[2]/'
constructor extension 's/"weights"/"unexpected":0,"weights"/'

# A prepared product receipt may contain more rows than a direct branch.
# These checks cover its framing only. They do not establish the goal.
wide=$(awk 'BEGIN { for (i=0; i<223; ++i) printf "0,"; print "1" }')
constructor valid "s/\\[1\\]/[$wide]/" lifted
constructor lifted-count "s/\\[1\\]/[0,$wide]/" lifted
constructor lifted-prepared 's/"prepared":true,//' lifted
constructor lifted-false 's/true/false/' lifted
constructor lifted-profile 's|-big-integers/1||' lifted
constructor lifted-translation 's/lifted_products/direct/' lifted
constructor lifted-extra 's/"weights"/"unexpected":0,"weights"/' lifted
constructor lifted-empty 's/\[1\]/[]/' lifted
constructor lifted-zero 's/\[1\]/[0]/' lifted
constructor lifted-negative 's/\[1\]/[-1]/' lifted
constructor lifted-string 's/\[1\]/["1"]/' lifted
constructor lifted-branches 's/\[1\]/[1],[0]/' lifted

reject domain "$tmp/sample.ofuda" "$(bundle_hash artifact "$tmp/sample.ofuda")" "$tmp/bin" "$dir"
printf 'abc\000\377' > "$tmp/other"
reject artifact "$tmp/sample.ofuda" "$pin" "$tmp/other" "$dir"
mv "$dir/$second" "$tmp/saved"
reject missing "$tmp/sample.ofuda" "$pin" "$tmp/bin" "$dir"
ln -s ../saved "$dir/$second"
reject symlink "$tmp/sample.ofuda" "$pin" "$tmp/bin" "$dir"
rm "$dir/$second"
cp "$dir/$first" "$dir/$second"
reject contents "$tmp/sample.ofuda" "$pin" "$tmp/bin" "$dir"
echo 'Bundle integrity fixture and 32 refusals passed'
