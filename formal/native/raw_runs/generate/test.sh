#!/bin/sh
# Compare the generated programs with what the former Rust generators left:
# the digests of 16 edited records (data_cases/records.jsonl), the published
# counts of all batches (counts.txt) and the verdicts that each change of the
# validator turns over (plans.json). The digests of all these files stand in
# ../generated.txt. They were taken when the files gave the stored digest of the
# report on the Rust programs.
#   test.sh COMPILER [--batches] [--controls]
# --batches writes all batches of the four families and compares the counts.
# --controls builds the generator once more for each change of the validator.
# S1_DATA_DRIVER and S1_RAW_RUNS name built programs of data_cases and of the
# directory above. KAMOTSU builds them otherwise.
set -eu
export LC_ALL=C
usage() { echo 'usage: test.sh COMPILER [--batches] [--controls]' >&2; exit 2; }
[ "$#" -ge 1 ] || usage
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
cases=$root/formal/lean/audit/S1/data_cases
compiler=$1 batches=no controls=no
shift
for option in "$@"; do
    case $option in --batches) batches=yes;; --controls) controls=yes;; *) usage;; esac
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${S1_DATA_DRIVER:-}" ]; then
    mkdir "$tmp/driver"
    sh "$cases/build.sh" "$tmp/driver"
    S1_DATA_DRIVER=$tmp/driver/target/debug/s1_data_cases
fi
if [ -z "${S1_RAW_RUNS:-}" ]; then
    mkdir "$tmp/raw"
    cp -R "$here/../Kamotsu.toml" "$here/../src" "$tmp/raw/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/raw" build >&2
    S1_RAW_RUNS=$tmp/raw/target/debug/raw_runs
fi
export S1_DATA_DRIVER
sh "$here/build.sh" "$compiler" "$tmp/calls" calls
sh "$here/build.sh" "$compiler" "$tmp/duty" duty

# Status 1, nothing on standard output and the expected reason.
reject() {
    reason=$1
    shift
    rc=0
    "$@" >"$tmp/out" 2>"$tmp/error" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || ! grep -qF -- "$reason" "$tmp/error"; then
        echo "expected '$reason' from $*, got status $rc" >&2
        exit 1
    fi
}
# One digest for the names and bytes of all files in a folder.
stored() { awk -v f="$1" -v d="$2" '$1==f&&$2==d{print $3}' "$here/../generated.txt"; }
bytes() { (cd "$1" && shasum -a 256 -- *) | shasum -a 256 | cut -d' ' -f1; }
mkdir "$tmp/new" "$tmp/none"
reject 'usage: calls' "$tmp/calls"
reject 'usage: calls' "$tmp/calls" "$tmp/new" values
reject 'usage: calls' "$tmp/calls" "$tmp/new" values x
reject 'usage: calls' "$tmp/calls" "$tmp/new" values 1001
reject 'no such family' "$tmp/calls" "$tmp/new" other 0
reject 'cannot write' "$tmp/calls" "$tmp/absent" values 0
[ ! -e "$tmp/absent" ]
rmdir "$tmp/new"
reject 'usage: duty' "$tmp/duty"
reject 'no accepted program' "$tmp/duty" "$tmp/none"
printf '{"fns":[' >"$tmp/none/bad.accepted.json"
reject 'usage: duty' "$tmp/duty" "$tmp/none"
[ ! -e "$tmp/none/bad.accepted.duty" ]

# The directed programs, and the 16 records whose edited bytes were stored.
mkdir "$tmp/directed"
for family in values loans slices vectors; do
    mkdir "$tmp/directed/$family"
    "$tmp/calls" "$tmp/directed/$family" "$family" 0
    [ "$family" = values ] || "$tmp/duty" "$tmp/directed/$family"
done
sh "$cases/check.sh" --observed "$tmp/directed"
# A second run finds the files of the first.
reject 'cannot write' "$tmp/calls" "$tmp/directed/values" values 0

if [ "$batches" = yes ]; then
    while read -r family groups functions accepted refused runs others produced goals declined; do
        case $family in values|slices) count=100;; loans) count=60;; vectors) count=80;; esac
        full=$tmp/full/$family
        mkdir -p "$full"
        "$tmp/calls" "$full" "$family" "$count"
        [ "$family" = values ] || "$tmp/duty" "$full"
        # The directed programs do not depend on the number of batches.
        for file in "$tmp/directed/$family"/*; do cmp "$file" "$full/${file##*/}"; done
        "$S1_RAW_RUNS" "$full" calls >"$tmp/inventory"
        found=$(jq -r 'def total(k): [.batches|to_entries[]|select(.key|endswith(k))|.value.rows]|add;
            [(.groups|add),(.functions|add),.groups.accepted,.groups.refused,total(".accepted"),total(".refused"),.goals[]]|join(" ")' "$tmp/inventory")
        [ "$found" = "$groups $functions $accepted $refused $runs $others $produced $goals $declined" ] ||
            { echo "$family has the counts $found" >&2; exit 1; }
        # The counts do not see the text of an answer. The digest has the bytes.
        found=$(bytes "$full") digest=$(stored "$family" generated)
        [ "$found" = "$digest" ] || { echo "$family has other bytes than the stored batches: $found" >&2; exit 1; }
        echo "$family: $groups groups, $functions functions, $runs and $others runs, $goals goals, as published."
    done <"$here/counts.txt"
fi

if [ "$controls" = yes ]; then
    count=0
    jq -r 'to_entries[]|.key as $f|.value.runs|to_entries[]|[$f,.key,(.value[2]|sort|join(" "))]|@tsv' "$cases/plans.json" >"$tmp/edits"
    while IFS="$(printf '\t')" read -r family label expected; do
        module=$(awk -v f="$family" -v l="$label" '$1==f&&$2==l&&$3=="makoto"{print $4}' "$cases/sources.txt")
        mkdir "$tmp/edit" "$tmp/edit/out"
        "$S1_DATA_DRIVER" validator "$family" "$cases/plans.json" "$label" "$root/toolchain/validate/$module.mkt" >"$tmp/edit/$module.mkt"
        sh "$here/build.sh" "$compiler" "$tmp/edit/calls" calls "$module=$tmp/edit/$module" </dev/null
        "$tmp/edit/calls" "$tmp/edit/out" "$family" 0 </dev/null
        # The programs that are accepted only now are those of the plan. Others
        # may be refused: an argument that is copied stays live, for example, and
        # is missed at the return.
        for file in "$tmp/edit/out"/case_*.accepted.json; do
            name=${file##*/}
            [ -e "$tmp/directed/$family/$name" ] || printf '%s\n' "$name"
        done | sed 's/^case_//;s/\.accepted\.json$//' | sort >"$tmp/found"
        [ "$(tr '\n' ' ' <"$tmp/found")" = "$expected " ] || { echo "$family $label accepts other programs:" >&2; cat "$tmp/found" >&2; exit 1; }
        # The runs of these programs, which are mostly ill-formed.
        mkdir "$tmp/edit/selected"
        "$S1_RAW_RUNS" "$tmp/edit/out" select-cases "$tmp/directed/$family" "$tmp/edit/selected" "$expected"
        digest=$(stored "$family" "changed/$label")
        found=$(bytes "$tmp/edit/selected")
        [ "$found" = "$digest" ] || { echo "$family $label has other bytes than the stored runs: $found" >&2; exit 1; }
        rm -rf "$tmp/edit"
        echo "$family $label: $expected"
        count=$((count+1))
    done <"$tmp/edits"
    [ "$count" = 20 ]
    echo 'Each of the 20 changes of the validator lets exactly its programs through.'
fi
