#!/bin/sh
# The package checker binds every copied receipt to its obligation. Check
# the same release and observer bytes again after the independent Lean run.
set -eu
contract_input() {
    case "$1" in
        crypto|tls) zip=$provider/$1.zip;;
        *) zip=$reviewed/$1.zip;;
    esac
    "$S1_CONTRACTS" "$2" "$1" "$job/before-$1/json" "$job/before-$1/ofuda" \
        "$zip" "$tree/$1"
}
probe_package() (
    lean_run --run "$here/${root}Probe.lean" "$tree/$1" "$1" >"$job/$1.out" ||
        { tail -c 3500 "$job/$1.out" >&2; exit 1; }
)
probe_control() (
    label=$1
    shift
    check_probe "$label" "$@" >"$job/$label.checked"
)
launch() {
    "$@" </dev/null &
    workers="$workers $!"
    running=$((running+1))
    if [ "$running" -ge "$jobs" ]; then join_workers; fi
}
mkdir "$work"
tree=$(absolute "$work")
sh "$here/service/package.sh" octet "$reviewed/octet.zip" "$here/OctetData.lean" \
    "$here/OctetEvidence.lean" >"$job/octet"
root=$(host text "$job/plan" root)
suite=$(host text "$job/plan" package)
packages=$("$S1_COMPARISON" packages "$suite")
delimiter='['
for name in $packages; do
    inventory "$name" "$job/before-$name"
    mkdir "$tree/$name"
    contract_input "$name" stage >"$job/tag-$name"
    printf '%s["%s",' "$delimiter" "$name" >>"$job/tags"
    cat "$job/tag-$name" >>"$job/tags"
    printf ',' >>"$job/tags"
    host value "$job/before-$name/result" bodies >>"$job/tags"
    printf ']' >>"$job/tags"
    delimiter=','
done
printf ']' >>"$job/tags"
"$S1_CONTRACTS" suite "$job/tags" >"$job/expected"
closure "$root"
calls replay "$task" "$job/wire" >"$job/stage"
host text "$job/stage" audit >"$job/check.lean"
host probes "$job/plan" "$job/stage" >"$job/probes"
host names "$job/stage" pending >"$job/pending"
if [ -n "$services" ]; then
    service_cache=$(absolute "$services")
    calls services "$task" "$job/wire" >"$job/routes"
    host list "$job/routes" >"$job/available"
    # Keep the original partition of checked dependencies. Only pending
    # service modules may be reused from the optional services tree.
    : >"$job/cached"
    : >"$job/remaining"
    while IFS= read -r name; do
        if grep -Fqx "$name" "$job/available"; then
            echo "$name" >>"$job/cached"
        else
            echo "$name" >>"$job/remaining"
        fi
    done <"$job/pending"
    mv "$job/remaining" "$job/pending"
fi
replay "$(absolute "$proof")"
if [ "$jobs" -gt 3 ]; then jobs=3; fi
workers='' running=0
for name in $packages; do launch probe_package "$name"; done
join_workers
sed '$d' "$job/expected" >"$job/rows"
{
    for name in $packages; do
        IFS= read -r expected || fail 'missing program verdict'
        printf '%s\n' "$expected" >"$job/want-row"
        cmp "$job/want-row" "$job/$name.out"
        cat "$job/$name.out"
    done
    if IFS= read -r extra; then fail 'extra program verdict'; fi
} <"$job/rows"
while read -r label keys; do
    set --
    for name in $keys; do set -- "$@" "$tree/$name/core.json"; done
    launch probe_control "$label" "$@"
done <"$job/probes"
join_workers
while read -r label keys; do cat "$job/$label.checked"; done <"$job/probes"
for name in $packages; do
    unchanged "$name"
    contract_input "$name" verify >"$job/verified"
    cmp "$job/tag-$name" "$job/verified"
done
tail -n 1 "$job/expected"
