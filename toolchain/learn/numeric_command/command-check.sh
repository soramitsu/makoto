#!/bin/sh
# Prove what the modules here propose, attempt by attempt, as the learn
# command does with --selection static.
#   command-check.sh KAMOTSU MAKOTOC PROGRAM [CASE ...]
# KAMOTSU and MAKOTOC are the programs of a distribution, PROGRAM is the
# learn-fit of build.sh. Without a CASE every run of cases.txt is made.
#
# A package gets the body of one attempt after the other until
# `kamotsu test` accepts it. Then its Core is checked on all rows
# (`validation`). Where the recorded command of check.sh refuses every
# attempt, that has to happen here too. Otherwise the package has to be the
# recorded one, except for the runs of `newer` below.
# What the tests in crates/kamotsu/src/commands/learn/cases and
# crates/kamotsu/tests/learn.rs say about the reports follows at the end.
set -eu
umask 022
[ "$#" -ge 3 ] || { echo "usage: command-check.sh KAMOTSU MAKOTOC PROGRAM [CASE ...]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
command=$(absolute "$1")
compiler=$(absolute "$2")
program=$(absolute "$3")
shift 3
wanted=" $* "
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lnum-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/cache" "$tmp/home"
export TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache" HOME="$tmp/home"
gzip -dc "$root/toolchain/learn/numeric_command/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
# An error tree of one leaf is within the error of these runs and costs less
# than the recorded tree.
newer=" around-file span-tree "
failed=0
count=0
chain=0
name=
fail() { echo "command-check.sh: $name: $*" >&2; failed=1; }
has() { case $(cat "$tmp/$1") in *"$2"*) ;; *) fail "$1 has no $2" ;; esac; }

while read -r name package words; do
    case $wanted in "  "|*" $name "*) ;; *) continue ;; esac
    [ ! -f "$saved/$name/refusal" ] || continue
    count=$((count+1))
    : > "$tmp/options"
    module=
    before=
    for word in $words; do
        if [ "$before" = --as ]; then module=${word%%::*}; fi
        before=$word
        case $word in @*) word=$saved/inputs/${word#@} ;; esac
        printf '%s\0' "$word" >> "$tmp/options"
    done
    file=src/$module.mkt
    total=1
    i=0
    while [ "$i" -lt "$total" ]; do
        rm -rf "$tmp/candidate"
        cp -R "$saved/packages/$package" "$tmp/candidate"
        chmod -R u+w "$tmp/candidate"
        "$program" "$saved/cores/$package" "$tmp/options" "$i" "$saved/packages/$package/$file" > "$tmp/out"
        total=$(grep -c '^attempt: ' "$tmp/out")
        awk 'on { print } /^model: /{ on = 1 }' "$tmp/out" > "$tmp/candidate/$file"
        code=0
        "$command" --package "$tmp/candidate" test > "$tmp/log" 2>&1 < /dev/null || code=$?
        [ "$code" != 0 ] || break
        # A refusal is an open obligation and not a fault of the program text.
        if [ "$code" != 1 ] || ! grep -q '^error\[K020[18]\]' "$tmp/log"; then fail "attempt $i: exit status $code, $(grep '^error' "$tmp/log" | sed -n 1p)"; break; fi
        i=$((i+1))
    done
    echo "$name: $i of $total attempts refused"
    if [ -f "$saved/$name/unproved" ]; then
        [ "$i" = "$total" ] || fail "attempt $i has a proof"
        continue
    fi
    if [ "$i" = "$total" ]; then fail "no attempt has a proof"; continue; fi
    case $newer in
        *" $name "*) ! cmp -s "$tmp/candidate/$file" "$saved/$name/$module.mkt" || fail "the recorded module again" ;;
        *) cmp "$tmp/candidate/$file" "$saved/$name/$module.mkt" || fail "another module" ;;
    esac
    "$compiler" emit-core "$tmp/candidate" > "$tmp/new" 2> "$tmp/log" || { fail "no Core: $(sed -n 1p "$tmp/log")"; continue; }
    "$program" "$saved/cores/$package" "$tmp/options" "$i" "$saved/packages/$package/$file" "$tmp/new" > "$tmp/out" 2> "$tmp/log" ||
        { fail "$(cat "$tmp/log")"; continue; }
    sed -n 's/^model: //p' "$tmp/out" > "$tmp/model"
    sed -n 's/^validation: //p' "$tmp/out" > "$tmp/validation"
    sed -n "s/^attempt: //p" "$tmp/out" | sed -n "$((i+1))p" > "$tmp/attempt"

    # The rows of a run with --probes, one on each line.
    tr '[{' '\n\n' < "$tmp/validation" | sed -n '/^[0-9][0-9,]*\],/{s/\].*//;p;}' | tr ',' '\n' > "$tmp/path"
    probes() { # POOL BUDGET
        has validation '"sampling":"adaptive"'
        has validation '"exhaustive":false'
        has validation "\"inputs\":$2,"
        has validation "\"exact\":$2,"
        has model "\"observations\":$2,"
        has validation "\"pool_size\":$1,"
        [ "$(sort -un "$tmp/path" | wc -l | tr -d ' ')" = "$2" ] && [ "$(wc -l < "$tmp/path" | tr -d ' ')" = "$2" ] || fail "the indices are not $2 different ones"
        [ "$(sort -n "$tmp/path" | tail -n 1)" -lt "$1" ] || fail "an index is not below $1"
    }
    exact() { # SAMPLING EXHAUSTIVE EXACT
        has validation "\"sampling\":\"$1\""
        has validation "\"exhaustive\":$2"
        has validation "\"exact\":$3,"
    }
    case $name in
        band-3)
            # exhaustive_fit_retries_when_the_cheapest_model_breaks_the_contract
            # proof_failure_advances_to_a_different_architecture
            exact exhaustive true 256
            has validation '"total_error":0'
            has validation '"max_error":0'
            [ "$i" -gt 0 ] || fail "the first attempt has a proof"
            has model '"family":"tree"'
            has model '"tree":{"feature":0,'
            has model '"refit_rows":256' ;;
        dist-ten)
            # provided_rows_check_the_input_domain_and_replay_the_full_contract
            # sampled_error_is_distinct_from_proof_and_unseen_inputs
            exact provided false 10
            has model '"family":"relu"'
            has model '"hidden":[{' ;;
        pair-128|record-128)
            # generated_samples_reconstruct_signed_coordinates_and_a_boolean
            # sampled_structured_output_restores_signed_array_and_boolean_fields
            exact generated false 128
            has model '"family":"product"'
            has attempt '0 0 0'
            [ "$i" = 0 ] || fail "attempt $i is the first with a proof" ;;
        drift-256)
            # unique_empty_and_nonempty_results_allow_endpoint_only_code
            exact generated false 256
            has model '"encoder":"sequence"'
            has model '"active_features":["first","last"]'
            has attempt endpoints
            has validation '"inputs_digest":"sha256:'
            [ "$i" = 0 ] || fail "attempt $i is the first with a proof" ;;
        drift-32)
            # generated_sequence_probes_keep_vectors_aligned_with_their_features
            probes 128 32
            has model '"encoder":"sequence"'
            has model '"active_features":["first","last"]' ;;
        band-32)
            # probing_a_byte_domain_still_requires_all_four_band_contracts
            probes 256 32
            has model '"family":"tree"'
            awk '{ n[$1 < 32 ? 0 : $1 < 128 ? 1 : $1 < 208 ? 2 : 3]++ } END { exit !(n[0] && n[1] && n[2] && n[3]) }' "$tmp/path" || fail "a band has no row" ;;
        meter-12)
            # probe_indices_replay_provided_records_in_measurement_order
            probes 16 12 ;;
        tone-300)
            # a_different_channel_and_default_destination_use_the_selected_names
            has model '"divisor":300'
            exact exhaustive true 65536
            grep -q 'pixel / 300' "$tmp/candidate/$file" || fail "no quotient by 300" ;;
        auto-*)
            # automatic_search_selects_distinct_models_and_replays_each_contract
            case $name in
                auto-band) kind=tree; rows=256; same=256 ;;
                auto-dist) kind=relu; rows=65536; same=65536 ;;
                auto-score) kind=affine; rows=65536; same=65536 ;;
                auto-corrected) kind=affine; rows=256; same=128 ;;
            esac
            exact exhaustive true "$same"
            has validation "\"inputs\":$rows,"
            has model '"architecture":"auto"'
            case $(cat "$tmp/model") in *'"validation_rows":0'*) fail "no validation rows" ;; esac
            # The model and the selected trial have this family.
            [ "$(awk -v n="$(sed 's/.*"selected_trial":\([0-9]*\).*/\1/' "$tmp/model")" '{ k = split($0, t, /"family":"/); sub(/".*/, "", t[n+3]); sub(/".*/, "", t[2]); print t[2], t[n+3] }' "$tmp/model")" = "$kind $kind" ] ||
                fail "another family than $kind"
            # Each search of that test starts from the package of the one before.
            [ -d "$tmp/chain" ] || cp -R "$saved/packages/$package" "$tmp/chain"
            chmod -R u+w "$tmp/chain"
            cp "$tmp/candidate/$file" "$tmp/chain/$file"
            chain=$((chain+1)) ;;
        tone-accuracy|tone-latency)
            # accuracy_search_recovers_exact_rounding_while_static_latency_prefers_a_shift
            if [ "$name" = tone-accuracy ]; then has model '"divisor":257'; has validation '"max_error":0'; else has model '"divisor":256'; has validation '"max_error":1'; fi
            [ "$i" = 0 ] || fail "attempt $i is the first with a proof" ;;
    esac
done < "$saved/cases.txt"
if [ "$chain" = 4 ]; then
    name=chain
    "$command" --package "$tmp/chain" fmt --check > "$tmp/log" 2>&1 < /dev/null || fail "$(sed -n 1,3p "$tmp/log")"
    "$command" --package "$tmp/chain" test > "$tmp/log" 2>&1 < /dev/null || fail "$(grep '^error' "$tmp/log" | sed -n 1,3p)"
fi

[ "$failed" = 0 ] || exit 1
echo "$count runs passed"
