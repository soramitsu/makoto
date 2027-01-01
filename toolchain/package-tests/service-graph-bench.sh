# The benchmark programs of the learned graph functions, through their public
# scripts. Times differ in each run, so the report is checked here: counts of
# each workload against the original ones, and every statistic against the
# measured pairs. The scripts need jq and clang, and host operations that are
# newer than the reference program, so service-graph-bench.txt has no digest
# or number of it: every value is stated here.
. "$here/lib.sh"
for name in jq clang; do command -v $name > /dev/null || skip "because the benchmark needs $name"; done
export KAMOTSU_EVIDENCE_CACHE="$work/evidence"
bench() { # STATUS EXAMPLE TRIALS ARGUMENT ...
    want=$1 example=$2 trials=$3
    shift 3
    rm -f 'graph report.json'
    status=0
    sh "$root/examples/$example/benchmark.sh" --kamotsu "$tool" --makotoc "$makotoc" --trials "$trials" \
        --report "$work/graph report.json" "$@" > said 2>&1 || status=$?
    [ "$status" = "$want" ] || { cat said >&2; echo "$0: $example ended with $status" >&2; exit 1; }
    note "$example --trials $trials $*: $status"
    if [ "$want" != 0 ]; then must test ! -e 'graph report.json'; return; fi
    flat 'graph report.json' > report
}
# The report has these members with these values, given one in a line.
states() { while read -r member; do must grep -qxF ".$member" report; done; }
# The object at PATH has so many members, and so none that is not stated.
members() { must test "$(AT=".$1." awk 'index($0, ENVIRON["AT"]) == 1' report | wc -l | tr -d ' ')" = "$2"; }
# The contexts at PATH are these bytes and no others.
contexts() { # PATH BYTE ...
    at=$1
    shift
    i=0
    for byte do must grep -qxF "$at[$i][0] $byte" report; i=$((i+1)); done
    must test "$(AT="$at[" awk 'index($0, ENVIRON["AT"]) == 1' report | wc -l | tr -d ' ')" = $#
}
# Nodes, edges, budget, rows, longest output and number of empty outputs of
# each workload, from the original seeded generator.
shapes() { # SHAPE ...
    printf '%s\n' "$@" > shapes
    awk '
        FNR == NR { shape[NR - 1] = $0; shapes = NR; next }
        function get(name) { return value[".workloads[" w "]." name] }
        function equal(name, want) { if (get(name) != want) { print "workload " w ": " name " is " get(name) " and not " want; bad = 1 } }
        # Two texts of a number that differ in rounding only.
        function near(name, want,    d) { d = get(name) - want; if (d < 0) d = -d; if (d > want * 1e-12) { print "workload " w ": " name " is " get(name) " and not " want; bad = 1 } }
        { at = index($0, " "); value[substr($0, 1, at - 1)] = substr($0, at + 1) }
        END {
            if (value[".sender_pairs"] != 65536 || value[".fallback_checks"] != 8 || value[".fit.proof.assumptions"] != 0 ||
                value[".fit.equivalence.status"] != "\"proved\"") { print "another equivalence"; bad = 1 }
            if (value[".learn_command_ns"] + 0 <= 0 || value[".equivalence_replay_ns"] + 0 <= 0) { print "no time for learning"; bad = 1 }
            for (w = 0; (".workloads[" w "].nodes") in value; w++) {
                split(shape[w], f, " ")
                equal("graphs", 16); equal("nodes", f[1]); equal("edges", f[2]); equal("steps", f[3])
                equal("output_rows", f[4]); equal("max_output_rows", f[5]); equal("empty_outputs", f[6])
                each = int(65536 / (16 * (f[1] + f[2]) + f[4])); if (each < 1) each = 1
                items = 16 * each
                equal("items", items); equal("first_side[0]", 0); equal("first_side[1]", 1)
                for (more = split("first_side[2] paired_batch_ns[0][2] paired_batch_ns[1][2] paired_batch_ns[2][0]", none, " "); more; more--)
                    if ((".workloads[" w "]." none[more]) in value) { print "workload " w " has " none[more]; bad = 1 }
                # As numbers: the parts of a line are text, and "10" is less than "5".
                a = get("paired_batch_ns[0][0]") + 0; b = get("paired_batch_ns[0][1]") + 0
                c = get("paired_batch_ns[1][0]") + 0; d = get("paired_batch_ns[1][1]") + 0
                if (a <= 0 || b <= 0 || c <= 0 || d <= 0) { print "workload " w ": no time"; bad = 1; continue }
                equal("learned_wins", (a > b) + (c > d))
                near("exact_ns_per_item", (a + c) / (2 * items))
                near("learned_ns_per_item", (b + d) / (2 * items))
                near("median_paired_speedup", (a / b + c / d) / 2)
            }
            if (w != shapes) { print w " workloads and not " shapes; bad = 1 }
            exit bad
        }' shapes report >&2 || exit 1
    note 'counts and statistics are right'
}

bench 2 learn-function-table 3
bench 2 learn-custom-stop 2 --failures
bench 2 learn-function-graph 2 --all-inputs --failures
bench 0 learn-function-table 2
shapes '1 1 0 0 0 16' '1 1 1 8 1 8' '8 12 3 24 3 8' '8 12 257 2056 257 8' '64 4096 8 64 8 8' '4096 0 2048 0 0 16' '4096 4096 512 4096 512 8' '1 1 65537 524296 65537 8'
states << 'END'
boundary_checks 1792
symbolic_fit_refused true
finite_domain.inputs 352
finite_domain.unseen 352
finite_domain.output_rows 8874
fit.equivalence.method "exhaustive-interpreter-v1"
END
members finite_domain 3
set -- '1 1 0 0 0 16' '8 12 1 12 1 4' '8 12 257 3084 257 4' '8 12 513 4350 512 4' '64 4096 512 6144 512 4' '4096 0 1025 0 0 16' '4096 4096 65536 6144 512 4' '1 1 131073 3354 512 7'
bench 0 learn-custom-stop 2 --all-inputs
shapes "$@"
states << 'END'
boundary_checks 768
finite_domain.inputs 204
finite_domain.unseen 204
finite_domain.output_rows 16835
fit.model.predicate.function "flow::halt"
fit.equivalence.method "core-identity-v1"
END
members finite_domain 3
bench 0 learn-function-graph 2 --failures
shapes "$@"
states << 'END'
boundary_checks 768
finite_domain.inputs 24
finite_domain.unseen 23
finite_domain.output_rows 532
fit.equivalence.method "exhaustive-allocations-v1"
fit.equivalence.paths 56
END
members finite_domain 3
bench 0 learn-generalize-graph 2
shapes '1 1 0 0 0 16' '8 12 1 8 1 8' '8 12 257 2056 257 8' '8 12 768 5160 765 8' '64 4096 512 3414 512 9' '4096 0 1025 4112 257 0' '4096 4096 65536 4973 765 9' '1 1 131073 5568 765 8'
states << 'END'
boundary_checks 768
finite_domain.inputs 352
finite_domain.unseen 352
finite_domain.output_rows 46632
finite_domain.coordinates 46632
native_contexts.total 256
native_contexts.unseen_in_training 235
native_contexts.outside_both_fixtures 230
fit.model.output_length "generalize"
fit.equivalence.method "exhaustive-interpreter-v1"
END
members finite_domain 4
members native_contexts 3
contexts .training_contexts 2 4 6 8 10 12 14 16 20 24 28 38 40 52 66 80 102 130 178 222 252
contexts .proof_fixture_contexts 0 1 3 39 251
workload=0
# Each budget of a graph size has the same seed.
for size in 1 8 8 8 64 4096 4096+ 1; do
    case $size in
    1) set -- 17 59 115 129 147 165 185 191 237 254 ;;
    8) set -- 11 17 93 193 239 254 255 ;;
    64) set -- 17 45 47 123 159 254 255 ;;
    4096) set -- 0 ;;
    4096+) set -- 17 101 125 193 253 254 255 ;;
    esac
    contexts ".workloads[$workload].contexts" "$@"
    workload=$((workload+1))
done
note 'the contexts are those of the seeded generator'
