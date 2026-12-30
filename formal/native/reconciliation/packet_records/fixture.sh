#!/bin/sh
# fixture.sh DIR [pins]: write modeled packets, a checkout with the files
# that they name, and pins of these inputs. The sizes are those that the
# readers require. The contents are made up and qualify nothing. With pins,
# only record the present digests of the release folders again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
mkdir -p "$1"
cd "$1"
sha() {
    if command -v sha256sum >/dev/null 2>&1; then set -- "$(sha256sum <"$1")"; else set -- "$(shasum -a 256 <"$1")"; fi
    printf '%s\n' "${1%% *}"
}
# The digest of a folder: a sorted object of names and digests.
frozen() {
    (cd "$1"; find . -type f | sed 's,^\./,,' | while read -r name; do printf '%s %s\n' "$name" "$(sha "$name")"; done) |
        jq -RnjS '[inputs | split(" ") | {(.[0]): .[1]}] | add' >frozen.json
    jq -j 'to_entries | map((.key | tojson) + ": " + (.value | tojson)) | "{" + join(", ") + "}"' frozen.json >frozen.text
    sha frozen.text
    rm frozen.json frozen.text
}
release_pins() {
    jq -n --arg l "$(frozen release/loop)" --arg r "$(frozen release/regression)" --arg d "$(frozen release/drop-review)" \
        --arg o "$(sha release/regression/post_repair.py)" '{"drop-review":$d, loop:$l, regression:$r, observer:$o, previous:3}' >pins.json
}
if [ "${2:-}" = pins ]; then release_pins; exit 0; fi
rows() { # COUNT PREFIX: obligations of one report
    jq -nc --argjson n "$1" --arg p "$2" '[range($n) | {id:"\($p)::f\(.)", goal_digest:"\($p)-\(.)", replayed:true, open_reason:null}]'
}

# 1. The release packet of the semantics stage.
r=release
mkdir -p $r/regression/coverage $r/loop/masks $r/drop-review $r/core $r/tasks repo/crates/makoto-interp/src repo/src
echo 'old interpreter' >$r/core/exec.rs
echo 'new interpreter' >repo/crates/makoto-interp/src/exec.rs
exec=crates/makoto-interp/src/exec.rs
for side in previous toolchain; do
    file=$r/core/exec.rs
    if [ $side = toolchain ]; then file=repo/$exec; fi
    jq -nc --arg exec $exec --arg sha "$(sha $file)" \
        '[[$exec,$sha]] + [range(670) | ["src/s\(.).rs","digest \(.)"]]' >$r/regression/${side}_sources.json
done
echo x >repo/src/x
x=$(sha repo/src/x)
awk -v x="$x" 'BEGIN { for (i = 0; i < 1449; i++) {
    file = "repo/src/x" i; print "x" >file; close(file); print x "  src/x" i } }' >$r/regression/inputs.sha256
echo "$x  src/__pycache__/skipped.pyc" >>$r/regression/inputs.sha256
echo same >$r/regression/before.sha256
cp $r/regression/before.sha256 $r/regression/after.sha256
echo 'the archived observer' >$r/regression/post_repair.py
echo 'Lean output' >$r/tasks/lean.txt
echo "Matched 9363 rows of $(sha $r/tasks/lean.txt)" >$r/regression/post_repair.log
echo 'test result: ok. 38 passed; 0 failed; 0 ignored' >$r/regression/native_proofs.log
echo 'test result: ok. 2 passed; 0 failed; 0 ignored' >$r/regression/signed_norito.log
echo '[{"obligations":2747,"assumptions":[],"build":"b"},{"obligations":2804,"assumptions":[],"build":"b"}]' >$r/regression/signed-builds.json
report() { rows "$1" "$2" | jq -c '{open:[], definition_admission_error:null, profile:"makoto-linear/3", replayed:length, obligations:.}'; }
report 2804 norito >$r/regression/coverage/norito.json
jq -c '.obligations |= reverse' $r/regression/coverage/norito.json >$r/regression/previous.json
for name in codec divrem fill ledger mask search; do report 45 $name >$r/regression/coverage/$name.json; done
report 47 transfer >$r/regression/coverage/transfer.json
awk 'BEGIN { for (i = 0; i < 41; i++) print "Mutation rejected by LoopCut: " i }' >$r/loop/loop.log
echo mask >$r/loop/masks/one
echo review >$r/drop-review/notes.txt

# 2. A folder with a report of its files.
mkdir -p folder
echo '{"rows":1}' >folder/targets.json
echo '{"rows":2}' >folder/sites.json
echo unlisted >folder/other
jq -n --arg a "$(sha folder/targets.json)" --arg b "$(sha folder/sites.json)" \
    '{files:{"targets.json":$a,"sites.json":$b}}' >folder/report.json

# 3. The sources of a packet and of its parent.
mkdir -p before root/superseded/src
echo 'src/x as it was' >root/superseded/src/x
jq -n --arg x "$(sha root/superseded/src/x)" --arg y "$x" '{base_commit:"c", source_files:{"src/x1":$y,"src/x":$x,"src/x2":$y}}' >before/sources.json
jq --arg y "$x" '.source_files["src/x"] = $y | .source_files["src/x3"] = $y' before/sources.json >root/sources.json
mkdir -p restored/src
cp repo/src/x1 repo/src/x2 root/superseded/src/x restored/src/

# 4. The assurance packet: coverage, tests, logs and search reports.
compiler=$(echo compiler | sha /dev/stdin)
driver=$(echo driver | sha /dev/stdin)
g=root/regression
mkdir -p $g/coverage $g/coverage-before $g/tests $g/native_audit $g/search before/regression/coverage root/reports-a
cover() { # NAME COUNT PREFIX
    { echo '{"kind":"start"}'; rows "$2" "$3" | jq -c '{kind:"proof-coverage", obligations:.}'; } >$g/coverage/"$1".json
    { rows "$2" "$3" | jq -c '{obligations:reverse, kind:"proof-coverage"}'; echo '{"kind":"end"}'; } >$g/coverage-before/"$1".json
}
cover fix-codec 45 codec
cover pin 2804 norito
cover sha2 4 sha2
cp $r/regression/coverage/codec.json $r/regression/coverage/norito.json before/regression/coverage/
cat >$g/tests/workspace.log <<'END'
running 3 tests
test a::first ... ok
test a::needs_a_path ... FAILED
test a::slow - should panic ... FAILED
test result: FAILED. 1 passed; 2 failed; 0 ignored
test result: ok. 4 passed; 0 failed; 1 ignored
END
cat >$g/tests/rerun.log <<'END'
test a::slow ... ok
test result: ok. 1 passed; 0 failed; 0 ignored
END
printf 'compiler %s\ntest result: ok. 2 passed; 0 failed; 0 ignored\ncompiler %s\nsigned exit 0\n' "$compiler" "$compiler" >$g/signed_norito.log
a=$(echo ofuda | sha /dev/stdin)
b=$(echo binary | sha /dev/stdin)
printf '%s  a/norito.ofuda\n%s  a/release/norito\nbuild\n%s  b/norito.ofuda\n%s  b/release/norito\ncomplete\n' "$a" "$b" "$a" "$b" >$g/norito.log
printf 'accepted: Ofuda\n2810 accepted\n' | tee $g/norito-verify.log >$g/norito-verify2.log
echo evidence | tee $g/evidence1 >$g/evidence2
audit=repo/formal/lean/audit/NativeProof
mkdir -p $audit repo/formal/search repo/formal/lean/audit/S1
store='lake env bash audit/NativeProof/kvstore_controls.sh --lean'
{
    echo '#!/bin/bash'
    for stage in SOURCES CASES FIXTURES MUTATIONS; do
        printf "run <<'%s'\n" $stage
        echo "bash audit/NativeProof/$stage.sh"
        echo 'bash audit/NativeProof/shared.sh --mutations'
        echo 'bash audit/NativeProof/shared.sh --mutations'
        if [ $stage = CASES ]; then echo "$store"; fi
        echo $stage
    done
} >$audit/check.sh
for stage in SOURCES CASES FIXTURES MUTATIONS; do
    {
        echo 'Passed python3 -B audit/NativeProof/shared.py --mutations'
        echo "Started bash audit/NativeProof/$stage.sh"
        echo "Passed bash audit/NativeProof/$stage.sh"
        echo 'Passed python3 -B audit/NativeProof/shared.py --mutations'
        echo 'Passed 3 audit commands.'
    } >$g/native_audit/$stage.log
done
echo '{"bash audit/NativeProof/shared.sh --mutations":"python3 -B audit/NativeProof/shared.py --mutations"}' >commands.json
printf 'Replayed A\nReplayed B\nCompiled and independently checked 2 NativeProof modules.\n' >$g/native_audit/MODULES.log
printf 'a passed Lean and leanchecker.\nb passed Lean and leanchecker.\nThe end.\n\n' >$g/native_audit/KVSTORE.log
printf 'norito: accepted 2810 released certificates.\nevidence_read exit 0\n' >$g/native_audit/evidence_read_norito.log
for name in common.py goals.py native.py; do echo "generator $name" >repo/formal/search/$name; done
sources=$(jq -nc --arg a "$(sha repo/formal/search/common.py)" --arg b "$(sha repo/formal/search/goals.py)" '{"common.py":$a,"goals.py":$b}')
jq -n --arg c "$compiler" --argjson s "$sources" '{findings:[], compiler:$c, counts:{ran:10}, proved_claims_run:20, sources:$s}' >$g/search/arithmetic.json
jq -n --arg c "$compiler" --arg d "$driver" --argjson s "$sources" \
    '{findings:[], compiler:$c, driver:$d, rewrites:{"grouped sum":3}, counts:{ran:11}, compared_functions:21, sources:$s}' >$g/search/compiled.json
printf 'one: found within 3\ntwo: found within 4\n' >$g/search/controls.log
jq -n --argjson s "$sources" '{sources:$s, counts:{goals:3,"false":1}, findings:[], controls:{b:{found:true},a:{found:true},c:{found:false}}}' >$g/search/goals.report
jq -n --argjson s "$sources" '{sources:$s, counts:{functions:3}, different:{}, controls:{d:{found:true}}}' >$g/search/native.report
jq -n --argjson s "$sources" '{sources:$s, counts:{programs:3}, different:{}, stricter:["one.mkt"], controls:{x:true}}' >$g/search/emitted.report
echo '{"proved":1}' >root/reports-a/report.json

# 5. Goals of the real packages and the transcript of Lean.
q=root/real-goals
mkdir -p $q/packages
{
    for name in codec divrem fill ledger mask norito search sha2 transfer; do
        echo '{}' >$q/packages/$name.json
        printf 'function 1 first\ntext\n# goal\n# goal\nfunction 2 second\nfunction 3 third\n# goal\n' >$q/packages/$name.goals
        echo "== $name"
        if [ $name = fill ]; then
            echo 'fill function 3 refused by Lean'
            echo 'fill: 3 functions, 2 equal, 2 obligations'
        else
            echo "$name: 3 functions, 3 equal, 3 obligations"
        fi
        echo "== $name took 1 s"
    done
    echo complete
} >$q/vmreal.log
for name in DataGoalGen.lean DataGoalSpec.lean DataGoalVM.lean data_goal.rs; do
    echo "generator $name" >repo/formal/lean/audit/S1/$name
    printf '%s  %s\n' "$(sha repo/formal/lean/audit/S1/$name)" $name
done >$q/lean-sources.sha256
echo "$compiler  makoto_core" >$q/compiler.sha256

# 6. The pins of these inputs.
release_pins
jq -n --arg c "$compiler" --arg d "$driver" --arg a "$a" --arg b "$b" --arg r "$(sha root/reports-a/report.json)" '{
    audit_modules:2, compiler:$c, driver:$d, core:["data_goal"], coverage:{"fix-codec":45, pin:2804, sha2:4},
    emitted:{counts:{programs:3}, stricter:["one.mkt"]},
    goals:{counts:{"false":1, goals:3}, found:["a","b"], not_found:["c"]},
    native:{counts:{functions:3}, found:["d"], not_found:[]},
    norito:[$a,$b], planted:2, reports:{"reports-a":$r},
    search:{arithmetic:{claims:20, ran:10}, compiled:{claims:21, ran:11, rewrites:{"grouped sum":3}}},
    store_end:"The end.", store_proofs:2, tests:{rerun:1, workspace:5},
    tests_failing:"a::needs_a_path", tests_without_inputs:["a::needs_a_path"]}' >assurance.json
