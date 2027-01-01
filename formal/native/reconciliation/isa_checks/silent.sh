#!/bin/sh
# Every program that one of the scripts here starts must also answer. Run
# each script with stand-ins for the readers, z3, the SLEIGH engine,
# Unicorn, Lean, path_evidence.sh and the compilers. Then run it again for
# each call, with that call printing nothing and ending with 0. No such run
# may end with 0 or publish anything, and the script must say why. Only a
# program without a solver ends without a reason. The stand-ins need no
# solver. They give the shape of an answer and say nothing about the image.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
sha() {
    if command -v sha256sum >/dev/null; then sha256sum <"$1" | cut -c1-64
    else shasum -a 256 <"$1" | cut -c1-64
    fi
}

# A copy of the scripts that accepts the modeled image, one group of
# formulas and a small engine source.
tree=$tmp/native/reconciliation
mkdir -p "$tree" pypcode/sleigh pypcode/zlib pypcode/processors/AARCH64/data/languages proof/0-0-1 proof/one
cp -R "$here" "$tree/isa_checks"
cp -R "$here/../solver_terms" "$here/../pcode_effects" "$tree/"
cp "$here/../../toolchain.sh" native/
mkdir "$tree/sail_masks" "$tree/relocation" "$tree/projection" "$tree/isa" "$tree/image_fields"
cp "$here/../sail_masks/spellings.json" "$tree/sail_masks/"
touch "$tree/relocation/RelocatedTable.lean.in" "$tree/image_fields/Kamotsu.toml"
mkdir "$tree/image_fields/src"
echo theorem >"$tree/LinkedMach.lean"
gzip -dc "$here/fixtures/bodies.gz" >bodies
{
    head -c 12416 /dev/zero
    tail -c 1124 bodies
    head -c $((67980-12416-1124)) /dev/zero
    tail -c 1432 bodies | head -c 308
    head -c $((281040-67980-308)) /dev/zero
    head -c 3956 bodies
} >image
head -c 3956 bodies >batch
echo '{}' >accesses
languages=pypcode/processors/AARCH64/data/languages
echo model >"$languages/AARCH64.sla"
echo processor >"$languages/AARCH64.pspec"
echo '__version__ = "4.1.0"' >pypcode/__version__.py
# replace FILE OLD NEW ; exactly one place
replace() {
    test "$(grep -c -e "$2" "$1")" = 1
    sed "s/$2/$3/" "$1" >replaced
    cat replaced >"$1"
}
observe=$tree/isa_checks/observe.sh
replace "$observe" ef043f1f1f51f45bef27c17fa5f2a690fd10e7f16fe32a7eeaacba215958cfe8 "$(sha image)"
replace "$observe" d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180 "$(sha batch)"
for name in "$observe" "$tree/pcode_effects/engine.sh"; do
    replace "$name" 4413de530fd253a480416a1e10a7b503dcc868fbfdff6a7a6f42035d306486df "$(sha "$languages/AARCH64.sla")"
    replace "$name" 45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9 "$(sha "$languages/AARCH64.pspec")"
done
replace "$tree/isa_checks/regions.sh" '-eq 47' '-eq 1'
cat >"$tree/projection/compile.sh" <<'EOF'
set -eu
"$3/lean" --version >"$1/version"
"$4" proof-check "$1/sources"
EOF

# The longer answers. The controls need 13 edits at 13 places.
jq -cn '[range(13) | [281040+4*., 1, "nop"]] | {batch: ., closure: .[:1], adapter: .[:1],
    thunk: .[:1], handler: .[:1], counter: .[:1]}' >decoded
jq -cn '[range(13) | ["batch", ., 1, 2, "pc"]]' >changes
jq -cn '[range(13) | ["Difference: trial 1: pc mismatch", false, false]]' >edited
jq -cn '[range(15) | [null, false, false]]' >equal
jq -cn '[range(16) | null]' >lanes

# calls gets one line for each call. MUTE is the silent one with its number
# among the equal lines.
cat >stand-in <<'EOF'
#!/bin/sh
set -eu
name=${0##*/} mode=${1:-} file=${2:-}
file=${file##*/}
case $name in
    c++|cc)
        call="$name link"
        for value in "$@"; do if [ "$value" = -c ]; then call="$name -c"; fi; done ;;
    path_evidence.sh) call="$name $3" ;;
    enter|translate|rup) call=$name ;;
    step|z3) call="$name $mode" ;;
    *) call="$name $mode $file" ;;
esac
printf '%s\n' "$call" >>"$CALLS"
if [ "$call:$(grep -cFx -e "$call" "$CALLS")" = "$MUTE" ]; then exit 0; fi

# The answers of controls.sh keep the text of a refusal. The readers
# compare it with the recorded text, which is never this one.
for value in "$@"; do
    case $value in
        *.json)
            if grep -Fq 'invalid Core inputs' "$value" 2>/dev/null; then
                echo 'unexpected refusal' >&2
                exit 1
            fi ;;
    esac
done

# The next program refuses an empty file.
filled() { if [ ! -s "$1" ]; then echo 'unexpected empty input' >&2; exit 1; fi; }

# A program that asks the solver needs its reply.
ask() {
    echo '(check-sat)'
    read -r reply || exit 1
    test "$reply" = sat
    printf '%s\n' "$1" >"$output"
}
output=${2:-}
if [ "$name" = pcode_checks ]; then for output in "$@"; do :; done; fi
case $call in
    'c++ '*|'cc '*)
        for value in "$@"; do
            case $value in *.c) if [ -e "$value" ]; then filled "$value"; fi ;; esac
        done
        while [ "$1" != -o ]; do shift; done
        rm -f "$2"
        cp "$0" "$2" ;;
    'z3 --version') echo 'Z3 version 4.15.2 - 64 bit' ;;
    'z3 -in') while read -r line; do case $line in *check-sat*) echo sat ;; esac; done ;;
    'step --version') echo 2.1.4 ;;
    'step ') cat ;;
    translate) cat ;;
    'path_evidence.sh '*) echo '["formula","proof"]' ;;
    'lean --version') echo 'Lean (version 4.30.0)' ;;
    'driver freeze '*) echo lock >"$3" ;;
    'driver '*) filled "$3"; echo source ;;
    'kamotsu '*)
        mkdir -p "$2/target/debug"
        package=${2##*/}
        cp "$0" "$2/target/debug/${package%.build}" ;;
    'path_controls inventory '*) printf ok ;;
    'isa_checks requests '*)
        case $file in
            steps) echo '[["run","batch",0,1,"pc"],["image",0],["decode",4],["shift",1],["proof","rup"],["selector"]]' ;;
            architecture)
                echo '[["layout",1],["footprints",[1]],["addresses",true],["sail","text"],["extract",1,2],
                    ["ext",1,0,0,0,0],["inventory","1f2003d5",[]],["load"]]' ;;
            relocated) echo '[["summary",{}],["addresses",true],["init"]]' ;;
            *) echo '[1]' ;;
        esac ;;
    'isa_checks span-queries '*) printf '%s\n' '["(declare-const x Bool)\n(assert (not x))\n"]' ;;
    'isa_checks changes '*) cat "$ANSWERS/changes" ;;
    'relocation plan '*) echo '{"prints":{"RelocatedTable":[]}}' ;;
    'relocation attach '*) echo '{"relocated":{"reports":1}}' ;;
    'step_trials verdicts cases.edited') cat "$ANSWERS/edited" ;;
    'step_trials verdicts '*) cat "$ANSWERS/equal" ;;
    'symbolic_batch graphs '*) printf '[[1]]\n[[1]]\n[[1]]\n[[1]]\n[[1]]\n[[1]]\n' ;;
    'symbolic_batch audit '*) ask '{"selectors":[[1]],"symbolic_batch":{},"symbolic_counterexamples":[]}' ;;
    'symbolic_batch replay '*) ask '{"0-0-1":[[1]]}' ;;
    'symbolic_batch answers '*) ask '[null,null,null,null,null,1]' ;;
    'symbolic_batch edges '*|'symbolic_circuit '*) echo '[[0]]' ;;
    'symbolic_batch '*) ask '[1]' ;;
    'path_schedule plan '*) echo '[[0,1,"0-0-1",[]]]' ;;
    'object_layout queries '*) echo '["(assert true)","(assert true)",["(assert true)"]]' ;;
    'object_layout report '*) echo '{"separated_pairs":1}' ;;
    'handler_checks requests audit') echo '[["register",0,1],["target",1,2]]' ;;
    'handler_checks requests stack') echo '[["slot",1]]' ;;
    'handler_checks bind changed') echo 'different trace' >&2; exit 1 ;;
    'sail_masks decode '*) echo '{"observations":[[0,{"Q":1,"imm4":0,"Rd":0,"Rn":0,"Rm":0}]]}' ;;
    'runtime_observer decoded '*) ask "$(cat "$ANSWERS/decoded")" ;;
    'runtime_observer assertion '*) ask '[[1],{},["refused",[2],"refused"]]' ;;
    'runtime_observer architecture lanes.out') ask "$(cat "$ANSWERS/lanes")" ;;
    'runtime_observer extension '*) ask '{"graph":[[1]],"rejected":[],"pending":1,"costs":[]}' ;;
    'runtime_observer relocated '*) ask '[1,2,3,[]]' ;;
    'runtime_observer architecture '*|'runtime_observer faults '*|'access_observer safety '*|'pcode_checks external '*) ask '[1]' ;;
    'access_observer '*) ask '[{},{},[]]' ;;
    'pcode_checks audit '*)
        ask '{"regions":{"batch":{"sha256":"none","words":1448,"ext":16}},"graphs":{"one":[[1]]},"rejected":{}}' ;;
    'pcode_checks graphs '*) echo '[[[1]]]' ;;
    'path_schedule report '*|'relocation report '*|'handler_checks report '*) echo '{}' ;;
    'isa_checks check '*) filled "$3"; echo '{}' ;;
    'image_fields verify '*) echo '{"image_sha256":"none"}' ;;
    *) echo '[]' ;;
esac
EOF
chmod +x stand-in
mkdir tools bin engine
for name in isa_checks object_layout sail_masks handler_checks symbolic_circuit relocation access_observer \
        pcode_checks runtime_observer step_trials symbolic_batch path_schedule image_fields projection lean_schedule; do
    cp stand-in "tools/$name"
done
for name in z3 lean path_controls c++ cc driver kamotsu; do cp stand-in "bin/$name"; done
cp stand-in "$tree/path_evidence.sh"
cp stand-in engine/translate
cp "$languages/AARCH64.sla" engine/
printf '{"pypcode":"4.1.0","pspec":"%s","translate":"%s"}\n' "$(sha "$languages/AARCH64.pspec")" "$(sha stand-in)" >engine/engine.json

# trial SHELL MUTE SCRIPT ARGS... with the complete program $complete, if any.
complete=$tmp/bin/kamotsu
trial() {
    shell=$1 silent=$2
    script=$tree/$3
    shift 3
    rm -rf made out err
    : >calls
    status=0
    CALLS=$tmp/calls ANSWERS=$tmp MUTE=$silent CC=$tmp/bin/cc CXX=$tmp/bin/c++ MAKOTO_DRIVER=$tmp/bin/driver \
        KAMOTSU=$complete PATH_CONTROLS=$tmp/bin/path_controls \
        "$shell" "$script" "$@" >out 2>err || status=$?
}

count=0
reasons='^(invalid Core inputs|unexpected (proof data|refusal|empty input)|unknown version [a-z0-9]+|no program [a-z_]+|no output of the compiler for .*)$'
# The variable result is a file that a complete run writes, if any.
check() {
    for shell in sh bash; do
        command -v "$shell" >/dev/null || continue
        trial "$shell" none "$@"
        if [ "$status" != 0 ]; then cat err >&2; echo "$* ends with $status" >&2; exit 1; fi
        if [ -n "$result" ]; then test -s "$result"; else test -s out; fi
        # The first of equal calls, and each run of the solver.
        awk '{n[$0]++; if (n[$0] == 1 || /^z3/) print $0 ":" n[$0]}' calls >each
        while read -r call; do
            trial "$shell" "$call" "$@"
            if [ "$status" = 0 ] || [ -s out ] || { [ -n "$result" ] && [ -e "$result" ]; }; then
                echo "$shell $1 ends with $status when $call says nothing" >&2
                exit 1
            fi
            case $call in
                'z3 -in:'*) ;;
                *)
                    if ! grep -Eq "$reasons" err; then
                        cat err >&2
                        echo "$shell $1 has another reason when $call says nothing" >&2
                        exit 1
                    fi ;;
            esac
            count=$((count+1))
        done <each
    done
}
z3=$tmp/bin/z3
result=''
check isa_checks/steps.sh "$z3" tools pypcode image --mutations
check isa_checks/paths.sh "$z3" tools image proof
check isa_checks/access.sh "$z3" tools image --mutations
check isa_checks/layout.sh "$z3" tools image accesses
check isa_checks/handler.sh "$z3" tools
for suite in steps safety architecture external relocated; do
    sdk=engine
    if [ "$suite" = steps ]; then sdk=pypcode; fi
    check isa_checks/controls.sh "$suite" "$z3" tools "$sdk"
done
check isa_checks/regions.sh "$z3" tools engine image image proof --mutations
check isa_checks/relocated.sh "$z3" tools engine image image proof made bin --mutations
result=made/engine.json
check pcode_effects/engine.sh pypcode made
result=made/image_fields
check isa_checks/tools.sh made isa_checks image_fields
# Without KAMOTSU the self-hosted driver builds.
complete=''
result=made/isa_checks
check isa_checks/tools.sh made isa_checks
echo "Checked $count runs of ten scripts, each with one silent call."
finished=yes
