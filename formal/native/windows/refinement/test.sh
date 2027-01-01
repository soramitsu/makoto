#!/bin/sh
# Run the portable Windows refinement fixtures. The verifier job also
# builds and rechecks the runtime modules using the pinned Lean tools.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$tmp/$1"
    cp -R "$win/$1/src" "$win/$1/Kamotsu.toml" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
case $# in
    0) bin=$(build refinement) ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
pair=${MAKOTO_PAIR_CHECKS:-$(build pair_checks)}
source=${MAKOTO_PAIR_SOURCES:-$(build pair_sources)}
writer=${MAKOTO_WRITE_SOURCES:-$(build write_sources)}
entry=${MAKOTO_ENTRY_SOURCES:-$(build entry_sources)}
cases=${MAKOTO_PE_CASES:-$(build pe_cases)}
# The command host below runs these same executables.
export MAKOTO_REFINEMENT="$bin" MAKOTO_PAIR_CHECKS="$pair"
export MAKOTO_PE_READER="${MAKOTO_PE_READER:-$(build pe_reader)}"
export MAKOTO_BUILD_IDENTITY="${MAKOTO_BUILD_IDENTITY:-$(build build_identity)}"
cd "$tmp"
refuse() {
    rc=0
    "$@" >partial 2>error || rc=$?
    if [ "$rc" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        cat error >&2
        exit 1
    fi
}

mkdir inputs
for name in transfer search divrem mask codec fill ledger pair octet workspace; do
    for ext in exe ofuda json; do touch "inputs/$name.$ext"; done
done
test "$("$bin" local inputs)" = true
refuse "$bin" signed inputs
grep -Fq inventory error
touch inputs/provenance.json
test "$("$bin" signed inputs)" = true
refuse "$bin" local inputs
rm inputs/transfer.exe
mkdir inputs/transfer.exe
refuse "$bin" signed inputs
rmdir inputs/transfer.exe
ln -s pair.exe inputs/transfer.exe
refuse "$bin" signed inputs

echo '{}' >empty
refuse "$bin" model empty "$win"
grep -Fq Windows.lean error
models='Windows Arm64 X86 Raw PE Prefix Entries'
for module in $models; do
    hash=$(shasum -a 256 "$win/$module.lean" | cut -d' ' -f1)
    printf '%s.lean %s\n' "$module" "$hash"
done | jq -Rn '{source_sha256: [inputs|split(" ")|{key:.[0],value:.[1]}]|from_entries}' >pins
test "$("$bin" model pins "$win")" = true
for module in $models; do
    jq --arg key "$module.lean" '.source_sha256[$key]="changed"' pins >bad
    refuse "$bin" model bad "$win"
    grep -Fq "$module.lean" error
done
cat >prelude <<'EOF'
open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
EOF
"$cases" empty >images
for arch in aarch64 x86_64; do
    case "$arch" in aarch64) other=x86_64 ;; x86_64) other=aarch64 ;; esac
    jq -r --arg arch "$arch" '.[$arch].imports_0' images | xxd -r -p >image
    printf %s "$arch" >arch
    "$pair" arch image prelude >sweep
    digest=$({ printf 'makoto.artifact.v1\0'; cat image; } | shasum -a 256 | cut -d' ' -f1)
    test "$(head -1 sweep)" = "sha256:$digest"
    for name in mask octet workspace pair; do
        mode=entry
        if [ "$name" = mask ]; then mode=writer; fi
        jq --arg name "$name" --arg arch "$arch" --arg pin "sha256:$digest" \
            '.architecture=$arch | .entries={($name):{artifact:$pin,exit_status:0}}' pins >report
        test "$("$bin" "$mode" "$arch" "$name" report image)" = true
        refuse "$bin" "$mode" "$other" "$name" report image
        refuse "$bin" "$mode" "$arch" "$name" report empty
        jq --arg name "$name" '.entries[$name].artifact="other"' report >bad
        refuse "$bin" "$mode" "$arch" "$name" bad image
        grep -Fq "$name" error
    done
    jq '.entries.mask=(.entries.pair|.exit_status=1)' report >bad
    refuse "$bin" writer "$arch" mask bad image
    jq -n --arg a "$arch" '{task:"terminal",arch:$a,frames:4,links:[[1,2,3],[],[],[]]}' >terminal
    "$source" terminal >code
    test "$(grep -c 'theorem terminal' code)" = 3
    for edit in '.links[0]=[1,2,2]' '.links[0]=[1,2,0]' 'del(.links[-1])' '.links=[]'; do
        jq "$edit" terminal >bad
        refuse "$source" bad
    done
done

# Invoke the public command on a generated PE without executing that image.
# The Core reader must finish successfully before the sweep compiler runs.
for flags in '' '--run-id 123' '--unsigned --attempt 2'; do
    rc=0
    # shellcheck disable=SC2086
    sh "$win/refine.sh" aarch64 --kamotsu compiler --inputs missing \
        --output results $flags >partial 2>error || rc=$?
    test "$rc" = 2
    grep -Fq -- '--run-id, --attempt and --commit' error
done
# Core comes from the compiler, which refuses a package without its proofs.
cat >exporter <<'EOF'
#!/bin/sh
set -eu
test "$#" = 2
test "$1" = emit-core
test "$PATH" = ''
test "$KAMOTSU_EVIDENCE_CACHE" = off
test "${2##*/}" != "${unproved:-}" || { echo 'unproved package' >&2; exit 6; }
echo "${2##*/}"
EOF
cat >runner <<'EOF'
#!/bin/sh
set -eu
test "$#" = 3
test "$1" = --suite
test "$2" = "$expected"
test "$PATH" = ''
test "$KAMOTSU_EVIDENCE_CACHE" = off
for name in transfer search divrem mask codec fill ledger octet workspace pair; do
    read -r line <"$3/$name.json"
    test "$line" = "$name"
done
echo 'wrong unread suffix' >&2
exit 7
EOF
chmod +x exporter runner
expected=$(pwd -P)/report
export expected
sweep() {
    refuse sh "$win/refine.sh" pair-sweep x86_64 image --report report --core-runner runner "$@"
}
sweep --makotoc ./exporter
grep -Fxq 'wrong unread suffix' error
grep -Fq 'exit status 7' error
export unproved=ledger
sweep --makotoc ./exporter
grep -Fxq 'unproved package' error
grep -Fq 'exit status 6' error
sweep --makotoc ./missing
grep -Fq 'missing ./missing, see --makotoc' error
unset unproved

jq -n --rawfile prelude prelude '{task:"coverage",prelude:$prelude,controls:{
  pair:"pair_normal",pair_first_read:"pair_first_read_fatal",pair_second_read:"pair_second_read_fatal",
  pair_first_alloc:"pair_first_alloc_failure",pair_second_alloc:"pair_second_alloc_failure"}}' >coverage
"$source" coverage >code
grep -Fq 'pair_controls (file := program)' code
for row in PairSecondRead.pair_second_read_fatal PairFirstAlloc.pair_first_alloc_failure \
           PairSecondAlloc.pair_second_alloc_failure; do
    grep -Fxq "import ${row%%.*}All" code
    grep -Fq "@$row" code
done
for names in pair_second_read_fatal PairSecondRead.pair_second_read_fatal \
             PairFirstAlloc.pair_first_alloc_failure PairSecondAlloc.pair_second_alloc_failure \
             workspace_all octet_read_fatal pair_first_read_fatal pair_all pair_stream_entry \
             pair_read_entry octet_read_entry 'mask_writes mask_successful_writes'; do
    jq -n --arg names "$names" '{names:($names|split(" "))} |
      .log=(.names|map("\u0027"+.+"\u0027 depends on axioms: [propext, Classical.choice, Quot.sound]"))' >request
    test "$("$bin" transcript request)" = true
    for edit in 'del(.log[-1])' '.log+=["extra"]' '.log[-1]|=sub("Quot.sound";"sorryAx")' \
                '.names[0]="wrong"'; do
        jq "$edit" request >bad
        refuse "$bin" transcript bad
    done
done
jq '.log|=reverse' request >bad
refuse "$bin" transcript bad
awk '/^#print axioms /{
    if (++n<=11) suffix="propext, Quot.sound"
    else suffix="propext, Classical.choice, Quot.sound"
    printf "\047%s\047 depends on axioms: [%s]\n", $3, suffix
}' "$here/CoreEffects.lean.in" >log
test "$("$bin" runtime "$here/CoreEffects.lean.in" log)" = true
for edit in '1d' '1s/Quot.sound/sorryAx/' '25s/Classical.choice/Lean.ofReduceBool/'; do
    sed "$edit" log >bad
    refuse "$bin" runtime "$here/CoreEffects.lean.in" bad
done

sh "$here/schedules.sh" "$writer" "$entry" "$pair"
case ${REFINEMENT_LEAN:-offline} in
    required) sh "$here/runtime.sh" "$bin" ;;
    offline) ;;
    *) echo "expected REFINEMENT_LEAN=offline or required" >&2; exit 2 ;;
esac
echo 'Checked both Windows targets, the seven model hashes and ordered Lean dependencies.'
