#!/bin/sh
# Run security_replay.sh and register_projection.sh with stand-ins for the
# readers. This checks what the two drivers do with an answer: which inputs
# they pin in each command, when they take the digests of the readers, that
# only a refusal by a check of the packet counts for a control, and that a
# program which prints nothing has failed. It says nothing about the readers.
# Pass the names of shells to use others than sh and bash.
set -eu
root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
# With a trap, /bin/sh of macOS ends with status 0 after an unset variable or
# a syntax error. Only a run that reached its end counts.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then set -- sh bash; fi
shells=
for name do
    if command -v "$name" >/dev/null; then shells="$shells $name"; fi
done
test -n "$shells"
cd "$tmp"
mkdir readers tools host host/native host/native/reconciliation
HOST=$tmp/host/native/reconciliation
export HOST TMP_TEST="$tmp" PROOF_READERS="$tmp/readers"

# One script answers for every reader. EVENT names a call that runs EFFECT.
cat >stand-in <<'EOS'
#!/bin/sh
set -eu
me=${0##*/}
hashes() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
hash() { hashes <"$1" | cut -c1-64; }
bad() { echo "$1" >&2; exit 1; }
at='getpath($p|split("/")[1:]|map(if test("^[0-9]+$") then tonumber else . end))'
# The event may be a pattern.
# shellcheck disable=SC2254
case $me.$1 in ${EVENT:-none}) eval "$EFFECT" ;; esac
case $me.$1 in
proof_archive.read)
    [ -f "$2" ] || bad "cannot read $2"
    if [ "$#" = 4 ] && [ "$(hash "$2")" != "$4" ]; then bad "different bytes for ${2##*/}"; fi
    cat "$2" ;;
proof_archive.digest) hash "$2" ;;
proof_archive.compact) jq -cS . "$2" ;;
proof_archive.lines) jq -r '.[]' "$2" ;;
proof_archive.count) jq length "$2" ;;
proof_archive.overlay) jq -cs '.[0]+.[1]' "$2" "$3" ;;
proof_archive.object)
    shift
    all='{}'
    while [ "$#" -gt 0 ]; do
        all=$(printf '%s' "$all" | jq -c --arg k "$1" --slurpfile v "$2" '.[$k]=$v[0]')
        shift 2
    done
    printf '%s\n' "$all" ;;
proof_archive.get) jq -c --arg p "$3" "$at" "$2" ;;
proof_archive.text) jq -j --arg p "$3" "$at" "$2" ;;
security_packet.digests)
    shift
    own=
    if [ "$1" = security_replay.sh ]; then
        own=$(sed 's/^table=.*/table=/; s/^manifest=.*/manifest=/' "$1" | hashes | cut -c1-64)
    fi
    hashes "$@" | jq -RncS --arg own "$own" \
        '[inputs|{(.[66:]):.[0:64]}]|add|if $own!="" then .["security_replay.sh"]=$own else . end' ;;
security_packet.names) jq -r --arg m "$3" '.[$m]|to_entries[]|"\(.key) \(.value)"' "$2" ;;
security_packet.expected) echo "conclusions of $4" ;;
security_packet.run) jq -nc --argjson c "$2" --rawfile o "$3" --rawfile e "$4" '[$c,$o,$e]' ;;
security_packet.summary) jq -ncS --slurpfile r "$4" --slurpfile d "$5" '{files_sha256:$d[0],readers_sha256:$r[0]}' ;;
security_packet.check)
    jq -e --slurpfile d "$4" '.files_sha256==$d[0]' "$3" >/dev/null || bad 'changed packet file'
    cmp -s "$3" "$5" || bad 'wrong summary or reader sources'
    echo '12 conclusions, 4096 native inputs' ;;
compiler_views.readers)
    jq -e --slurpfile c "$3" '.current==$c[0]' "$2" >/dev/null || bad 'invalid compiler observations'
    jq -cS .issued "$2" ;;
compiler_views.issued)
    [ "$(hash "$4")" = "$(cat "$5")" ] || bad 'invalid compiler observations'
    cat "$4" ;;
compiler_views.current)
    jq -cS --slurpfile t "$2" '.readers_sha256=$t[0].issued' "$4" >"$TMP_TEST/replaced"
    jq -cS . "$4" | cmp -s - "$4" && jq -e --slurpfile c "$3" '.readers_sha256==$c[0]' "$4" >/dev/null ||
        bad 'invalid compiler observations'
    # The first packet of this test has no pin yet.
    [ -n "${FIRST:-}" ] || [ "$(hash "$TMP_TEST/replaced")" = "$(cat "$5")" ] || bad 'invalid compiler observations'
    cat "$4" ;;
security_trials.malformed) echo '[]' ;;
security_trials.packet) echo '[["native.json","manifest.json"],{"reads":0}]' ;;
security_trials.edits) echo '[]' ;;
security_trials.classify) echo '["one"]' ;;
security_trials.unit) echo '{"functions":{"f":1},"unit":"int main(void);"}' ;;
security_trials.starts) echo '[0,1]' ;;
security_trials.observe)
    jq -e '.==[[0,"0\n",""],[0,"1\n",""]]' "$3" >/dev/null || bad 'unexpected native run'
    echo '{"cases":2,"results":{"secure":2}}' ;;
translation_tables.security)
    case $2 in
        witness) echo '-- security'; cat "$3" ;;
        malformed | replies) echo '[]' ;;
        project) echo '{"generated_sha256":{},"reads":3}' ;;
        *) exit 2 ;;
    esac ;;
translation_tables.context)
    if [ "$2" = project ]; then echo 3; else echo '-- context'; fi ;;
translation_tables.flow)
    if [ "$2" = current ]; then echo '{"controls":7,"current":5,"output":6}'; else echo '-- flow'; fi ;;
emulator_readback.project) echo 2 ;;
emulator_readback.witness) echo '-- readback' ;;
arm_sources.inspect)
    jq -nc --arg a "$(hash "$3/src/v8_base.sail")" --arg b "$(hash "$3/src/impdefs.sail")" \
        --arg c "$(hash "$3/src/interface.sail")" \
        '{inputs:[["src/v8_base.sail",$a],["src/impdefs.sail",$b],["src/interface.sail",$c]]}' ;;
compiler_views.index | register_paths.project | register_paths.verify | register_tables.runtime) echo "\"$1\"" ;;
register_tables.parts | register_tables.security-parts) echo '{"code":{"f":1},"source":{"f":2}}' ;;
register_tables.security | register_tables.security-trials) echo '[]' ;;
register_tables.modes | register_tables.trial-modes) printf 'sail ["one"]\ngenerated ["two"]\n' ;;
register_tables.project) jq -c '{generated_sha256:{},modes:.}' "$3" ;;
register_tables.trials) cat "$3" ;;
register_tables.witness) echo '-- registers' ;;
register_paths.sail | register_paths.generated) jq -e 'type=="object"' "$2" >/dev/null && cat "$3" ;;
*) exit 2 ;;
esac
EOS
chmod +x stand-in
packages='arm_sources compiler_views emulator_readback proof_archive register_paths register_tables
    security_packet security_trials translation_tables'
for name in $packages; do
    ln stand-in "readers/$name"
    mkdir "$HOST/$name"
    cp -R "$root/$name/src" "$root/$name/Kamotsu.toml" "$HOST/$name/"
done
mkdir "$HOST/operand_checks"
for name in security_replay.sh register_projection.sh proof_host.sh operand_checks/extensions.json \
    emulator_readback/EmulatorReadback.lean.in register_paths/library.json register_paths/modes.json \
    security_packet/pins.json security_trials/changes.json security_trials/components.json \
    security_trials/control.c.in; do
    cp "$root/$name" "$HOST/$name"
done

# The sources of a cold run, with their own pins.
for name in AddressFlow EmulatorCallbacks AddressContext AddressRegisters ArmSecurity ArmSecurityEffects \
    ArmSecurityFlow; do
    echo "-- $name" >"$HOST/$name.lean"
done
mkdir arm arm/src lib lib/concurrency_interface lean
for name in v8_base impdefs interface; do echo "/* $name */" >"arm/src/$name.sail"; done
for name in common translation; do echo "/* $name */" >"lib/concurrency_interface/$name.sail"; done
for name in sail.c sail_failure.c sail.h sail_failure.h; do echo "/* $name */" >"lib/$name"; done
echo '/* model */' >model.c
digest() { readers/proof_archive digest "$1"; }
jq -ncS --arg m "$(digest model.c)" '{address:{controls:7,current:5,output:6},callbacks:2,context:3,new_sha256:$m,
    registers:{generated_sha256:{},modes:[["one"],["two"]]}}' >observations.json
(cd lib && ../readers/security_packet digests sail.c sail_failure.c sail.h sail_failure.h) >runtime
jq --arg m "$(digest model.c)" --arg o "$(digest observations.json)" --slurpfile r runtime \
    --arg c "$(digest lib/concurrency_interface/common.sail)" \
    --arg t "$(digest lib/concurrency_interface/translation.sail)" \
    '.model=$m|.observations=$o|.runtime=$r[0]|.interface={"common.sail":$c,"translation.sail":$t}' \
    "$root/security_packet/pins.json" >"$HOST/security_packet/pins.json"
cat >lean/lean <<'EOS'
#!/bin/sh
if [ "$1" = --version ]; then
    echo 'Lean (version 4.30.0, host, commit d024af099ca4bf2c86f649261ebf59565dc8c622, Release)'
    exit
fi
for name do :; done
[ -f "$name" ] && echo "conclusions of ${name%.lean}"
EOS
printf '#!/bin/sh\n[ -f "$1.lean" ]\n' >lean/leanchecker
cat >tools/compile <<'EOS'
#!/bin/sh
printf '#!/bin/sh\necho "$1"\n' >check
chmod +x check
EOS
chmod +x lean/lean lean/leanchecker tools/compile
cold="--source arm --model model.c --library lib --observations observations.json --lean-bin lean
    --compiler $tmp/tools/compile --out made"

# The first cold run makes the packet. Then both pins are known.
pin() {
    grep -Eq "^$1=[0-9a-f]{64}\$" "$HOST/security_replay.sh"
    sed "s/^$1=.*/$1=$(digest "$2")/" "$HOST/security_replay.sh" >edited
    cp edited "$HOST/security_replay.sh"
}
echo '{"issued":true}' >issued
sh "$HOST/security_replay.sh" --readers >own
jq -ncS --slurpfile c own --slurpfile i issued '{current:$c[0],issued:$i[0]}' >"$HOST/security_packet/readers.json"
pin table "$HOST/security_packet/readers.json"
# shellcheck disable=SC2086
FIRST=yes sh "$HOST/security_replay.sh" $cold >said
mv made later
cp -R later packet
jq -cS --slurpfile i issued '.readers_sha256=$i[0]' later/manifest.json >packet/manifest.json
pin manifest packet/manifest.json
changeable='register_paths/modes.json register_paths/library.json security_trials/changes.json'
mkdir saved
for name in $changeable; do cp "$HOST/$name" "saved/${name##*/}"; done

# with EVENT EFFECT DRIVER ARGUMENT... sets `state` and restores all files.
with() {
    EVENT=$1 EFFECT=$2
    export EVENT EFFECT
    driver=$3
    shift 3
    rm -rf seen full made
    state=0
    "$shell" "$HOST/$driver" "$@" >said 2>why || state=$?
    for file in $changeable; do cp "saved/${file##*/}" "$HOST/$file"; done
    [ -e readers/security_trials ] || ln stand-in readers/security_trials
    EVENT='' EFFECT=''
}
accept() {
    wanted=$1
    shift
    with "$@"
    if [ "$state" != 0 ] || ! grep -Fxq -e "$wanted" said; then
        echo "$shell refused $*: $(cat why)" >&2
        exit 1
    fi
}
stops() {
    wanted=$1
    shift
    with "$@"
    if [ "$state" != 1 ] || [ -e made ] || grep -q '^Rejected\| native inputs' said || ! grep -Fxq -e "$wanted" why; then
        echo "$shell ended with $state after $*: $(cat said why)" >&2
        exit 1
    fi
}
# mute EVENT DRIVER ARGUMENT... A reader that ends with 0 and prints nothing
# has failed. Silence of one command shows more than that of the program,
# which ends the run at its first call.
mute() {
    program=$1
    shift
    with "$program" 'exit 0' "$@"
    if [ "$state" = 0 ] || [ -e made ] || [ ! -s why ] || grep -q '^Rejected\| native inputs' said; then
        echo "$shell ended with $state for a silent $program after $*: $(cat said why)" >&2
        exit 1
    fi
    runs=$((runs+1))
}
readers='compiler_views emulator_readback proof_archive register_paths register_tables security_packet
    security_trials translation_tables'
changed='printf " " >>"$HOST'
# The first packet check of a run reads the packet as it came.
later='if [ ! -e "$TMP_TEST/seen" ]; then : >"$TMP_TEST/seen"; else'
cat >tools/cp <<'EOS'
#!/bin/sh
if [ -e "$TMP_TEST/full" ]; then
    case "$*" in *"$(cat "$TMP_TEST/full")"*) echo 'cp: No space left on device' >&2; exit 1 ;; esac
fi
exec /bin/cp "$@"
EOS
chmod +x tools/cp
PATH=$tmp/tools:$PATH
export PATH KAMOTSU=false
unset MAKOTO_DRIVER
echo '{}' >record
runs=0
for shell in $shells; do
    for form in packet 'later --current'; do
        # shellcheck disable=SC2086
        set -- security_replay.sh --bundle $form
        accept "$(digest "${form%% *}/manifest.json") 12 conclusions, 4096 native inputs" \
            none.none : "$@"
        accept 'Rejected 3 changes to the evidence.' none.none : "$@" --controls

        # Each comparison takes the digests of the readers again.
        stops 'invalid compiler observations' security_packet.names "$changed/register_paths/modes.json\"" "$@"
        runs=$((runs+3))
        if [ "$form" != packet ]; then continue; fi
        stops 'invalid compiler observations' security_packet.names "$changed/security_trials/changes.json\"" "$@"

        # Only a refusal by the packet check counts, and only for its reason.
        stops 'no check refused native.json' security_trials.packet 'rm "$PROOF_READERS/security_trials"' \
            "$@" --controls
        stops 'no check refused native.json' security_trials.packet \
            'rm "$PROOF_READERS/security_trials"; echo Kamotsu.toml >"$TMP_TEST/full"' "$@" --controls
        grep -Fxq 'cp: No space left on device' why
        stops 'no check refused native.json' security_trials.packet "$changed/register_paths/modes.json\"" \
            "$@" --controls
        stops 'cp: No space left on device' security_trials.packet 'echo /altered >"$TMP_TEST/full"' "$@" --controls
        for effect in 'kill -9 $$' 'echo changed packet file >&2; exit 2' 'exit 1'; do
            stops 'the packet check did not run' security_packet.check "$later $effect; fi" "$@" --controls
        done
        stops 'changed observations' security_packet.check "$later bad 'changed observations'; fi" "$@" --controls
        stops 'accepted altered file native.json' security_packet.check \
            "$later echo '12 conclusions, 4096 native inputs'; exit; fi" "$@" --controls
        runs=$((runs+10))
        for name in $readers; do mute "$name.*" "$@"; done
        for name in digest get lines read text; do mute "proof_archive.$name" "$@"; done
    done

    # The cold run needs every reader, the compiler, its program and Lean.
    # shellcheck disable=SC2086
    set -- security_replay.sh $cold
    accept "$(digest later/manifest.json) 12 conclusions, 4096 native inputs" none.none : "$@"
    runs=$((runs+1))
    for name in arm_sources $readers; do mute "$name.*" "$@"; done
    for name in compact count digest get lines object overlay read text; do mute "proof_archive.$name" "$@"; done
    for name in tools/compile lean/lean; do
        cp "$name" spoken
        printf '#!/bin/sh\n' >"$name"
        mute none "$@"
        cp spoken "$name"
    done
    cp tools/compile spoken
    printf '#!/bin/sh\nprintf "#!/bin/sh\\n" >check\nchmod +x check\n' >tools/compile
    mute none "$@"
    cp spoken tools/compile

    # Each command of the register reader needs both reviewed template files.
    for command in 'project record record record record' 'witness record record' 'trials record record'; do
        # shellcheck disable=SC2086
        set -- register_projection.sh $command
        case $command in
            witness*) wanted='-- registers' ;;
            trials*) wanted='[["one"],["two"]]' ;;
            *) wanted='{"generated_sha256":{},"modes":[["one"],["two"]]}' ;;
        esac
        accept "$wanted" none.none : "$@"
        for name in proof_archive register_paths register_tables; do mute "$name.*" "$@"; done
        for name in modes library; do
            printf ' ' >>"$HOST/register_paths/$name.json"
            stops "different bytes for $name.json" none.none : "$@"
        done
        runs=$((runs+3))
    done
    accept '[null,["two"]]' register_paths.sail "bad 'invalid Arm register path'" \
        register_projection.sh trials record record
    for effect in 'kill -9 $$' "echo 'invalid Arm register path' >&2; exit 2" 'bad other'; do
        stops 'the register path checker failed' register_paths.sail "$effect" \
            register_projection.sh trials record record
    done
    runs=$((runs+4))
done
test "$runs" -gt 0
echo "Ran both drivers $runs times with$shells."
finished=yes
