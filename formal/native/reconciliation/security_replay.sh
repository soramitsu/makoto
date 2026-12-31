#!/bin/sh
# Recover Arm security decisions from the pinned Sail and C sources.
#
# A cold run executes the selected generated C with its Sail runtime and
# checks the address-only Lean import closure. Use --bundle for the offline
# check of previously issued evidence. Never execute code from that directory.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# The issued manifest and the table with the digests of both reader sets.
manifest=ba8dd0cd3b4af262335a43e43a45af84afd43dd1cc3c78ddafdd8178bde42544
table=467c0ee485f5eba69091a1ab43c963b24b40cb1e2afdc46cfd18ccabf27315fc
usage() {
    echo 'usage: security_replay.sh --source DIR --model FILE --library DIR --observations FILE'
    echo '       --lean-bin DIR --out NEW_DIR [--gmp DIR] [--compiler FILE]'
    echo '       security_replay.sh --bundle DIR [--current] [--controls]'
    echo '       security_replay.sh --readers'
}
wrong() {
    usage >&2
    printf 'security_replay.sh: error: %s\n' "$1" >&2
    exit 2
}
source_dir='' model='' library='' observations='' leandir='' out='' gmp='' bundle=''
compiler=/usr/bin/clang
current='' controls='' readers=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --current) current=yes; shift; continue ;;
        --controls) controls=yes; shift; continue ;;
        --readers) readers=yes; shift; continue ;;
        --bundle|--source|--model|--library|--observations|--lean-bin|--gmp|--out|--compiler) ;;
        *) wrong "unrecognized arguments: $1" ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then wrong "argument $1: expected one argument"; fi
    case $1 in
        --bundle) bundle=$2 ;;
        --source) source_dir=$2 ;;
        --model) model=$2 ;;
        --library) library=$2 ;;
        --observations) observations=$2 ;;
        --lean-bin) leandir=$2 ;;
        --gmp) gmp=$2 ;;
        --out) out=$2 ;;
        --compiler) compiler=$2 ;;
    esac
    shift 2
done
if [ -n "$current" ] && [ -z "$bundle" ]; then wrong '--current requires --bundle'; fi
if [ -n "$controls" ] && [ -z "$bundle" ]; then wrong '--controls requires --bundle'; fi
if [ -n "$bundle" ]; then
    if [ -n "$source_dir$model$library$observations$leandir$out$gmp" ]; then
        wrong '--bundle is an offline operation'
    fi
elif [ -z "$readers" ]; then
    if [ -z "$source_dir" ] || [ -z "$model" ] || [ -z "$library" ] || [ -z "$observations" ] ||
        [ -z "$leandir" ] || [ -z "$out" ] || [ -e "$out" ] || [ -L "$out" ]; then
        wrong 'supply --source --model --library --observations --lean-bin and a fresh --out'
    fi
fi

. "$here/proof_host.sh"
proof_start
# With a trap, /bin/sh of macOS ends with status 0 after an unset variable or
# a syntax error. Only a run that reached its end counts.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
pins=$here/security_packet/pins.json
changes=$here/security_trials/changes.json

# Every file of this repository that decides about the evidence.
reader_files() {
    printf '%s\n' security_replay.sh register_projection.sh proof_host.sh \
        emulator_readback/EmulatorReadback.lean.in operand_checks/extensions.json \
        register_paths/library.json register_paths/modes.json security_packet/pins.json \
        security_trials/changes.json security_trials/components.json security_trials/control.c.in
    for package in arm_sources compiler_views emulator_readback proof_archive \
        register_paths register_tables security_packet security_trials translation_tables; do
        echo "$package/Kamotsu.toml"
        find "$package/src" -name '*.mkt'
    done
}

# current_readers OUTPUT reads the files as they are now.
current_readers() {
    proof_reader security_packet
    (
        cd "$here" || exit 1
        # No name has a space.
        # shellcheck disable=SC2046
        set -- $(reader_files)
        "$reader" digests "$@"
    ) >"$1" || exit 1
    [ -s "$1" ] || proof_die 'missing manifest or reader pin'
}
if [ -n "$readers" ]; then
    current_readers "$work/tmp/current"
    cat "$work/tmp/current"
    echo
    finished=yes
    exit 0
fi

# The historical identities count only after every current reader matched.
# Each comparison takes the digests again, since a run can last for hours.
printf %s "$manifest" >"$work/tmp/pin"
issued_readers() {
    current_readers "$work/tmp/current"
    proof_call "$work/tmp/table" proof_archive read "$here/security_packet/readers.json" 262144 "$table"
    proof_call "$work/tmp/issued" compiler_views readers "$work/tmp/table" "$work/tmp/current"
}
# asked ARGUMENT... sets `answer` to the text that the archive reader prints.
# A reader that ends with 0 and prints nothing has failed, here as in
# proof_call. An empty list or digest would agree with another empty one.
asked() {
    proof_call "$work/tmp/answer" proof_archive "$@"
    answer=$(cat "$work/tmp/answer")
}
asked text "$pins" /plan
proof_call "$work/tmp/replay-plan" proof_archive read "$here/operand_checks/extensions.json" 1048576 "$answer"
proof_call "$work/tmp/observations" proof_archive text "$pins" /observations
proof_call "$work/tmp/model" proof_archive text "$pins" /model
proof_call "$work/tmp/modules" proof_archive get "$pins" /leanchecker
asked lines "$work/tmp/modules"
modules=$answer

# judged OUTPUT PACKAGE ARGUMENT... asks a reader about the packet itself.
# Its refusal ends the run with the status in `refusal`, which the controls
# set to 3. A reader that did not run says nothing about the packet.
refusal=1
judged() {
    reply=$1
    proof_reader "$2"
    shift 2
    state=0
    "$reader" "$@" >"$reply" 2>"$work/reason" || state=$?
    if [ "$state" = 0 ] && [ -s "$reply" ]; then return 0; fi
    cat "$work/reason" >&2
    if [ "$state" != 1 ] || [ ! -s "$work/reason" ]; then proof_die 'the packet check did not run'; fi
    exit "$refusal"
}

# checked MANIFEST KIND OUTPUT with the kind issued or current
checked() {
    issued_readers
    [ -s "$1" ] || proof_die 'missing manifest'
    judged "$3" compiler_views "$2" "$work/tmp/table" "$work/tmp/current" "$1" "$work/tmp/pin"
}

# load DIRECTORY KIND COPY authenticates each file while it is copied.
load() {
    mkdir "$3"
    if [ "$2" = current ]; then
        proof_call "$3/manifest.json" proof_archive read "$1/manifest.json" 262144
    else
        proof_call "$3/manifest.json" proof_archive read "$1/manifest.json" 262144 "$manifest"
    fi
    checked "$3/manifest.json" "$2" "$work/tmp/loaded"
    proof_call "$work/tmp/names" security_packet names "$work/tmp/loaded" files_sha256
    while read -r name hash; do
        proof_call "$3/$name" proof_archive read "$1/$name" 1048576 "$hash"
    done <"$work/tmp/names"
}

# lean_sources PACKET DIRECTORY writes every module from its record.
lean_sources() {
    mkdir "$2" || exit 1
    for module in AddressFlow EmulatorCallbacks AddressContext AddressRegisters \
        ArmSecurity ArmSecurityEffects ArmSecurityFlow; do
        proof_call "$2/$module.lean" proof_archive read "$here/$module.lean" 1048576
    done
    for part in address callbacks context registers; do
        proof_call "$work/tmp/$part.json" proof_archive get "$1/observations.json" "/$part"
    done
    proof_call "$2/AddressInstances.lean" translation_tables flow witness "$work/tmp/address.json"
    proof_call "$2/EmulatorReadback.lean" emulator_readback witness "$work/tmp/callbacks.json" \
        "$here/emulator_readback/EmulatorReadback.lean.in"
    proof_call "$2/ContextTables.lean" translation_tables context witness "$work/tmp/context.json"
    proof_call "$work/tmp/runtime.json" register_tables runtime "$work/tmp/registers.json"
    proof_call "$work/tmp/verified" register_paths verify "$here/register_paths/library.json" "$work/tmp/runtime.json"
    proof_call "$2/RegisterTables.lean" register_tables witness "$work/tmp/registers.json" "$work/tmp/context.json"
    proof_call "$2/SecurityTables.lean" translation_tables security witness "$1/security.json"
}

# malformed RECORD OUTPUT requires a refusal of each broken record.
malformed() {
    proof_call "$work/tmp/broken" security_trials malformed "$1" "$changes"
    proof_call "$2" translation_tables security malformed "$work/tmp/broken"
}

# digests DIRECTORY OUTPUT covers every file except the manifest.
digests() {
    proof_reader security_packet
    (
        cd "$1" || exit 1
        set --
        for name in *; do
            [ "$name" = manifest.json ] || set -- "$@" "$name"
        done
        "$reader" digests "$@"
    ) >"$2" || exit 1
    [ -s "$2" ] || proof_die 'missing packet digests'
}

# summary DIRECTORY KIND OUTPUT with the kind issued or current
summary() {
    digests "$1" "$work/tmp/digests"
    if [ "$2" = issued ]; then issued_readers; else current_readers "$work/tmp/current"; fi
    proof_call "$3" security_packet summary "$pins" "$work/tmp/replay-plan" "$work/tmp/$2" "$work/tmp/digests" \
        "$1/security.json" "$1/native.json"
}

# expected MODULE writes the axiom report of a module.
expected() {
    proof_call "$work/tmp/expected" security_packet expected "$pins" "$work/tmp/replay-plan" "$1"
}

# verify DIRECTORY KIND checks a private copy and sets `verdict`.
verify() {
    checked "$1/manifest.json" "$2" "$work/tmp/checked"
    summary "$1" "$2" "$work/tmp/summary"
    malformed "$1/security.json" "$work/tmp/refused"
    judged "$work/tmp/verdict" security_packet check "$pins" "$work/tmp/checked" "$work/tmp/digests" \
        "$work/tmp/summary" "$1/security.json" "$work/tmp/refused"
    rm -rf "$work/lean"
    lean_sources "$1" "$work/lean"
    for module in $modules; do
        cmp -s "$1/$module.lean" "$work/lean/$module.lean" || proof_die "different Lean proof $module"
        expected "$module"
        cmp -s "$1/$module.log" "$work/tmp/expected" || proof_die "wrong conclusion list $module"
    done
    asked digest "$1/manifest.json"
    verdict="$answer $(cat "$work/tmp/verdict")"
}

# refused DIRECTORY KIND LABEL REASON tells whether a check of the packet
# refuses a changed one, and for this reason. A failed copy, a missing reader
# or a changed reader file is no refusal and ends the run.
refused() {
    state=0
    (refusal=3 && verify "$1" "$2") >/dev/null 2>"$work/refusal" || state=$?
    if [ "$state" = 0 ]; then return 1; fi
    if [ "$state" != 3 ] || [ "$(cat "$work/refusal")" != "$4" ]; then
        cat "$work/refusal" >&2
        proof_die "no check refused $3"
    fi
}

# packet_controls DIRECTORY KIND sets `rejected` to the number of changes.
packet_controls() {
    proof_call "$work/tmp/packet" security_trials packet "$1/security.json"
    proof_call "$work/tmp/altered" proof_archive get "$work/tmp/packet" /0
    proof_call "$work/tmp/names" proof_archive lines "$work/tmp/altered"
    rejected=0
    while read -r name; do
        rm -rf "$work/altered" || exit 1
        cp -R "$1" "$work/altered" || exit 1
        [ -f "$work/altered/$name" ] || proof_die "missing packet file $name"
        printf ' ' >>"$work/altered/$name" || exit 1
        case $name in
            manifest.json) reason='invalid compiler observations' ;;
            *) reason='changed packet file' ;;
        esac
        if ! refused "$work/altered" "$2" "$name" "$reason"; then proof_die "accepted altered file $name"; fi
        rejected=$((rejected + 1))
    done <"$work/tmp/names"
    [ "$rejected" -gt 0 ] || proof_die 'missing packet controls'
    # A consistent packet for a program without its reads is not an issued one.
    rm -rf "$work/altered" || exit 1
    cp -R "$1" "$work/altered" || exit 1
    proof_call "$work/tmp/revised" proof_archive get "$work/tmp/packet" /1
    canonical "$work/tmp/revised" "$work/altered/security.json"
    proof_call "$work/altered/SecurityTables.lean" translation_tables security witness "$work/altered/security.json"
    summary "$work/altered" "$2" "$work/tmp/forged"
    cp "$work/tmp/forged" "$work/altered/manifest.json" || exit 1
    if ! refused "$work/altered" "$2" 'the revised program' 'invalid compiler observations'; then
        proof_die 'accepted unissued program and manifest'
    fi
    rejected=$((rejected + 1))
}

# canonical INPUT OUTPUT sorts a record and ends it with a line feed.
canonical() {
    proof_call "$2" proof_archive compact "$1"
}

# same RECORD POINTER FILE [POINTER] compares two values.
same() {
    proof_call "$work/tmp/left" proof_archive get "$1" "$2"
    if [ "$#" = 4 ]; then proof_call "$work/tmp/right" proof_archive get "$3" "$4"
    else cp "$3" "$work/tmp/right" || exit 1
    fi
    proof_call "$work/tmp/left.json" proof_archive compact "$work/tmp/left"
    proof_call "$work/tmp/right.json" proof_archive compact "$work/tmp/right"
    cmp -s "$work/tmp/left.json" "$work/tmp/right.json"
}

# exercise PARTS PREVIOUS RECORD OUTPUT changes one part at a time.
exercise() {
    proof_call "$work/tmp/sail" proof_archive get "$1" /source
    proof_call "$work/tmp/generated" proof_archive get "$1" /code
    proof_call "$work/tmp/sides" proof_archive object sail "$work/tmp/sail" generated "$work/tmp/generated"
    proof_call "$work/tmp/edits" security_trials edits "$work/tmp/sides" "$changes"
    proof_call "$work/tmp/fields" register_tables security-trials "$1" "$2" "$work/tmp/edits"
    proof_call "$work/tmp/replies" translation_tables security replies "$1" "$work/tmp/edits" "$work/tmp/fields"
    proof_call "$4" security_trials classify "$3" "$changes" "$work/tmp/replies"
}

# execute MODEL REGISTER_PARTS PARTS PACKET RECORD OUTPUT
# Compile the selected generated functions and run them on every start.
execute() {
    proof_call "$work/tmp/unit-registers" proof_archive get "$2" /code
    proof_call "$work/tmp/unit-observed" proof_archive get "$3" /code
    proof_call "$work/tmp/unit-first" proof_archive get "$4" /registers/generated_sha256
    proof_call "$work/tmp/unit-second" proof_archive get "$5" /generated_sha256
    proof_call "$work/tmp/unit-data" proof_archive object registers "$work/tmp/unit-registers" \
        observed "$work/tmp/unit-observed" register_digests "$work/tmp/unit-first" \
        observed_digests "$work/tmp/unit-second"
    proof_call "$work/tmp/unit" security_trials unit "$work/tmp/unit-data" \
        "$here/security_trials/components.json" "$1" "$here/security_trials/control.c.in"
    mkdir "$work/unit"
    proof_call "$work/tmp/names" security_packet names "$pins" runtime
    while read -r name hash; do
        proof_call "$work/unit/$name" proof_archive read "$library/$name" 1048576 "$hash"
    done <"$work/tmp/names"
    proof_call "$work/unit/check.c" proof_archive text "$work/tmp/unit" /unit
    set -- "$5" "$6" -std=gnu11 -O1 -fno-strict-aliasing -Wall -Wno-unused-function \
        -Wno-unused-label -Wno-unused-variable -Wno-unused-but-set-variable
    if [ -n "$gmp" ]; then set -- "$@" "-I$gmp/include" "-L$gmp/lib"; fi
    record=$1
    native=$2
    shift 2
    if ! (
        cd "$work/unit" || exit 1
        ulimit -t 120
        "$compiler" "$@" check.c sail.c sail_failure.c -lgmp -lm -o check
    ) >/dev/null 2>"$work/tmp/compiler"; then
        proof_die "native control failed: $(head -c 2600 "$work/tmp/compiler")"
    fi
    proof_call "$work/tmp/starts" security_trials starts "$record"
    printf '[' >"$work/tmp/runs"
    between=
    for start in $(tr -d '[] ' <"$work/tmp/starts" | tr ',' ' '); do
        code=0
        (ulimit -t 15; exec "$work/unit/check" "$start") >"$work/tmp/stdout" 2>"$work/tmp/stderr" || code=$?
        proof_call "$work/tmp/run" security_packet run "$code" "$work/tmp/stdout" "$work/tmp/stderr"
        printf '%s' "$between" >>"$work/tmp/runs"
        cat "$work/tmp/run" >>"$work/tmp/runs"
        between=,
    done
    printf ']' >>"$work/tmp/runs"
    proof_call "$work/tmp/observed" security_trials observe "$record" "$work/tmp/runs"
    proof_call "$work/tmp/functions" proof_archive get "$work/tmp/unit" /functions
    proof_call "$work/tmp/runtime" proof_archive get "$pins" /runtime
    asked digest "$work/unit/check.c"
    printf '"%s"' "$answer" >"$work/tmp/unit-digest"
    proof_call "$work/tmp/native-head" proof_archive object functions "$work/tmp/functions" \
        runtime "$work/tmp/runtime" unit_sha256 "$work/tmp/unit-digest"
    proof_call "$work/tmp/native" proof_archive overlay "$work/tmp/native-head" "$work/tmp/observed"
    canonical "$work/tmp/native" "$native"
}

# cold SOURCES PACKET compiles each module and checks it with leanchecker.
cold() {
    lean=$(CDPATH='' cd -- "$leandir" && pwd -P) || exit 1
    root=$work/cold
    mkdir "$root"
    run() {
        (
            tool=$1
            shift
            cd "$root" || exit 1
            ulimit -t 1800
            exec env -i "PATH=$lean:/usr/bin:/bin" "LEAN_PATH=$root" LEAN_NUM_THREADS=1 "$lean/$tool" "$@"
        ) >"$work/tmp/lean" 2>&1 || proof_die "$1 failed: $(head -c 2200 "$work/tmp/lean")"
    }
    run lean --version
    case $(cat "$work/tmp/lean") in
        'Lean (version 4.30.0,'*'commit d024af099ca4bf2c86f649261ebf59565dc8c622'*) ;;
        *) proof_die 'unexpected Lean' ;;
    esac
    proof_call "$work/tmp/options" proof_archive get "$pins" /options
    asked lines "$work/tmp/options"
    options=$answer
    for module in $modules; do
        cp "$1/$module.lean" "$root/$module.lean"
        # shellcheck disable=SC2086
        run lean $options -o "$module.olean" "$module.lean"
        expected "$module"
        cmp -s "$work/tmp/lean" "$work/tmp/expected" || proof_die "wrong axiom report for $module"
        cp "$work/tmp/lean" "$2/$module.log"
        run leanchecker "$module"
        [ ! -s "$work/tmp/lean" ] || proof_die "unexpected checker output for $module"
        echo "Lean and leanchecker $module $(($(wc -l <"$work/tmp/expected")))"
    done
}

build() {
    # Historical wrapper rows are taken from the prior pinned packet.
    # Recompute all the current address and register observations.
    packet=$work/packet
    mkdir "$packet"
    proof_call "$packet/observations.json" proof_archive read "$observations" 1048576 \
        "$(cat "$work/tmp/observations")"
    case $source_dir in
        src|*/src|*/src/) sail=$source_dir; root=$source_dir/.. ;;
        *) sail=$source_dir/src; root=$source_dir ;;
    esac
    proof_call "$work/tmp/arm" arm_sources inspect new "$root"
    cp "$sail/v8_base.sail" "$sail/impdefs.sail" "$sail/interface.sail" "$work/data/"
    for name in v8_base impdefs interface; do
        hash=$(tr -d ' \n' <"$work/tmp/arm" | sed -n 's/.*\["src\/'"$name"'\.sail","\([0-9a-f]*\)"\].*/\1/p')
        asked digest "$work/data/$name.sail"
        [ "$answer" = "$hash" ] || proof_die "bad input $name.sail"
    done
    proof_call "$work/data/model.c" proof_archive read "$model" 536870912 "$(cat "$work/tmp/model")"
    asked text "$packet/observations.json" /new_sha256
    [ "$answer" = "$(cat "$work/tmp/model")" ] || proof_die 'wrong regenerated C'
    echo 'Reading generated C and the pinned Sail configuration'
    base=$work/data/v8_base.sail
    code=$work/data/model.c
    proof_call "$work/tmp/spans" compiler_views index "$code"
    proof_call "$work/tmp/parts" register_tables security-parts "$base" "$work/data/impdefs.sail" "$code" "$work/tmp/spans"
    proof_call "$work/tmp/register-parts" register_tables parts "$base" "$work/data/impdefs.sail" "$code" "$work/tmp/spans"
    for package in compiler_views proof_archive register_paths register_tables; do
        proof_reader "$package"
        [ -x "$work/readers/$package" ] || ln -s "$(CDPATH='' cd -- "$(dirname "$reader")" && pwd)/$package" "$work/readers/$package"
    done
    PROOF_READERS=$work/readers sh "$here/register_projection.sh" project "$base" "$work/data/impdefs.sail" \
        "$code" "$library" >"$work/tmp/register-record" || exit 1
    same "$packet/observations.json" /registers "$work/tmp/register-record" || proof_die 'changed register model'
    proof_call "$work/tmp/context-record" translation_tables context project "$base" "$code" "$work/tmp/spans"
    same "$packet/observations.json" /context "$work/tmp/context-record" || proof_die 'changed context'
    for name in common translation; do
        asked text "$pins" "/interface/$name.sail"
        proof_call "$work/data/$name.sail" proof_archive read \
            "$library/concurrency_interface/$name.sail" 1048576 "$answer"
    done
    proof_call "$work/tmp/callback-record" emulator_readback project "$work/data/common.sail" \
        "$work/data/translation.sail" "$work/data/interface.sail" "$code"
    same "$packet/observations.json" /callbacks "$work/tmp/callback-record" || proof_die 'changed callbacks'
    proof_call "$work/tmp/wrapper" translation_tables flow current "$base" "$code"
    for part in current output controls; do
        same "$packet/observations.json" "/address/$part" "$work/tmp/wrapper" "/$part" ||
            proof_die 'wrong current wrappers'
    done
    proof_call "$work/tmp/facts" register_tables security "$work/tmp/parts" "$packet/observations.json"
    proof_call "$work/tmp/decisions" translation_tables security project "$work/tmp/parts" "$work/tmp/facts"
    exercise "$work/tmp/parts" "$packet/observations.json" "$work/tmp/decisions" "$work/tmp/controls"
    malformed "$work/tmp/decisions" "$work/tmp/schema"
    proof_call "$work/tmp/trials" proof_archive object controls "$work/tmp/controls" malformed "$work/tmp/schema"
    proof_call "$work/tmp/security" proof_archive overlay "$work/tmp/decisions" "$work/tmp/trials"
    canonical "$work/tmp/security" "$packet/security.json"
    asked count "$work/tmp/controls"
    count=$answer
    asked count "$work/tmp/schema"
    echo "Checked projection and mutation controls $count $answer"
    execute "$code" "$work/tmp/register-parts" "$work/tmp/parts" "$packet/observations.json" \
        "$packet/security.json" "$packet/native.json"
    asked get "$packet/native.json" /results
    echo "Generated C runtime $answer"
    lean_sources "$packet" "$work/sources"
    cp "$work/sources"/*.lean "$packet/"
    cold "$work/sources" "$packet"
    summary "$packet" current "$work/tmp/new"
    cp "$work/tmp/new" "$packet/manifest.json"
}

if [ -n "$bundle" ]; then
    kind=issued
    if [ -n "$current" ]; then kind=current; fi
    load "$bundle" "$kind" "$work/packet"
    verify "$work/packet" "$kind"
    line=$verdict
    if [ -n "$controls" ]; then
        packet_controls "$work/packet" "$kind"
        echo "Rejected $rejected changes to the evidence."
    fi
else
    build
    verify "$work/packet" current
    line=$verdict
    mkdir "$out"
    cp "$work/packet"/* "$out/"
    load "$out" current "$work/issued"
    verify "$work/issued" current
fi
echo "$line"
finished=yes
