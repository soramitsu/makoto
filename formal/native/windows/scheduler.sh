#!/bin/sh
# Run native Windows I/O probes or compare compiled services with their
# Lean models. Makoto checkers decide each result. Only the probe and
# native-io modes execute Windows programs.
# The options function assigns the opt_ and has_ variables.
# shellcheck disable=SC2016,SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/entries.sh"
recipe=$root/crates/makoto-cgen/src/recipe
usage="usage: $program [probe|clocks|machine|native-io] --architecture ARCH [--clang FILE] [--inputs DIRECTORY]"

# expect_io ANSWER FIELDS [JQ OPTION...] asks io_expectations about FIELDS.
# A nonempty `refusal` replaces the checker's own reason.
refusal=''
expect_io() {
    answer=$1 fields=$2
    shift 2
    encode -n "$@" "$fields" >"$answer.request"
    if [ -n "$refusal" ]; then
        check_as "$refusal" "$answer" io_expectations "$answer.request"
    else
        check "$answer" io_expectations "$answer.request"
    fi
}

# compile_with SOURCE OBJECT FLAG... uses the exact options of the probe.
compile_with() {
    source=$1 object=$2
    shift 2
    bounded 30 "$clang" --no-default-config "--target=$arch-pc-windows-msvc" -nostdinc \
        -ffreestanding -fno-strict-aliasing -O3 -Wall -Wextra -Werror \
        -I "$(host_path "$recipe/windows/include")" -I "$(host_path "$recipe/windows")" -I "$(host_path "${recipe%/recipe}")" \
        -c "$@" "$(host_path "$source")" -o "$object" || die "clang did not compile ${source##*/}"
}
link_program() { bounded 30 "$linker" "$@" || die 'lld-link did not complete'; }
import_library() {
    link_program /lib "/machine:$machine" "/def:$(host_path "$1")" "/out:$2"
}
# definition FILE FUNCTION... names the additional imports of a test program.
definition() {
    path=$1
    shift
    { printf 'LIBRARY KERNEL32.dll\nEXPORTS\n'; printf '    %s\n' "$@"; } >"$path"
}
link_console() {
    entry=$1 output=$2
    shift 2
    link_program "/machine:$machine" /subsystem:console "/entry:$entry" /nodefaultlib /WX "/out:$output" "$@"
}

# Build the observer once with the recipe's console runtime. The native
# architecture matters even when this shell runs under emulation.
prepare_observer() {
    $windows || die 'run the native I/O checks on Windows'
    clang=$(realpath "$opt_clang")
    linker=$(dirname "$clang")/lld-link.exe
    case $arch in x86_64) machine=x64 number=34404 ;; *) machine=arm64 number=43620 ;; esac
    mkdir "$work/observer"
    cd "$work/observer"
    compile_with "$recipe/windows/runtime.c" runtime.obj
    compile_with "$recipe/windows/stack.S" stack.obj
    compile_with "$win/host/observer.c" observer.obj
    definition observer.def CloseHandle CreateFileW CreatePipe CreateProcessW DuplicateHandle GetCurrentProcess \
        GetExitCodeProcess IsWow64Process2 MultiByteToWideChar TerminateProcess WaitForSingleObject
    import_library "$recipe/windows/kernel32.def" kernel32.lib
    import_library "$recipe/windows/shell32.def" shell32.lib
    import_library "$PWD/observer.def" observer.lib
    link_console makoto_entry observer.exe runtime.obj stack.obj observer.obj kernel32.lib shell32.lib observer.lib
    observer=$PWD/observer.exe
    cd "$start"
    native_tool "$observer" native "$number" || die "$arch is not the native Windows architecture"
}

# transcript OUTPUT DIRECTORY STATUS encodes one observation.
transcript() {
    hex "$2/stdout" >"$2/stdout.hex"
    hex "$2/stderr" >"$2/stderr.hex"
    encode -n --argjson status "$3" --rawfile stdout "$2/stdout.hex" --rawfile stderr "$2/stderr.hex" \
        '[$status,$stdout,$stderr]' >"$1"
}
matches() {
    message=$1
    shift
    if ! attempt "$work/matches" comparison "$@" || [ "$(cat "$work/matches")" != ok ]; then die "$message"; fi
}
check_native() {
    prepare_observer
    inputs=$(realpath "$opt_inputs")
    mkdir "$work/images"
    fixture_counts >"$work/counts"
    : >"$work/builds.rows"
    while read -r name count <&4; do
        present "$inputs/$name.exe"
        cp "$inputs/$name.exe" "$work/images/$name.exe"
        parse_image "$work/layout" "$arch" "$work/images/$name.exe"
        bind_release bind "$work/bound" "$name" "$count" "$arch" "$work/images/$name.exe" \
            "$inputs/$name.ofuda" "$inputs/$name.json"
        jq -c '.[1]' "$work/bound" >>"$work/builds.rows"
    done 4<"$work/counts"
    encode -s . "$work/builds.rows" >"$work/builds"
    matches 'mixed Windows producer builds' builds "$work/builds"
    expect_io "$work/scenarios" '{mode:"native",fixtures:($fixtures|split(" ")),read:$read}' \
        --arg fixtures "$fixtures" --arg read "$read_error"
    jq -c '.[]' "$work/scenarios" >"$work/scenario.rows"
    observation=0
    while IFS= read -r row <&4; do
        printf '%s' "$row" >"$work/scenario"
        name=$(jq -r '.[0]' "$work/scenario")
        source=$(jq -r '.[1]' "$work/scenario")
        denied=$(jq -r '.[2]//"none"' "$work/scenario")
        present "$work/images/$name.exe"
        matches "$name: changed executable" source "$inputs/$name.exe" "$work/images/$name.exe"
        directory=$work/observation.$observation
        mkdir "$directory"
        status=$(cd "$directory" && native_tool "$observer" run "$source" "$denied" "$(host_path "$inputs/$name.exe")") ||
            die "$name stdin=$source denied=$denied could not be observed"
        transcript "$work/actual" "$directory" "$status"
        encode '.[3]' "$work/scenario" >"$work/expected"
        matches "$name stdin=$source denied=$denied: $(cat "$work/actual"), expected $(cat "$work/expected")" \
            source "$work/actual" "$work/expected"
        rm -rf "$directory"
        observation=$((observation+1))
    done 4<"$work/scenario.rows"
    echo "$arch: $observation native Windows I/O cases matched across $(($(wc -l <"$work/counts"))) linked executables"
}

accepted() { [ "$(cat "$1")" = true ] || die "$2"; }
check_histories() {
    printf '{"mode":"check"}' >"$work/history.request"
    check_as 'unexpected scheduler history' "$work/history" io_expectations "$work/history.request" "$1"
    accepted "$work/history" 'unexpected scheduler history'
}

# Neither a graceful exit nor a delayed read in the original process can
# stand in for fresh opens by other processes after the child terminated.
check_publication() {
    step=0
    while [ "$step" -lt 10 ]; do
        cut=$2/cut-$step
        mkdir -p "$cut/d"
        status=$(cd "$cut" && native_tool "$observer" status "$1" "$step") || die "cut $step could not be observed"
        : >"$work/files.rows"
        for path in "$cut/d"/* "$cut/d"/.[!.]* "$cut/d"/..?*; do
            if [ ! -e "$path" ] && [ ! -L "$path" ]; then continue; fi
            { [ -f "$path" ] && od -An -v -tu1 "$path" >"$work/file"; } || die "cannot read ${path##*/} at cut $step"
            jq -cs --arg name "${path##*/}" '{($name):.}' "$work/file" >>"$work/files.rows"
        done
        linked=false
        if [ -e "$cut/d/live" ] && [ -e "$cut/d/tmp" ] && [ "$cut/d/live" -ef "$cut/d/tmp" ]; then linked=true; fi
        jq -cs 'add//{}' "$work/files.rows" >"$work/files"
        refusal="unexpected publication at cut $step with status $status: $(cat "$work/files")"
        expect_io "$work/publication" '{mode:"publication",step:$step,status:$status,files:$files[0],linked:$linked}' \
            --argjson step "$step" --argjson status "$status" --argjson linked "$linked" --slurpfile files "$work/files"
        refusal=''
        accepted "$work/publication" "unexpected publication at cut $step"
        step=$((step+1))
    done
}

check_walk() {
    walk=$2/walk
    mkdir -p "$walk/real"
    base=$(host_path "$walk")
    # Compose the name here. A directory listing could normalize its text.
    snow=$(printf '\351\233\252')
    printf makoto >"$walk/real/$snow"
    # NTFS directory junctions need neither developer mode nor symlink privilege.
    ( cd "$walk" && bounded 30 cmd.exe /d /c mklink /J junction real >/dev/null ) || die 'mklink failed'
    separated=$(printf '%s/real/%s' "$base" "$snow" | tr / "\134")
    expect_io "$work/plan" '{mode:"walk",base:$base,native:$native}' --arg base "$base" --arg native "$separated"
    jq -r '.[][0]' "$work/plan" >"$work/paths"
    # The observer reads UTF-8 paths directly, without argument conversion.
    ( cd "$walk" && native_tool "$observer" each "$1" walk ) <"$work/paths" >"$work/walked" ||
        die 'the file and directory walk could not be observed'
    expect_io "$work/walk" '{mode:"walk-results",base:$base,native:$native,
            observed:([[$plan[0][]|.[0]],($statuses|rtrimstr("\n")|split("\n")|map(tonumber))]|transpose)}' \
        --arg base "$base" --arg native "$separated" --slurpfile plan "$work/plan" --rawfile statuses "$work/walked"
    accepted "$work/walk" 'unexpected file/directory walk'
    echo "NTFS walk passed $(jq length "$work/plan") paths in both modes"
}

check_probe() {
    prepare_observer
    directory=$work/probe
    mkdir "$directory"
    cd "$directory"
    compile_with "$recipe/windows/runtime.c" runtime.obj -DMAKOTO_SERVICES=1
    compile_with "$recipe/windows/stack.S" stack.obj
    compile_with "$win/scheduler.c" scheduler.obj
    definition probe.def CreateNamedPipeW ConnectNamedPipe TerminateProcess
    set --
    for name in kernel32 services ntdll shell32 advapi32 ws2_32 bcrypt; do
        import_library "$recipe/windows/$name.def" "$name.lib"
        set -- "$@" "$name.lib"
    done
    import_library "$PWD/probe.def" probe.lib
    link_console makoto_service_entry scheduler.exe runtime.obj stack.obj scheduler.obj "$@" probe.lib
    bounded 30 "$PWD/scheduler.exe" >"$work/histories" || die 'the scheduler probe failed'
    cd "$start"
    check_histories "$work/histories"
    native=$(host_path "$directory/scheduler.exe")
    check_walk "$native" "$directory"
    check_publication "$native" "$directory"
    echo "$arch Windows scheduler matched eight transfer and four DNS histories, passed directory flush controls"
    echo 'NTFS publication passed eight abrupt termination points and two flush failures'
}

# Compile the services exactly as a release does, from private copies.
compile_object() {
    clang=$(realpath "$opt_clang")
    check "$work/flags" scheduler_cases recipe "$root/toolchain/recipe/rc_windows.mkt" "$arch"
    objects=$work/objects
    mkdir "$objects"
    cp -R "$recipe/windows/include" "$objects/include"
    cp "${recipe%/recipe}/rt_abi.h" "$recipe/windows/fs.h" "$recipe/windows/net.h" "$recipe/windows/scheduler.h" "$objects/include/"
    cp "$recipe/windows/services.c" "$objects/"
    jq -r '.[]' "$work/flags" >"$work/flag.rows"
    set --
    while IFS= read -r flag <&4; do set -- "$@" "$flag"; done 4<"$work/flag.rows"
    cd "$objects"
    bounded 60 "$clang" "$@" || die 'clang did not compile the Windows services'
    cd "$start"
}
check_object() {
    compile_object
    # These bytes come from the Lean model, independently of the checked object.
    check "$work/slots" scheduler_cases sections "$win/ClockMachine.lean" "$win/SchedulerMachine.lean"
    if [ "$mode" = clocks ]; then selected='.[$arch][:3]'; else selected='.[$arch][3:]'; fi
    jq -r --arg arch "$arch" "$selected|.[]" "$work/slots" >"$work/sections"
    printf '%s' "$mode" >"$work/mode"
    printf '%s' "$arch" >"$work/arch"
    set -- "$work/mode" "$work/arch" "$objects/services.obj"
    section=0
    while IFS= read -r encoded <&4; do
        printf '%s' "$encoded" >"$work/section.hex"
        unhex "$work/section.hex" >"$work/section.$section"
        set -- "$@" "$work/section.$section"
        section=$((section+1))
    done 4<"$work/sections"
    check "$work/count" coff_checks "$@"
    count=$(cat "$work/count")
    case $count in ''|*[!0-9]*) die "invalid object check count $count" ;; esac
    if [ "$mode" = clocks ]; then
        [ "$count" = 3 ] || die 'missing clock functions'
        echo "$arch matched all three service clock functions and both Windows imports"
    else
        echo "$arch matched mk_rt_yield, worker storage and all relocations, rejected $count edits"
    fi
}

options '--inputs --architecture --clang' '' "$@"
mode=probe
if [ "$arguments" -gt 0 ]; then mode=$argument_1; fi
case $mode in probe|clocks|machine|native-io) ;;
    *) refuse_usage "argument mode: invalid choice: '$mode' (choose from probe, clocks, machine, native-io)" ;;
esac
if $has_architecture; then
    case $opt_architecture in x86_64|aarch64) ;;
        *) refuse_usage "argument --architecture: invalid choice: '$opt_architecture' (choose from x86_64, aarch64)" ;;
    esac
fi
if [ "$arguments" -gt 0 ]; then expect mode --architecture; else expect '' --architecture; fi
if [ "$mode" = native-io ]; then required=true; else required=false; fi
if [ "$required" != "$has_inputs" ] || { $has_inputs && [ -z "$opt_inputs" ]; }; then
    refuse_usage '--inputs is required only for native-io'
fi
if ! $has_clang; then opt_clang='C:/Program Files/LLVM/bin/clang.exe'; fi
arch=$opt_architecture
case $mode in
    probe) prefixed 'scheduler check failed: ' check_probe ;;
    native-io) prefixed 'native I/O check failed: ' check_native ;;
    clocks) prefixed 'clock check failed: ' check_object ;;
    machine) prefixed 'scheduler COFF check failed: ' check_object ;;
esac
finished=yes
