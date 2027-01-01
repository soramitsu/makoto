#!/bin/sh
# Check linked Windows PE entries against fresh executions of their
# verified Core. The Makoto checkers derive every Lean source and decide
# every transcript. This host stages files and runs the pinned tools.
# The options function assigns the opt_ and has_ variables.
# shellcheck disable=SC2016,SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/lean.sh"
. "$win/host/entries.sh"
. "$win/host/schedules.sh"
. "$win/host/reader.sh"
export LC_ALL=C

new_output() { [ ! -e "$1" ] && [ ! -L "$1" ]; }
# Refuse a file that another process created after the option check.
publish_directory() { mkdir -p "$(dirname "$1")" && mkdir "$1"; }

# Each byte block is checked and replayed separately. The final theorem
# requires a gap-free cover of all 256 values in the kernel.
check_block() {
    first=$(($2*block_size))
    byte_block "$work/block.$first" "$first"
    mv "$work/block.$first" "$1/Bytes$first.lean"
    compile_module "$1" "Bytes$first"
    one_theorem "$1.logs/Bytes$first" "bytes_$first" || die "unexpected dependencies for byte block $first"
}
all_inputs() {
    pool $((256/block_size)) check_block "$1"
    stream_proof "$work/stream"
    mv "$work/stream" "$1/Stream.lean"
    compile_module "$1" Stream
    one_theorem "$1.logs/Stream" stream_entry || die 'unexpected dependencies for stream theorem'
}

check_read() {
    case $2 in
        PairExecution) theorem=pair_stream_entry ;; PairReads) theorem=pair_read_entry ;;
        OctetReads) theorem=octet_read_entry ;; *) theorem='' ;;
    esac
    stage_module "$1" "$2"
    compile_module "$1" "$2"
    # shellcheck disable=SC2086
    check_dependencies "$2" "$1.logs/$2" $theorem
}
check_read_case() {
    # shellcheck disable=SC2086
    name=$(printf '%s\n' $read_cases | sed -n "$(($2+1))p")
    check_read "$1" "$name"
}
read_inputs() {
    for name in $read_model PairExecution; do check_read "$1" "$name"; done
    # Keep the large symbolic proof terms in separate modules so each
    # kernel replay can release its memory before starting another case.
    # shellcheck disable=SC2086
    set -- "$1" $read_cases
    pool $(($#-1)) check_read_case "$1"
    for name in PairReads PairContract OctetContract; do check_read "$1" "$name"; done
}

# interpret_release KAMOTSU NAME CORE DIRECTORY runs every reference input
# and leaves the first output and exit status in DIRECTORY.
interpret_release() (
    kamotsu=$1 name=$2 core=$3 directory=$4
    mkdir "$directory"
    package=$(package_path "$name")
    entry_source "$directory/inputs" inputs '{name:$name,pairs:$pairs,runs:[]}' --arg name "$name"
    jq -r '.[]|"input \(.)"' "$directory/inputs" >"$directory/rows"
    : >"$directory/runs"
    while IFS= read -r row <&4; do
        data=${row#input }
        printf '%s' "$data" >"$directory/input.hex"
        unhex "$directory/input.hex" >"$directory/input"
        interpret "$kamotsu" "$package" "$core" "$directory/input" "$directory/result"
        hex "$directory/result" >"$directory/result.hex"
        jq -cn --arg data "$data" --rawfile output "$directory/result.hex" --argjson status "$reference_status" \
            '[$data,$output,$status]' >>"$directory/runs"
        if [ ! -f "$directory/status" ]; then
            mv "$directory/result" "$directory/output"
            printf '%s' "$reference_status" >"$directory/status"
        fi
    done 4<"$directory/rows"
    entry_source "$directory/accepted" reference '{name:$name,pairs:$pairs,runs:$runs}' \
        --arg name "$name" --slurpfile runs "$directory/runs"
)

check_fixture() {
    # shellcheck disable=SC2046
    set -- "$1" $(fixture_counts | sed -n "$(($2+1))p")
    fixture=$work/entries/$2
    mode=bind
    if $has_mutations && [ "$2" = transfer ]; then mode=controls; fi
    bind_release "$mode" "$fixture.bound" "$2" "$3" "$arch" "$inputs/$2.exe" "$inputs/$2.ofuda" "$inputs/$2.json"
    interpret_release "$kamotsu" "$2" "$(jq -r '.[0]' "$fixture.bound")" "$fixture"
    status=$(cat "$fixture/status")
    module=$(title "$2")
    entry_proof "$fixture/code" "$arch" "$inputs/$2.exe" "$2" "$fixture/output" "$status" "$has_mutations"
    mv "$fixture/code" "$1/$module.lean"
    compile_module "$1" "$module"
    lines "$1.logs/$module" >"$fixture/log"
    entry_source "$fixture/steps" log '{names:($scenarios[0]|map(.[0])),log:$log[0]}' \
        --slurpfile scenarios "$fixture/code.scenarios" --slurpfile log "$fixture/log"
    hex "$fixture/output" >"$fixture/output.hex"
    jq -cn --arg name "$2" --argjson count "$3" --argjson status "$status" --slurpfile bound "$fixture.bound" \
        --slurpfile verdict "$inputs/$2.json" --slurpfile steps "$fixture/steps" --slurpfile runs "$fixture/inputs" \
        --rawfile output "$fixture/output.hex" '{($name):{core:$bound[0][0],obligations:$count,toolchain:$bound[0][1],
            ofuda:$verdict[0].ofuda,artifact:$verdict[0].artifact,exit_status:$status,stdout_hex:$output,
            steps:$steps[0],reference_cases:($runs[0]|length)}}' >"$fixture.entry"
    steps=$(jq -r "[to_entries[]|\"'\(.key)': \(.value)\"]|\"{\"+join(\", \")+\"}\"" "$fixture/steps")
    echo "$arch $2: $steps, $(($(wc -c <"$fixture/output"))) bytes, exit $status"
}

audit() {
    usage="usage: $program ARCH --inputs DIRECTORY --kamotsu FILE [--makotoc FILE] --output DIRECTORY
       [--mutations] [--jobs N] [--unsigned | --run-id ID --attempt N --commit SHA]
       $program writes|diagnostics ARCH --inputs DIRECTORY --report FILE --output DIRECTORY [--jobs N]
       $program contracts ARCH --inputs DIRECTORY --proofs DIRECTORY [--mutations] [PRODUCER]
       $program reader ARCH --bound N [--inputs DIRECTORY --makotoc FILE | --core FILE --image FILE]
       [--output DIRECTORY] [--jobs N] [PRODUCER]
       $program pair-sweep ARCH BINARY [--report FILE] [--core-runner FILE [--makotoc FILE]] [--statuses FILE]
       [--jobs N]"
    options "--inputs --kamotsu --makotoc --output --jobs $producer_options" "--mutations $producer_flags" "$@"
    require_arch
    expect arch --inputs --kamotsu --output
    if $has_jobs; then require_integer --jobs "$opt_jobs"; fi
    check_producer_options "$opt_inputs"
    if ! require_jobs || ! new_output "$opt_output"; then refuse_usage 'use a positive --jobs and a new output directory'; fi
    arch=$argument_1
    if ! $has_makotoc; then
        opt_makotoc=$(dirname "$opt_kamotsu")/makotoc
        case $opt_kamotsu in *.exe) opt_makotoc=$opt_makotoc.exe ;; esac
    fi
    prepare_checkers pe_reader pe_cases entry_sources core_links receipt_checks projection refinement
    kamotsu=$(realpath "$opt_kamotsu")
    makotoc=$(realpath "$opt_makotoc")
    directory=$work/proof inputs=$work/inputs
    mkdir "$directory" "$inputs" "$work/entries"
    cp -RP "$opt_inputs/." "$inputs/"
    check_producer "$work/origin" "$inputs" "$arch"
    prepare_toolchain "$directory"
    for name in $model; do
        stage_module "$directory" "$name"
        compile_module "$directory" "$name"
    done
    pool "$(($(fixture_counts | wc -l)))" check_fixture "$directory"
    for name in $fixtures; do cat "$work/entries/$name.entry"; done >"$work/entries.rows"
    object "$work/entries.json" "$work/entries.rows"
    jq -e '[.[].toolchain]|unique|length==1' "$work/entries.json" >/dev/null ||
        die 'mixed toolchain builds in Windows release export'
    encode . "$work/entries.json" >"$work/entries.sorted"
    core_links export "$makotoc" "$directory" "$work/entries.sorted"
    core_programs "$work/programs" "$directory" "$work/entries.sorted" reader
    core_programs "$work/programs" "$directory" "$work/entries.sorted" writer
    if $has_mutations; then
        output_controls "$work/controls" "$arch" "$inputs" "$work/entries.json"
        mv "$work/controls" "$directory/OutputTests.lean"
        compile_module "$directory" OutputTests
    fi
    echo "$arch checking all 256 input bytes"
    all_inputs "$directory"
    echo "$arch proving input streams and all 32-bit read errors"
    read_inputs "$directory"
    for path in "$directory"/*.lean; do
        pin=$(sha256 "$path")
        printf '%s %s\n' "$pin" "${path##*/}"
    done >"$work/source.rows"
    jq -acRn '[inputs|split(" ")|{(.[1]):.[0]}]|add' "$work/source.rows" >"$work/sources"
    jq -an --indent 2 --arg arch "$arch" --argjson mutations "$has_mutations" --slurpfile origin "$work/origin" \
        --slurpfile entries "$work/entries.json" --slurpfile sources "$work/sources" \
        '{architecture:$arch,provenance:$origin[0],entries:$entries[0],mutations:$mutations,
          stream_theorems:{octet:"stream_entry",pair:"pair_stream_entry"},
          read_theorems:{octet:"octet_read_entry",pair:"pair_read_entry"},source_sha256:$sources[0]}' >"$work/results.json"
    publish_directory "$opt_output"
    cp "$directory/lean-toolchain" "$opt_output/"
    cp -R "$directory/core" "$opt_output/core"
    cp "$directory"/*.lean "$opt_output/"
    cp "$work/results.json" "$opt_output/results.json"
}

# Compile only local sources and the literal PE bytes. Never import code
# from a downloaded proof bundle or execute the Windows binary here.
compile_sweep() {
    proof=$1
    prepare_toolchain "$1"
    for name in $model PairSweep; do stage_module "$1" "$name"; done
    set -- "$1"
    for name in $model PairSweep Main; do
        in_proof lean -c "$name.c" -o "$name.olean" "$name.lean" || die "$name failed Lean checking"
        set -- "$@" "$name.c"
    done
    shift
    compile_c_tool "$proof" sweep "$@"
}
sweep_range() {
    # shellcheck disable=SC2046
    set -- "$1" "$2" $(jq -r --argjson i "$2" '.[$i][]' "$1/ranges")
    "$tool" "$3" "$4" >"$1/statuses.$2" || die "the compiled model failed for [$3, $4)"
    [ "$(($(wc -c <"$1/statuses.$2")))" = $(($4-$3)) ] || die "wrong number of exit statuses for ($3, $4)"
}
# Exercise the compiled Lean model on every input of length zero, one or two.
# core_statuses RUNNER MAKOTOC REPORT OUT runs the interpreter audit on fresh
# Core of all ten entries. The compiler prints Core only after it has proved
# the package or replayed its stored proofs. The audit compares the digest of
# the Core with the report.
core_statuses() {
    exporter=$(command -v "$2") || die "missing $2, see --makotoc"
    exporter=$(realpath "$exporter")
    runner=$(realpath "$1") report=$(realpath "$3")
    mkdir "$work/cores"
    fixture_counts >"$work/fixtures"
    while read -r name _ <&6; do
        package=$(realpath "$(package_path "$name")")
        status=0
        ( cd "$package" && PATH='' KAMOTSU_EVIDENCE_CACHE=off "$exporter" emit-core "$package" ) \
            >"$work/cores/$name.json" || status=$?
        [ "$status" = 0 ] || die "$exporter returned non-zero exit status $status for $name"
    done 6<"$work/fixtures"
    status=0
    PATH='' KAMOTSU_EVIDENCE_CACHE=off "$runner" --suite "$report" "$work/cores" >"$4" || status=$?
    [ "$status" = 0 ] || die "$runner returned non-zero exit status $status"
}
pair_sweep() {
    program="$program pair-sweep"
    usage="usage: $program ARCH BINARY [--report FILE] [--core-runner FILE [--makotoc FILE]] [--statuses FILE] [--jobs N]
       pair_audit is the --core-runner. The compiler comes from --makotoc, MAKOTOC or the PATH."
    options '--report --core-runner --makotoc --statuses --jobs' '' "$@"
    require_arch
    expect 'arch binary'
    require_jobs || refuse_usage '--jobs must be positive'
    if $has_core_runner && ! $has_report; then refuse_usage '--core-runner requires --report'; fi
    if $has_statuses && ! $has_core_runner; then refuse_usage '--statuses requires --core-runner'; fi
    arch=$argument_1 binary=$argument_2
    present "$binary"
    parse_image "$work/layout" "$arch" "$binary"
    printf '%s' "$arch" >"$work/arch"
    printf '%s' "$prelude" >"$work/prelude"
    check "$work/generated" pair_checks "$work/arch" "$binary" "$work/prelude"
    artifact=$(head -n 1 "$work/generated")
    directory=$work/proof
    mkdir "$directory"
    tail -n +2 "$work/generated" >"$directory/Main.lean"
    if $has_report; then
        canonical "$opt_report" >"$work/report"
        check_image "$work/report" "$arch" pair "$binary" entry
        jq -e --arg artifact "$artifact" '.entries.pair.artifact==$artifact' "$work/report" >/dev/null ||
            die 'pair projection differs from the refinement report'
        check_model "$work/report"
        if $has_core_runner; then
            $has_makotoc || opt_makotoc=${MAKOTOC:-makotoc}
            core_statuses "$opt_core_runner" "$opt_makotoc" "$opt_report" "$work/reference"
        fi
    fi
    compile_sweep "$directory"
    printf ranges >"$work/mode"
    printf '%s' "$jobs" >"$work/jobs"
    check "$directory/ranges" pair_checks "$work/mode" "$work/jobs"
    ranges=$(jq length "$directory/ranges")
    pool "$ranges" sweep_range "$directory"
    range=0
    while [ "$range" -lt "$ranges" ]; do
        cat "$directory/statuses.$range"
        range=$((range+1))
    done >"$work/statuses"
    if $has_core_runner; then
        printf compare >"$work/mode"
        check "$work/agreed" pair_checks "$work/mode" "$work/reference" "$work/statuses"
        if $has_statuses; then
            ( set -C; cat "$work/statuses" >"$opt_statuses" ) || die "cannot create $opt_statuses"
        fi
        echo "$arch pair Core and PE statuses agree, SHA-256 $(cat "$work/agreed")"
    fi
    echo "$arch pair $artifact passed $pair_count compiled-model cases"
}

# Require the kernel to reject this particular equality. A bad import,
# timeout, parser error or an ineffective mutation is a failed control.
reject_contract() {
    proof=$1 limit=300 lean_status=0
    in_proof lean -s 131072 -j 2 --stdin <"$3" >"$1.logs/rejected" 2>"$1.logs/errors" || lean_status=$?
    limit=''
    encode -n --argjson status "$lean_status" --arg expected "$4" --rawfile stdout "$1.logs/rejected" \
        --rawfile stderr "$1.logs/errors" \
        '{mode:"rejection",status:$status,stdout:$stdout,stderr:$stderr,expected:$expected}' >"$work/rejection"
    if ! attempt "$work/rejected" core_sources "$work/rejection"; then
        die "failed $2 control: $(jq -r '"\(.stdout[:800]) \(.stderr[:300])"' "$work/rejection")"
    fi
    echo "rejected $2"
}
# contract_controls DIRECTORY ARCHIVE ENTRIES reader|writer constructs the
# altered contracts from archived bytes after checking each Core digest.
contract_controls() {
    controls=$(mktemp -d "$work/contracts.XXXXXXXX")
    if [ "$4" = writer ]; then
        names='mask transfer'
        printf '{"mode":"mutations","writers":true}' >"$controls/request"
        printf '%s\n' projectCore projectCore >"$controls/expected"
    else
        names='octet pair'
        specifications octet "$controls/spec"
        encode '{mode:"mutations",writers:false,files}' "$controls/spec/request" >"$controls/request"
        printf '%s\n' 'read files' projectCore projectCore >"$controls/expected"
    fi
    control_directory=$1 archive=$2 parent=$3
    set -- "$controls/request"
    for name in $names; do
        read_core "$controls/$name" "$archive" "$parent" "$name"
        set -- "$@" "$controls/$name"
    done
    check "$controls/rows" core_sources "$@"
    [ "$(jq length "$controls/rows")" = "$(($(wc -l <"$controls/expected")))" ] || die 'wrong number of contract controls'
    control=0
    while IFS= read -r required <&5; do
        label=$(jq -r --argjson i "$control" '.[$i][0]' "$controls/rows")
        jq -e --argjson i "$control" --arg required "$required" '.[$i][1]==$required' "$controls/rows" >/dev/null ||
            die "wrong contract control for $label"
        jq -j --argjson i "$control" '.[$i][2]' "$controls/rows" >"$controls/code"
        reject_contract "$control_directory" "$label" "$controls/code" "$required"
        control=$((control+1))
    done 5<"$controls/expected"
    rm -rf "$controls"
}

# prepare_module DIRECTORY GENERATED MODULE compiles local dependencies
# before the module itself. Never run or load Lean files from the archive.
prepare_module() {
    if [ "$3" = Lean ] || [ "$3" = Std ] || [ -e "$2/$3.checked" ]; then return 0; fi
    if [ -f "$2/$3.lean" ]; then cp "$2/$3.lean" "$1/$3.lean"; else stage_module "$1" "$3"; fi
    # shellcheck disable=SC2046
    set -- "$1" "$2" "$3" $(sed -n 's/^import \([A-Za-z0-9_][A-Za-z0-9_]*\)$/\1/p' "$1/$3.lean")
    while [ "$#" -gt 3 ]; do
        prepare_module "$1" "$2" "$4"
        # A nested call replaces no positional parameter of its caller.
        dependency_directory=$1 dependency_generated=$2 dependency_module=$3
        shift 4
        set -- "$dependency_directory" "$dependency_generated" "$dependency_module" "$@"
    done
    compile_silent "$1" "$3" 'proof output'
    : >"$2/$3.checked"
}
contracts() {
    usage="usage: $program contracts ARCH --inputs DIRECTORY --proofs DIRECTORY [--mutations]
       [--unsigned | --run-id ID --attempt N --commit SHA]"
    options "--inputs --proofs $producer_options" "--mutations $producer_flags" "$@"
    require_arch
    expect arch --inputs --proofs
    check_producer_options "$opt_inputs"
    arch=$argument_1
    check_producer "$work/origin" "$opt_inputs" "$arch"
    fixture_counts >"$work/counts"
    : >"$work/entries.rows"
    while read -r name count <&4; do
        bind_release bind "$work/bound" "$name" "$count" "$arch" \
            "$opt_inputs/$name.exe" "$opt_inputs/$name.ofuda" "$opt_inputs/$name.json"
        jq -c --arg name "$name" '{($name):.}' "$work/bound" >>"$work/entries.rows"
    done 4<"$work/counts"
    jq -es '[.[][][1]]|unique|length==1' "$work/entries.rows" >/dev/null || die 'mixed Windows toolchains'
    encode -s 'map(map_values({core:.[0]}))|add' "$work/entries.rows" >"$work/entries.json"
    directory=$work/proof generated=$work/generated
    mkdir "$directory" "$generated"
    prepare_toolchain "$directory"
    core_programs "$generated/CorePrograms.lean" "$opt_proofs" "$work/entries.json" reader
    core_programs "$generated/WriterPrograms.lean" "$opt_proofs" "$work/entries.json" writer
    for side in reader writer; do
        if [ "$side" = writer ]; then prepare_module "$directory" "$generated" WriterCorrect
        else prepare_module "$directory" "$generated" SourceCorrect; fi
        core_plan "$work/plan" "$side"
        jq -r '.theorems|keys_unsorted[]' "$work/plan" >"$work/$side.names"
        while IFS= read -r name <&4; do
            read_core "$work/core.json" "$opt_proofs" "$work/entries.json" "$name"
            public=$(title "$name")Public
            proof_source "$work/source" contract "$name" "$work/core.json"
            mv "$work/source" "$directory/$public.lean"
            compile_module "$directory" "$public"
            check_proof_log contract "$name" "$directory.logs/$public"
            echo "$name public contracts checked"
        done 4<"$work/$side.names"
        if $has_mutations; then contract_controls "$directory" "$opt_proofs" "$work/entries.json" "$side"; fi
    done
}

reader_batch() {
    sed -n "$(($2+1))p" "$1.parts" >"$1.part.$2"
    batch=$(title "$(jq -r .key "$1.part.$2")")
    case $batch in ''|*[!A-Za-z0-9_]*) die "invalid reader batch $batch" ;; esac
    jq -j .value "$1.part.$2" >"$1/$batch.lean"
    rm "$1.part.$2"
    compile_module "$1" "$batch"
    lines "$1.logs/$batch" >"$1.batch.$2"
}
reader_progress() {
    if [ $(($1%8)) = 0 ]; then echo "$arch checked $1/$2 reader batches"; fi
}
replay_reader() {
    directory=$1 image=$2 core=$3 bound=$4 controls=$5
    reader_input "$work/reader-input" "$arch" "$image" "$core" "$bound"
    prepare_toolchain "$directory"
    check "$work/reader-model" reader_plans model
    jq -r '.[]' "$work/reader-model" >"$work/reader-modules"
    while IFS= read -r name <&4; do
        stage_module "$directory" "$name"
        compile_silent "$directory" "$name" output
    done 4<"$work/reader-modules"
    cp "$work/reader-input" "$directory/ReaderInput.lean"
    compile_module "$directory" ReaderInput
    lines "$directory.logs/ReaderInput" >"$work/reader-log"
    encode -n --slurpfile log "$work/reader-log" --argjson bound "$bound" '{log:$log[0],bound:$bound}' >"$work/transcript"
    check "$directory.plan" reader_plans discover "$work/transcript"
    if $controls; then
        cp "$win/reader_plans/ReaderControls.lean.in" "$directory/ReaderControls.lean"
        compile_module "$directory" ReaderControls
        if [ -s "$directory.logs/ReaderControls" ]; then die 'unexpected reader controls output'; fi
    fi
    jq -c '.parts|to_entries[]' "$directory.plan" >"$directory.parts"
    batches=$(($(wc -l <"$directory.parts")))
    progress=reader_progress
    pool "$batches" reader_batch "$directory"
    progress=''
    jq -j .proof "$directory.plan" >"$directory/ReaderProof.lean"
    compile_module "$directory" ReaderProof
    batch=0
    while [ "$batch" -lt "$batches" ]; do
        cat "$directory.batch.$batch"
        batch=$((batch+1))
    done >"$work/batches"
    lines "$directory.logs/ReaderProof" >"$work/conclusion"
    encode --slurpfile batches "$work/batches" --slurpfile conclusion "$work/conclusion" \
        '.+{batches:$batches,conclusion:$conclusion[0]}' "$work/transcript" >"$work/complete"
    check "$work/branches" reader_plans verify "$work/complete"
    branches=$(cat "$work/branches")
    case $branches in ''|*[!0-9]*) die "invalid branch count $branches" ;; esac
    echo "$arch reader translation checked for all byte streams, at most $bound reads, $branches branches, $batches batches"
}
without_newline() {
    # Remove exactly one final newline from the canonical Core text.
    size=$(($(wc -c <"$1")))
    if [ "$size" -gt 0 ] && [ "$(tail -c 1 "$1" | od -An -tx1 | tr -d ' \n')" = 0a ]; then size=$((size-1)); fi
    head -c "$size" "$1"
}
reader() {
    usage="usage: $program reader ARCH --bound N [--inputs DIRECTORY --makotoc FILE | --core FILE --image FILE]
       [--output DIRECTORY] [--jobs N] [--unsigned | --run-id ID --attempt N --commit SHA]"
    options "--bound --jobs --inputs --makotoc --core --image --output $producer_options" "$producer_flags" "$@"
    require_arch
    expect arch --bound
    require_integer --bound "$opt_bound"
    if $has_jobs; then require_integer --jobs "$opt_jobs"; fi
    check_producer_options "$opt_inputs"
    if $has_output && { ! $has_inputs || [ "$opt_bound" != 2 ] || ! new_output "$opt_output"; }; then
        refuse_usage 'the regression archive requires --inputs, --bound 2 and a new output directory'
    fi
    case $opt_bound in -*) refuse_usage 'require nonnegative --bound and positive --jobs' ;; esac
    require_jobs || refuse_usage 'require nonnegative --bound and positive --jobs'
    arch=$argument_1
    if $has_inputs && $has_makotoc && ! $has_image && ! $has_core; then
        layout=inputs
        if $has_run_id; then
            layout=signed
            verify_inputs "$work/origin" "$opt_inputs" "$arch"
        else
            printf '{"unsigned":true}' >"$work/origin"
        fi
        reader_binding "$work/entry" "$opt_inputs" "$arch" "$layout"
        image=$work/entry.release/escape.exe
        makotoc=$(realpath "$opt_makotoc")
        package=$win/fixtures/escape status=0
        ( cd "$package" && PATH='' KAMOTSU_EVIDENCE_CACHE=off "$makotoc" emit-core "$(host_path "$package")" </dev/null ) \
            >"$work/emitted" || status=$?
        [ "$status" = 0 ] || die "$makotoc emit-core returned non-zero exit status $status"
        without_newline "$work/emitted" >"$work/core.json"
        encode '{entry:.}' "$work/entry" >"$work/regression"
        check "$work/regression.ok" reader_plans regression "$work/regression" "$work/core.json"
    elif $has_image && $has_core && ! $has_inputs && ! $has_makotoc; then
        image=$opt_image
        present "$image"
        present "$opt_core"
        without_newline "$opt_core" >"$work/core.json"
    else
        refuse_usage 'supply either --inputs and --makotoc or --image and --core'
    fi
    mkdir "$work/proof"
    cp "$image" "$work/image"
    prepare_checkers pe_reader projection core_sources entry_sources reader_plans
    replay_reader "$work/proof" "$work/image" "$work/core.json" "$opt_bound" "$has_inputs"
    if $has_output; then
        reader_archive "$work/published" publish "$work/proof" "$arch" "$work/image" "$work/core.json" \
            "$work/entry" "$work/origin" "$opt_output"
    fi
}

# compile_enumerator DIRECTORY PLAN MAIN builds the native walk over the
# checked model. Its proposals carry no authority of their own.
compile_enumerator() {
    proof=$1 plan=$2 main=$3
    entry=$(jq -r .generator "$plan")
    jq -r '.model[],.generator' "$plan" >"$work/model-names"
    set --
    while IFS= read -r name <&4; do
        if [ "$name" = "$entry" ]; then cp "$main" "$proof/$name.lean"; else stage_module "$proof" "$name"; fi
        in_proof lean -j 2 -c "$name.c" -o "$name.olean" "$name.lean" || die "$name failed Lean checking"
        case $name in
            "$entry"|WriteGenerator|DiagnosticGenerator) ;;
            *) in_proof leanchecker "$name" || die "leanchecker refused $name" ;;
        esac
        set -- "$@" "$name.c"
    done 4<"$work/model-names"
    compile_c_tool "$proof" writer "$@"
}
# One silent local module for each name, as rows for compile_all.
local_modules() { jq -c "$2[]|[.,null,[]]" "$1"; }

schedules() {
    kind=$1
    shift
    usage="usage: $program $kind ARCH --inputs DIRECTORY --report FILE --output DIRECTORY [--jobs N]"
    options '--inputs --report --output --jobs' '' "$@"
    require_arch
    expect arch --inputs --report --output
    if ! require_jobs || ! new_output "$opt_output"; then refuse_usage 'use a positive --jobs and a new output directory'; fi
    arch=$argument_1 side=$(model_kind "$kind")
    if [ "$side" = writer ]; then role=writer; else role=entry; fi
    directory=$work/proof images=$work/images archive=$(dirname "$opt_report")
    mkdir "$directory" "$images"
    present "$opt_report"
    cp "$opt_report" "$work/parent"
    canonical "$work/parent" >"$work/report"
    jq -c .entries "$work/parent" >"$work/entries.json"
    encode . "$work/entries.json" >"$work/entries.sorted"
    schedule "$work/plan" plan '{kind:$kind}' --arg kind "$kind"
    check_model "$work/report"
    jq -r '.inputs[]' "$work/plan" >"$work/image-names"
    while IFS= read -r name <&4; do
        present "$opt_inputs/$name.exe"
        cp "$opt_inputs/$name.exe" "$images/$name.exe"
        check_image "$work/report" "$arch" "$name" "$images/$name.exe" "$role"
        parse_image "$work/layout" "$arch" "$images/$name.exe"
    done 4<"$work/image-names"
    core_programs "$work/programs" "$archive" "$work/entries.sorted" "$side"
    schedule_images "$work/binaries" "$work/plan" "$images"
    schedule "$work/prepared" prepare '{arch:$arch,kind:$kind,entries:$entries[0],images:$images[0]}' \
        --arg arch "$arch" --arg kind "$kind" --slurpfile entries "$work/entries.json" --slurpfile images "$work/binaries"
    prepare_checkers refinement core_sources write_sources
    prepare_toolchain "$directory"
    jq -j .main "$work/prepared" >"$work/main"
    compile_enumerator "$directory" "$work/plan" "$work/main"
    local_modules "$work/plan" .before >"$work/before"
    compile_all "$work/before" "$directory"
    : >"$work/entry.rows"
    : >"$work/graph.rows"
    jq -r '.tables|keys_unsorted[]' "$work/prepared" >"$work/cases"
    while IFS= read -r trace <&6; do
        set -- "$trace"
        # The plan supplies at most one numeric argument to the walk.
        # shellcheck disable=SC2046
        set -- "$@" $(jq -r '.argv[]' "$work/plan")
        proof=$directory
        in_proof "$tool" "$@" >"$work/walk" || die "the schedule walk failed for $trace"
        lines "$work/walk" >"$work/walk.lines"
        schedule "$work/graph" parse '{lines:$lines[0]}' --slurpfile lines "$work/walk.lines"
        jq -acj --arg name "$trace" '.tables[$name]' "$work/prepared" >"$work/table"
        schedule "$work/checked" table '$table[0]+{frames:$graph[0][0],links:$graph[0][1]}' \
            --slurpfile table "$work/table" --slurpfile graph "$work/graph"
        jq -r --arg arch "$arch" --arg name "$trace" \
            '"\($arch) \($name): \(.entry.frames) frames, \(.entry.responses) responses"' "$work/checked"
        jq -ac .waves "$work/checked" >"$work/waves"
        compile_waves "$work/waves" "$directory"
        jq -ac --arg name "$trace" '{($name):.entry}' "$work/checked" >>"$work/entry.rows"
        jq -ac --arg name "$trace" '{($name):.}' "$work/graph" >>"$work/graph.rows"
        echo "$arch $trace replayed in kernel"
    done 6<"$work/cases"
    object "$work/entries" "$work/entry.rows"
    if [ "$side" = writer ]; then
        local_modules "$work/plan" .after >"$work/after"
        jq -c '.outputs[]' "$work/prepared" >>"$work/after"
        compile_all "$work/after" "$directory"
        jq -ac '[.mixed]' "$work/prepared" >"$work/waves"
    else
        object "$work/graphs" "$work/graph.rows"
        schedule_controls "$work/waves" "$arch" "$images" "$work/graphs"
    fi
    compile_waves "$work/waves" "$directory"
    core_plan "$work/core" "$side"
    jq -r '.release|keys_unsorted[]' "$work/core" >"$work/release-names"
    : >"$work/release.rows"
    while IFS= read -r name <&4; do
        read_core "$work/core.json" "$archive" "$work/entries.sorted" "$name"
        proof_source "$work/source" release "$name" "$work/core.json"
        jq -acn --arg name "$name" --rawfile source "$work/source" '{($name):$source}' >>"$work/release.rows"
    done 4<"$work/release-names"
    object "$work/releases" "$work/release.rows"
    schedule "$work/jobs.json" proofs '{kind:$kind,core:$core[0],programs:$programs,releases:$releases[0]}' \
        --arg kind "$kind" --slurpfile core "$work/core" --rawfile programs "$work/programs" \
        --slurpfile releases "$work/releases"
    jq -c '.[]' "$work/jobs.json" >"$work/proofs"
    compile_all "$work/proofs" "$directory"
    contract_controls "$directory" "$archive" "$work/entries.sorted" "$side"
    jq -acjn --arg kind "$kind" --arg arch "$arch" --slurpfile entries "$work/entries" --slurpfile core "$work/core" \
        --arg directory "$(host_path "$directory")" \
        '{mode:"report",kind:$kind,arch:$arch,entries:$entries[0],core:$core[0],directory:$directory}' >"$work/request"
    check "$work/results.json" write_sources "$work/request" "$work/parent"
    publish_directory "$opt_output"
    cp "$directory/lean-toolchain" "$directory"/*.lean "$work/results.json" "$opt_output/"
}

case ${1:-} in
    writes|diagnostics) schedules "$@" ;;
    reader) shift; reader "$@" ;;
    contracts) shift; contracts "$@" ;;
    pair-sweep) shift; pair_sweep "$@" ;;
    *) audit "$@" ;;
esac
finished=yes
