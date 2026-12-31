# Shared process adapter for the native word observers. The calling
# script supplies native, work, image and core with a private work tree.
release=$native/release
formal=$native/../lean

literal_copy() {
    if [ ! -d "$work/build/$1" ]; then
        mkdir -p "$work/build/$1" || return 1
        cp -R "$native/$1/Kamotsu.toml" "$native/$1/src" "$work/build/$1/" || return 1
    fi
}

# Print the path of a program after its build has succeeded. Outside POSIX
# mode bash goes on after a failed step in a command substitution, so each
# step returns its failure.
literal_build() {
    case "$1" in
        frame_obligations) literal_copy frame_distance || return 1 ;;
        frame_closed|ccitt_machine)
            literal_copy frame_machine || return 1
            literal_copy word_terms || return 1 ;;
        frame_trace)
            literal_copy frame_distance || return 1
            literal_copy frame_machine || return 1
            literal_copy word_terms || return 1 ;;
        release/literal_machine)
            literal_copy word_terms || return 1
            literal_copy frame_machine || return 1
            literal_copy release/term_bindings || return 1 ;;
        release/slot_claims|release/frame_paths) literal_copy release/term_bindings || return 1 ;;
        core_equivalence|core_observer|closed_fixtures|encoder_preflight)
            literal_copy word_terms || return 1
            literal_copy core_model || return 1 ;;
    esac
    literal_copy "$1" || return 1
    "${KAMOTSU:-kamotsu}" --package "$work/build/$1" build >&2 || return 1
    printf '%s\n' "$work/build/$1/target/debug/${1##*/}"
}

# literal_result FILE COMMAND...: a checker that prints nothing has failed,
# whatever its status. A later step could read its empty file as null.
literal_result() {
    literal_file=$1
    shift
    "$@" >"$literal_file" || return 1
    [ -s "$literal_file" ] || { echo "no result from ${1##*/} $2" >&2; return 1; }
}

# Keep one frozen image for both the affine CRC16 interpreter and its
# independent Lean progress decoder.
ccitt_prepare() {
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    machine=${MAKOTO_CCITT_MACHINE:-$(literal_build ccitt_machine)}
    cp "$1" "$work/image"
    cp "$2" "$work/core"
    literal_result "$work/ranges" "$reader" ranges "$work/image" "$work/core"
    literal_result "$work/table" "$reader" constants "$work/image" "$native/ccitt_machine/constants.json"
    literal_result "$work/selection" "$tables" select "$work/core" "$native/ccitt_machine/selection.json" "$work/ranges" "$work/image"
}

literal_prepare() {
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    machine=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
    cp "$image" "$work/image"
    cp "$core" "$work/core"
    literal_result "$work/ranges" "$reader" ranges "$work/image" "$work/core"
    literal_result "$work/linkage" "$reader" linkage "$work/image"
    literal_result "$work/selection" "$tables" select "$work/core" "$release/literal_machine/${selection:-codec}.json" \
        "$work/ranges" "$work/image"
    literal_result "$work/keys" "$machine" symbols "$work/selection"
    literal_result "$work/bodies" "$reader" code "$work/image" "$work/keys"
}

literal_run() {
    action=$1
    shift
    "$machine" "$action" "$work/selection" "$work/bodies" "$work/linkage" "$@"
}

literal_audit() (
    mkdir -p "$1/audit/Norito"
    export LEAN_PATH="$1"
    cd "$formal"
    lean -DwarningAsError=true -o "$1/audit/Norito/$2.olean" "audit/Norito/$2.lean"
    leanchecker "audit.Norito.$2"
)

# Return only the proof accepted for these exact regenerated DIMACS bytes.
# Retain the independent streaming checker for large proof inputs.
literal_rup() (
    cnf=$1/problem.cnf
    proof=$1/refutation.lrat
    if [ "$(wc -c < "$proof")" -ge 1048576 ] || [ "$(wc -c < "$cnf")" -gt 134217728 ]; then
        checker=${MAKOTO_STREAM_RUP:-$work/rup}
        if [ ! -x "$checker" ]; then
            c++ -std=c++17 -O3 -Wall -Wextra -Werror "$native/rup.cpp" -o "$work/rup"
        fi
    else
        checker=${MAKOTO_RUP_CHECK:-$work/build/rup_check/target/debug/rup_check}
        if [ ! -x "$checker" ]; then checker=$(literal_build rup_check); fi
    fi
    "$checker" "$cnf" "$proof" >/dev/null
)

# A fourth argument adds the caller's checked dependency directories.
literal_lean() (
    folder=$1
    module=$2
    replay=$3
    export LEAN_PATH="$folder${4:+:$4}"
    cd "$formal"
    if [ "$replay" != plain ]; then
        export MAKOTO_CORE_LRAT_DIR="$folder"
        unset MAKOTO_CORE_REPLAY_DIR
        if [ -n "$replay" ]; then
            export MAKOTO_CORE_REPLAY_DIR="$replay"
        else
            MAKOTO_CORE_CADICAL=$(lake env which cadical)
            export MAKOTO_CORE_CADICAL
        fi
        set -- "-Dsat.solver=$native/core_lrat.sh"
    else
        set --
    fi
    # Some callers inspect an expected failure. In a shell conditional
    # errexit is disabled throughout the function body.
    lean "$@" -DwarningAsError=true -R "$folder" -o "$folder/$module.olean" "$folder/$module.lean" || exit "$?"
    leanchecker "$module" || exit "$?"
    if [ "$replay" != plain ]; then literal_rup "$folder"; fi
)

# Replay one theorem and its complete generated axiom audit. Never load a
# proof from the release archive in place of regenerating the statement.
frame_theorem() (
    folder=$1
    module=$2
    theorem=$3
    index=$4
    mkdir -p "$folder"
    jq -erj ".[$index]" "$work/packet" > "$work/theorem"
    printf '{"module":"%s","theorem":"%s"}\n' "$module" "$theorem" > "$work/obligation"
    "$renderer" theorem "$work/obligation" "$work/theorem" "$native/core_axioms.lean.inc" > "$work/module"
    case "$(head -n 1 "$work/module")" in
        plain) ;;
        distance) literal_audit "$folder" SliceDistance ;;
        *) exit 1 ;;
    esac
    sed '1d' "$work/module" > "$folder/$module.lean"
    literal_lean "$folder" "$module" ''
)
