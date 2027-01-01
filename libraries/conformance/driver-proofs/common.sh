# shellcheck shell=sh
# For the scripts beside this file, which set $here: the work directory $work
# with the program tool/, and functions to build packages and to export pins.
# TOOL names a finished build of tool/, which saves test.sh from building it
# for each run.
bin=${BIN:-"$here/../../../target/toolchain"}
bin=$(CDPATH='' cd "$bin" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-drivers.XXXXXXXX")
stage=
trap 'rm -rf "$work" ${stage:+"$stage"}' EXIT
trap 'exit 1' HUP INT TERM
umask 022

fail() {
    printf '%s\n' "$1" >&2
    exit 1
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}

# build DIRECTORY NAME compiles a package to $work/NAME.
build() {
    "$bin/makoto-package" build-checked "$1" > "$work/program.c"
    set -- "$work/program.c" -o "$work/$2"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@"
}
if [ -n "${TOOL:-}" ]; then cp "$TOOL" "$work/tool"; else build "$here/tool" tool; fi

# alone PROGRAM ARGUMENT... runs a program without an environment and for at most
# 180 seconds of processor time. With sanitizers it gets ten times as long, and
# a path to find the program that names functions in their reports.
alone() {
    if [ "${SANITIZE:-0}" = 1 ]; then path=$PATH seconds=1800; else path='' seconds=180; fi
    (ulimit -t "$seconds"; exec env -i "PATH=$path" "$@")
}

# stage_for OUTPUT makes $stage beside a new output directory.
stage_for() {
    if [ -e "$1" ] || [ -L "$1" ]; then fail "Choose a new destination, $1 exists."; fi
    mkdir -p "$(dirname "$1")"
    parent=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)
    stage=$(mktemp -d "$parent/makoto-drivers.XXXXXXXX")
}

# export_tree REPOSITORY DIRECTORY REVISION [PATH...] reads a commit without
# working files and refuses anything but regular files.
export_tree() {
    repository=$1
    directory=$2
    shift 2
    git -C "$repository" ls-tree -r -z "$@" > "$work/list" || fail "$repository doesn't have $1."
    if tr '\0' '\n' < "$work/list" | cut -d ' ' -f 1 | grep -qv '^100[67][45][45]$'; then
        fail "$repository has something other than regular files."
    fi
    mkdir "$directory"
    revision=$1
    shift
    git -C "$repository" archive --format=tar "$revision" -- "$@" > "$work/archive.tar" ||
        fail "$repository can't be exported."
    tar -xf "$work/archive.tar" -C "$directory"
    rm "$work/archive.tar"
}

# patch_copy DIRECTORY PATCH SHA256 WHITESPACE
patch_copy() {
    [ "$(digest < "$2")" = "$3" ] || fail "Wrong patch $2"
    (
        cd "$1"
        GIT_CEILING_DIRECTORIES=$(dirname "$1") git apply --no-index "--whitespace=$4" "$2"
    )
}

# port_pin DIRECTORY REVISION PORT PATCHES applies the development patch of an
# exported library. PORT is the digest of the patch, or a dash if it has none.
port_pin() {
    [ "$3" = - ] || patch_copy "$1" "$4/$(basename "$1")-$(printf %.8s "$2")-port.patch" "$3" nowarn
}

# freeze PROVER sets $prover to its real path and $frozen to its digest.
# unchanged checks after the replay that it is still the same.
freeze() {
    prover=$(realpath "$1") || fail "Missing prover $1"
    frozen=$(digest < "$prover")
    echo "Compiler SHA-256 $frozen"
    total=0
}
unchanged() {
    [ "$(digest < "$prover")" = "$frozen" ] || fail "The prover changed during the replay."
}

# replay NAME DIRECTORY MODE... runs the prover on a package. The tool checks its
# output with the given mode and prints the number of goals.
replay() {
    name=$1
    package=$2
    shift 2
    result=0
    KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=2 ${slot:+"$slot"} "$prover" --package "$package" \
        --message-format json proof-coverage < /dev/null > "$work/report" || result=$?
    if [ "$result" -ne 0 ]; then
        head -c 500 "$work/report" >&2
        fail "$name failed ($result)"
    fi
    goals=$("$work/tool" "$@" "$name" "$work/report") || fail "$name is refused."
    echo "$name   $goals replayed, no open goals"
    total=$((total + goals))
}
