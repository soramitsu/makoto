# Host steps that the drivers for compiled bodies share. Source this file
# with `here` set to the reconciliation directory. The Makoto readers
# decide every comparison. The host runs them, Lean and the C compiler.
# shellcheck shell=sh source=proof_host.sh
. "$here/proof_host.sh"

# The number of jobs without --jobs.
default_jobs=3

# The macOS shell gives status 0 after an unset variable or a syntax error,
# so only a run that sets finished=yes at its end may succeed. The mark of
# proof_fail is a failure as well. Some hosts replace the trap of proof_host.sh.
guard() {
    finished=
    trap 'status=$?; [ ! -e "$work/broken" ] || [ "$status" != 0 ] || status=1; rm -rf "$work"
        [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
}

# A program that ends with 0 and prints nothing has failed.
silent() { echo 'invalid Core inputs' >&2; return 1; }

# ask PROGRAM ARGUMENT... prints the answer of a reader.
ask() {
    "$@" >"$work/tmp/answer" || return $?
    [ -s "$work/tmp/answer" ] || silent || return 1
    cat "$work/tmp/answer"
}

# check PROGRAM ARGUMENT... runs a check without a result. It answers ok.
check() {
    verdict=$(ask "$@") || return $?
    [ "$verdict" = ok ] || silent
}

# quoted TEXT prints a JSON string. The text comes from a $( ), which hides
# a failure. No digest is empty.
quoted() {
    [ -n "$1" ] || silent || return 1
    printf '"%s"\n' "$1"
}

# pinned FILE LIMIT DIGEST prints a file with that digest. An empty digest is
# a lookup that failed. proof_archive would read the file unchecked.
pinned() {
    [ -n "$3" ] || silent || return 1
    proof_archive read "$1" "$2" "$3"
}

misuse() { usage >&2; echo "${0##*/}: error: $1" >&2; exit 2; }

# options REQUIRED VALUES FLAGS "$@"
# Set the variable named like each option. A dash in a name becomes a low
# line. An absent option is empty, except for the defaults of cc and jobs.
options() {
    required=$1 values=" $1 $2 " flags=" $3 "
    shift 3
    for name in $values $flags; do eval "$(printf %s "$name" | tr - _)=''"; done
    # The drivers read these.
    # shellcheck disable=SC2034
    cc=/usr/bin/clang jobs=$default_jobs
    while [ "$#" -gt 0 ]; do
        case $1 in
            --help|-h) usage; finished=yes; exit 0 ;;
            --*=*) name=${1%%=*} value=${1#*=} count=1 ;;
            --*) name=$1 value=${2:-} count=2 ;;
            *) misuse "unrecognized arguments: $1" ;;
        esac
        name=${name#--}
        variable=$(printf %s "$name" | tr - _)
        case "$flags|$values" in
            *" $name "*'|'*)
                [ "$count" = 2 ] || misuse "argument --$name: ignored explicit argument"
                value=1 count=1 ;;
            *'|'*" $name "*) [ -n "$value" ] || misuse "argument --$name: expected one argument" ;;
            *) misuse "unrecognized arguments: --$name" ;;
        esac
        eval "$variable=\$value"
        shift "$count"
    done
    missing=''
    for name in $required; do
        eval "value=\$$(printf %s "$name" | tr - _)"
        [ -n "$value" ] || missing="$missing${missing:+, }--$name"
    done
    [ -z "$missing" ] || misuse "the following arguments are required: $missing"
}

# Exactly one of the named options.
one_of() {
    chosen=''
    for name; do
        eval "value=\$$name"
        [ -n "$value" ] || continue
        [ -z "$chosen" ] || misuse "argument --$name: not allowed with argument --$chosen"
        chosen=$name
    done
    [ -n "$chosen" ] || misuse "one of the arguments --$(echo "$*" | sed 's/ / --/g') is required"
}

# at_most LIMIT checks the number of jobs.
at_most() {
    case $jobs in ''|0*|*[!0-9]*|???*) misuse "argument --jobs: invalid choice: $jobs" ;; esac
    [ "$jobs" -le "$1" ] || misuse "argument --jobs: invalid choice: $jobs"
}

# Set the variable named like each package to its executable.
readers() {
    for package; do
        if [ "$package" = gzip_member ]; then member_reader; else proof_reader "$package"; fi
        eval "$package=\$reader"
    done
}

# The gzip reader uses a library. A private copy keeps the path to it.
member_reader() {
    reader=$work/readers/gzip_member
    if [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/gzip_member" ]; then
        reader=$PROOF_READERS/gzip_member
    elif [ ! -x "$reader" ]; then
        tree=$work/packages/tree/formal/native/reconciliation
        mkdir -p "$tree" "$work/packages/tree/libraries"
        cp -R "$here/gzip_member" "$tree/"
        cp -R "$here/../../../libraries/flate2" "$work/packages/tree/libraries/"
        "${KAMOTSU:-kamotsu}" --package "$tree/gzip_member" build >&2 || exit 1
        mv "$tree/gzip_member/target/debug/gzip_member" "$reader"
        rm -rf "$work/packages/tree"
    fi
}

# The content of a gzip file with one member and nothing after it.
restored() {
    rm -f "$2"
    "$gzip_member" "$1" 367001600 "$2" || exit 1
    [ -e "$2" ] || proof_die 'invalid IR gzip'
}

absolute() {
    (CDPATH='' cd -- "$1" 2>/dev/null && pwd -P) || proof_die "missing directory $1"
}

sha256() { proof_archive digest "$1"; }

# holds FOLDER LIST: the folder has exactly the names in the sorted list.
holds() { (cd "$1" && find . ! -name . -prune) | cut -c3- | LC_ALL=C sort | cmp -s - "$2"; }

# A regular file within a size limit.
sized() { proof_archive read "$1" "$2" >"$work/tmp/sized" || exit 1; }

# Join named JSON files to one canonical document.
joined() {
    proof_archive object "$@" >"$work/tmp/object" || exit 1
    proof_archive compact "$work/tmp/object" || exit 1
}

# One member of a JSON file as a canonical document. An empty pointer takes
# the whole file.
member() {
    if [ -z "$2" ]; then proof_archive compact "$1" || exit 1
    else
        proof_json "$1" "$2" >"$work/tmp/member" || exit 1
        proof_archive compact "$work/tmp/member" || exit 1
    fi
}

# The listings of the model and of the two runtime files, with their pins.
listings() {
    mkdir "$2"
    while read -r name want; do
        restored "$1/ir/$name.ll.gz" "$2/$name.ll"
        [ "$(sha256 "$2/$name.ll")" = "$want" ] || proof_die "LLVM digest $name"
    done <<'EOF'
armv9 8d91f21c8503f47c95eb1362e513fc6ac81464ada3f5f2ee127107d496e8ef9d
sail.c 92ccf522b662353e4a76f6dd53cddb674454dc2c145aae916bafb2173ca19a81
sail_failure.c 8ee184d2d2c54af090e5e169541e734c1f63b08024a6b5734e454256953a7024
EOF
}

# Translate three listings. A refusal has the status 1 and a reason. Silence,
# another status and a file that cannot be written are failures of the run.
# They stop it, also inside a condition.
lower() {
    : >"$4" || exit 1
    : >"$work/reason" || exit 1
    code=0
    # With set -e, Bash 3.2 gives a missing program the status 1.
    (
        set +e
        "$semantics_images" "$1" "$2" "$3/armv9.ll" "$3/sail.c.ll" "$3/sail_failure.c.ll" >"$4" 2>"$work/reason"
        exit $?
    ) || code=$?
    if [ "$code" = 0 ] && [ -s "$4" ]; then return 0; fi
    if [ "$code" = 1 ] && [ -s "$work/reason" ]; then return 1; fi
    cat "$work/reason" >&2
    proof_die 'invalid Core inputs'
}

# Translate or stop with the reason.
image() { lower "$@" || proof_die "$(cat "$work/reason")"; }

# Copy a folder of listings and edit one function as the plan says.
alter() {
    rm -rf "$work/changed"
    mkdir "$work/changed"
    edited=$(ask "$semantics_listing" change "$1" "$2" "$3" "$plan" "$4/armv9.ll" "$4/sail.c.ll" \
        "$4/sail_failure.c.ll" "$work/changed/new") || exit 1
    for name in armv9 sail.c sail_failure.c; do
        if [ "$name" = "$edited" ]; then mv "$work/changed/new" "$work/changed/$name.ll"
        else ln "$4/$name.ll" "$work/changed/$name.ll"; fi
    done
}

# The number of controls of one kind. There is no kind without any.
rows() {
    count=$(jq --arg s "$1" --arg t "$2" '.[$s][$t] | length' "$plan") || exit 1
    case $count in ''|0|*[!0-9]*) proof_die "missing controls $1 $2" ;; esac
    echo "$count"
}

# Every malformed text in the plan has to be refused with a reason.
malformed() {
    total=$(rows "$1" malformed)
    i=0
    while [ "$i" -lt "$total" ]; do
        alter "$1" malformed "$i" "$2"
        if lower extracted "$1" "$work/changed" "$work/packet"; then
            proof_die "reader accepted $(jq -r --arg s "$1" --argjson i "$i" '.[$s].malformed[$i][2]' "$plan")"
        fi
        printf 'Reader rejected %s - %s\n' "$(jq -r --arg s "$1" --argjson i "$i" '.[$s].malformed[$i][0]' "$plan")" \
            "$(head -n 1 "$work/reason" | cut -c1-70)"
        i=$((i+1))
    done
}

# Run a Lean tool in the proof directory. The transcript is $proof/run.log.
lean_run() {
    tool=$1
    shift
    # A control reads this file. It must not see an earlier transcript.
    rm -f "$proof/run.log"
    status=0
    (
        cd "$proof" || exit 2
        LEAN_PATH="$proof" LEAN_NUM_THREADS=2 PATH="$lean:/usr/bin:/bin" "$lean/$tool" "$@"
    ) >"$proof/run.log" 2>&1 || status=$?
}

lean_build() {
    [ "$2" = "$proof/$1.lean" ] || cp "$2" "$proof/$1.lean"
    lean_run lean -j1 -DwarningAsError=true -o "$1.olean" "$1.lean"
}

# Stop with a heading and the start of the last transcript.
failed() {
    { printf '%s\n' "$1"; clip "$proof/run.log" "$2"; echo; } >&2
    exit 1
}

# The first characters of a file.
clip() { jq -jRs --argjson count "$2" '.[0:$count]' "$1"; }

# An exit code as text. A signal gives a negative number.
exit_code() { if [ "$1" -gt 128 ]; then echo "-$(($1 - 128))"; else echo "$1"; fi; }

# refused KIND NAME THEOREM SOURCE: the last compiler run must have rejected
# the theorem. Lean reports an error with the status 1. A run that a signal
# or a limit ended rejects nothing, whatever it printed before.
refused() {
    [ "$status" -le 1 ] || failed "unexpected Lean exit $(exit_code "$status") for $3" 1200
    check "$semantics_controls" failure "$1" "$2" "$3" "$status" "$4" "$proof/run.log"
}

# Compile without a warning, then replay the module in the kernel. Keep the
# transcript of the compiler.
lean_good() {
    lean_build "$1" "$2"
    [ "$status" = 0 ] || failed "$1" 2000
    mv "$proof/run.log" "$proof/$1.log"
    lean_run leanchecker "$1"
    [ "$status" = 0 ] || failed "kernel replay $1" 2000
}

# Compiled modules of an earlier run, without their sources.
compiled() {
    mkdir "$2"
    cp "$1"/*.olean "$2/"
}

# The transcripts of named modules as one document.
transcripts() {
    rm -rf "$work/tmp/logs"
    mkdir "$work/tmp/logs"
    for name; do cp "$proof/$name.log" "$work/tmp/logs/"; done
    proof_archive modules "$work/tmp/logs" .log >"$work/tmp/transcripts" || exit 1
    proof_archive compact "$work/tmp/transcripts" || exit 1
}

# Compare compiled code with the Lean interpreter on the states of a plan.
# Results are in $trial. The program and its listings are there already.
interpret() {
    cp "$here/semantics_states/$1.lean" "$proof/Cases.lean"
    code=0
    (
        cd "$proof" || exit 2
        LEAN_PATH="$proof" LEAN_NUM_THREADS=2 PATH="$lean:/usr/bin:/bin" "$lean/lean" --run Cases.lean
    ) <"$trial/inputs" >"$trial/lean.out" 2>"$trial/lean.err" || code=$?
    if [ "$code" != 0 ]; then
        { echo interpreter; clip "$trial/lean.err" 1000; clip "$trial/lean.out" "$2"; echo; } >&2
        exit 1
    fi
}

# The digests of the files that the record lists for this driver.
current() {
    # shellcheck disable=SC2046
    ask "$semantics_controls" files "$here" $(jq -r --arg s "$1" '.[$s].current | keys[]' "$cases") \
        >"$work/$1.current" || exit 1
}

# The driver of a report with a single digest for it. New reports hold the
# digest of the list above. Issued ones keep the digest of their own run.
authenticate() {
    current "$1"
    identity=$(sha256 "$work/$1.current")
    if [ "$2" = "$identity" ]; then
        cp "$work/$1.current" "$work/$1.recorded"
    else
        identity=$2
        jq -n --arg k "semantics_$1.py" --arg v "$2" '{($k): $v}' >"$work/$1.recorded"
    fi
    ask "$semantics_records" "$1" "$cases" "$work/$1.current" "$work/$1.recorded" >/dev/null || exit 1
    printf '"%s"\n' "$identity" >"$work/driver.json"
}

# A new report records the files of its own run.
identify() {
    current "$1"
    quoted "$(sha256 "$work/$1.current")" >"$work/driver.json"
}
