# Shared by the integrated_*.sh and effect_*.sh hosts. Source this file
# after setting `here` to its directory and `work` to a private directory.
#
#   joint_stage combined|policy PACKET ARM DIR   derive a joint build source
#   joint_verify combined|policy BUILD DIR       authenticate a compiled one
#   joint_compile combined|policy DIR GMP BUILD  compile it with Clang
#   joint_link combined|policy GMP DRIVER BUILD DIR [FLAG...]
#                                                link a trial, print its path
#
# joint_stage leaves armv9.c, lib/, choices.patch and arith-shiftr.patch in
# DIR. The policy build adds constraints.patch, rows.json, rules.json and
# source.sail. joint_build/profile.json and constraint_guards/profile.json
# contain all of the digests.

die() { echo "$*" >&2; exit 1; }
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }

# An upper-case variable such as JOINT_BUILD overrides the reader. Otherwise
# build it once from the checked-out sources in the private directory.
reader() {
    eval "tool=\${$(printf %s "$1" | tr a-z A-Z):-}"
    if [ -z "$tool" ]; then
        tool=$work/readers/$1/target/debug/$1
        if [ ! -x "$tool" ]; then
            mkdir -p "$work/readers/$1"
            cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/readers/$1/"
            "${KAMOTSU:-kamotsu}" --package "$work/readers/$1" build >&2 || return 1
        fi
    fi
    echo "$tool"
}

# call OUTPUT READER ARGUMENT...: an empty reply is also a refusal.
call() {
    reply=$1
    tool=$(reader "$2") || die "cannot build $2"
    shift 2
    "$tool" "$@" >"$reply" || exit 1
    [ -s "$reply" ] || die 'invalid Core inputs'
}

packet_json() {
    reply=$1
    shift
    call "$reply" json_packets build "$@"
}
field() { "$(reader json_packets)" text "$1" "$2"; }

# take SOURCE COPY LIMIT [SHA256]: read a regular file once and check the copy.
take() {
    if [ ! -f "$1" ] || [ -L "$1" ] || ! head -c "$(($3+1))" "$1" >"$2" 2>/dev/null ||
       [ "$(wc -c <"$2")" -gt "$3" ]; then
        die "bad input ${1##*/}"
    fi
    [ -z "${4:-}" ] || [ "$(sha "$2")" = "$4" ] || die "different bytes for ${1##*/}"
}

# inventory DIR NAME...: the directory has these entries and no others.
inventory() {
    entries=$(cd "$1" 2>/dev/null && find . -mindepth 1 -maxdepth 1 | LC_ALL=C sort) || return 1
    shift
    [ "$entries" = "$(printf './%s\n' "$@" | LC_ALL=C sort)" ]
}

joint_profile() {
    if [ "$1" = policy ]; then echo "$here/constraint_guards/profile.json"
    else echo "$here/joint_build/profile.json"; fi
}
joint_pin() { field "$(joint_profile "$1")" "/$2"; }

# The names and digests of the pinned Arm sources, in packet order.
arm_files() {
    call "$2" arm_sources inspect new "$1/inputs/new/arm-v9.4-a"
}

joint_runtime() {
    sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2/release" >/dev/null ||
        die 'different bytes for sail-0.19.tbz or staging failure'
    mkdir "$2/lib"
    guards=$here/constraint_guards/profile.json
    jq -r '.runtime|to_entries[]|"\(.value) \(.key)"' "$guards" >"$2/runtime"
    while read -r pin name; do
        [ "$name" != sail.c ] || pin=$(joint_pin combined originalRuntime)
        [ -f "$2/release/$name" ] && [ ! -L "$2/release/$name" ] ||
            die "expected regular file $name"
        cp "$2/release/$name" "$2/lib/$name"
        [ "$(sha "$2/lib/$name")" = "$pin" ] || die "wrong input $name"
    done <"$2/runtime"
    call "$2/arith-shiftr.patch" a32_runtime patch "$2/release/sail.c"
    call "$2/lib/sail.c" a32_runtime repair "$2/release/sail.c"
    rm -rf "$2/release"
    joint_library "$2/lib" "$2" || die 'wrong runtime'
}

# Compare every library file with the runtime table from joint_runtime.
joint_library() {
    while read -r pin name; do
        [ "$(sha "$1/$name")" = "$pin" ] || return 1
    done <"$2/runtime"
}

joint_rows() {
    base=$1/inputs/new/arm-v9.4-a
    arm_files "$1" "$2/arm.json"
    jq -c '[.inputs[][0]]' "$2/arm.json" >"$2/names.json"
    jq -r '.inputs[]|"\(.[1]) \(.[0])"' "$2/arm.json" >"$2/pins"
    mkdir "$2/arm"
    set -- "$2" "$base"
    index=0
    while read -r pin name; do
        index=$((index+1))
        file=$(printf '%s/arm/%03d' "$1" "$index")
        take "$2/$name" "$file" 12582912 "$pin"
        # Python joined the files with LF and added none at the end.
        if [ "$index" -gt 1 ]; then echo >>"$1/source.sail"; fi
        cat "$file" >>"$1/source.sail"
    done <"$1/pins"
    call "$1/rows.json" constraint_guards source "$1/names.json" "$1"/arm/*
}

joint_stage() {
    kind=$1
    packet=$2
    arm=$3
    dir=$4
    [ "$kind" != policy ] || joint_rows "$packet" "$dir"
    take "$arm/compiler/fixed/arm-v9.4-a/c/armv9.c" "$dir/original.c" 536870912 \
        "$(joint_pin combined original)"
    plan=$here/choice_trials/choices.json
    call "$dir/original.spans" compiler_views index "$dir/original.c"
    jq -c --slurpfile plan "$plan" '. as $s|[$plan[0].choices[]|$s[.]]' "$dir/original.spans" >"$dir/regions"
    call "$dir/reply" choice_trials patch "$plan" "$dir/regions" "$dir/original.c"
    tail -n +2 "$dir/reply" >"$dir/choices.patch"
    call "$dir/joint.c" joint_build model "$here/joint_build/profile.json" "$plan" "$dir/reply" \
        "$dir/original.spans" "$dir/original.c"
    joint_runtime "$packet" "$dir"
    call "$dir/joint.spans" compiler_views index "$dir/joint.c"
    if [ "$kind" = combined ]; then
        mv "$dir/joint.c" "$dir/armv9.c"
        return
    fi
    call "$dir/rules.json" constraint_guards rules "$dir/rows.json"
    jq -c --slurpfile p "$(joint_profile policy)" --slurpfile r "$dir/rules.json" \
        '.[$p[0].call]+[$r[0]]' "$dir/joint.spans" >"$dir/edit"
    call "$dir/edited" constraint_guards edit "$dir/edit" "$dir/joint.c"
    head -n 1 "$dir/edited" >"$dir/patch.json"
    call "$dir/constraints.patch" json_packets text "$dir/patch.json"
    tail -n +2 "$dir/edited" >"$dir/armv9.c"
    [ "$(sha "$dir/armv9.c")" = "$(joint_pin policy model)" ] || die 'changed policy source'
}

# joint_verify KIND BUILD DIR: require the source in DIR and the pinned
# object and executable. Copy the object that was checked to DIR/armv9.o.
joint_verify() {
    take "$2/armv9.c" "$3/built.c" 536870912 "$(joint_pin "$1" model)"
    while read -r pin name; do
        take "$2/lib/$name" "$3/built.lib" 1048576 "$pin"
        cmp -s "$3/built.lib" "$3/lib/$name" || die 'staged input drift'
    done <"$3/runtime"
    take "$2/armv9.o" "$3/armv9.o" 134217728 "$(joint_pin "$1" object)"
    cmp -s "$3/built.c" "$3/armv9.c" || die 'staged input drift'
    rm "$3/built.c"
    while read -r pin name; do
        case $name in *.h)
            take "$2/$name" "$3/built.lib" 1048576
            cmp -s "$3/built.lib" "$3/lib/$name" || die 'changed build header' ;;
        esac
    done <"$3/runtime"
    take "$2/armv9" "$3/built.exe" 134217728 "$(joint_pin "$1" executable)"
    rm "$3/built.exe" "$3/built.lib"
}

joint_compile() {
    [ "$(sha "$2/armv9.c")" = "$(joint_pin "$1" model)" ] || die 'wrong build source'
    gmp=$(CDPATH='' cd -- "$3" && pwd -P)
    mkdir -- "$4" "$4/lib"
    cp "$2/armv9.c" "$4/armv9.c"
    while read -r pin name; do
        cp "$2/lib/$name" "$4/lib/$name"
        case $name in *.h) cp "$2/lib/$name" "$4/$name" ;; esac
    done <"$2/runtime"
    (cd "$4" && /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) ||
        die 'model compilation failed'
    take "$4/armv9.o" "$2/armv9.o" 134217728 "$(joint_pin "$1" object)"
    mkdir "$work/link"
    exe=$(joint_link "$1" "$gmp" "$here/joint_build/main.c" "$2" "$work/link") || exit 1
    cp "$exe" "$4/armv9"
    chmod 755 "$4/armv9"
    rm -rf "$work/link"
}

# joint_link KIND GMP DRIVER DIR FOLDER [FLAG...]: DIR holds the checked
# lib/, runtime and armv9.o. FOLDER is a new directory for this link.
joint_link() {
    kind=$1
    gmp=$(CDPATH='' cd -- "$2" && pwd -P)
    [ "$(sha "$4/armv9.o")" = "$(joint_pin "$kind" object)" ] && joint_library "$4/lib" "$4" ||
        die 'mixed or stale joint link'
    cp "$4"/lib/* "$4/armv9.o" "$5/"
    cp "$3" "$5/trial.c"
    folder=$5
    shift 5
    joint_link_trial "$folder" "$gmp" trial "$@"
}

# Link staged sources after the caller has checked the complete input set.
joint_link_trial() {
    folder=$1
    gmp=$2
    output=$3
    shift 3
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json")
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$gmp/include" "$@" \
        trial.c $sources armv9.o -L "$gmp/lib" -lgmp -lz -o "$output") >&2 || die 'trial link failed'
    echo "$(CDPATH='' cd -- "$folder" && pwd -P)/$output"
}

# publish_files DIR DEST archive|out NAME...: compare with an archive that
# has exactly these files, or write them to a new directory.
publish_files() {
    from=$1
    dest=$2
    mode=$3
    shift 3
    if [ "$mode" = archive ]; then
        inventory "$dest" "$@" || die "${wrong_inventory:-archive inventory}"
        for name in "$@"; do
            take "$dest/$name" "$work/saved" 16777216
            cmp -s "$work/saved" "$from/$name" || die "changed $name"
        done
    else
        mkdir -- "$dest"
        for name in "$@"; do cp "$from/$name" "$dest/$name"; done
    fi
}

# host_options VALUES FLAGS REQUIRED "$@": set opt_NAME for each option and
# require one of --out and --archive. A dash in a name becomes a low line.
host_options() {
    values=" $1 "
    flags=" $2 "
    required=$3
    shift 3
    for name in $values $flags; do eval "opt_$(printf %s "$name" | tr - _)="; done
    while [ "$#" -gt 0 ]; do
        case $1 in --help|-h) usage; exit 0 ;; --*) ;; *) misuse "unrecognized arguments: $1" ;; esac
        name=${1#--}
        value=
        given=
        case $name in *=*) value=${name#*=}; name=${name%%=*}; given=1 ;; esac
        shift
        key=$(printf %s "$name" | tr - _)
        case $flags in *" $name "*)
            [ -z "$given" ] || misuse "argument --$name: ignored explicit argument"
            eval "opt_$key=1"
            continue ;;
        esac
        case $values in *" $name "*) ;; *) misuse "unrecognized arguments: --$name" ;; esac
        if [ -z "$given" ]; then
            [ "$#" -gt 0 ] || misuse "argument --$name: expected one argument"
            value=$1
            shift
        fi
        [ -n "$value" ] || misuse "argument --$name: expected one argument"
        eval "opt_$key=\$value"
    done
    for name in $required; do
        eval "[ -n \"\$opt_$(printf %s "$name" | tr - _)\" ]" ||
            misuse "the following arguments are required: --$name"
    done
    [ -z "$opt_out" ] || [ -z "$opt_archive" ] || misuse 'argument --archive: not allowed with argument --out'
    [ -n "$opt_out$opt_archive" ] || misuse 'one of the arguments --out --archive is required'
}
misuse() { usage >&2; echo "${0##*/}: error: $1" >&2; exit 2; }
absent() { [ ! -e "$1" ] && [ ! -L "$1" ]; }

# Check Lean modules and publish the evidence that goes with them.
#
#   seal_proof PIN MODULES ITEMS REPORT PLAN LABEL [DETAIL...]
#
# MODULES has the X.lean files and ITEMS the other files of the archive.
# REPORT is a JSON object without the logs. PLAN has the claims that Lean
# must reject and the imports they need. The options select replay or
# archive. LABEL replaces the default summary if it is not empty.
seal_proof() {
    pin=$1
    modules=$2
    items=$3
    report=$4
    plan=$5
    label=$6
    shift 6
    if [ -n "$opt_out" ]; then
        [ -n "$opt_lean_bin" ] || die 'use --lean-bin with --out'
        replay_modules "$modules" "$opt_lean_bin" "$work/proof" "$work/logs.json" "${opt_jobs:-1}"
        reject_claims "$work/proof" "$opt_lean_bin" "$plan"
    else
        [ -z "$opt_lean_bin" ] || die 'use --lean-bin with --out'
        take "$opt_archive/report.json" "$work/archived.json" 1048576 "$pin"
        call "$work/logs.json" json_packets get "$work/archived.json" /logs
    fi
    audited=$(audit_modules "$modules" "$work/logs.json") || exit 1
    for name in "$modules"/*.lean; do
        absent "$items/${name##*/}" || die 'duplicate filename'
        cp "$name" "$items/"
    done
    file_digests "$items" >"$work/files.json"
    packet_json "$work/evidence.json" '{"logs":$1,"audited":$2,"negative":$3/negative,"files":$4}' \
        "$work/logs.json" "$work/audited" "$plan" "$work/files.json"
    call "$items/report.json" json_packets merge "$report" "$work/evidence.json"
    identity=$(sha "$items/report.json")
    if [ -n "$label" ]; then
        set -- "$label" "$identity" "$(find "$modules" -name '*.lean' | wc -l | tr -d ' ')" modules \
            "$audited" declarations "$@"
    else
        set -- Report "$identity" "$audited" declarations
    fi
    echo "$*"
    [ "$identity" = "$pin" ] || die 'different proof report'
    publish_folder "$items"
}

# table_items FILE POINTER ITEMS: write each member of an object to X.json.
table_items() {
    call "$work/tables" json_packets get "$1" "$2"
    for name in $(jq -r 'keys[]' "$work/tables"); do
        call "$3/$name.json" json_packets get "$work/tables" "/$name"
    done
}

# The names in ITEMS never contain white space.
publish_folder() {
    if [ -n "$opt_out" ]; then mode=out; else mode=archive; fi
    # shellcheck disable=SC2046
    publish_files "$1" "${opt_out:-$opt_archive}" "$mode" $(ls -A "$1")
}

file_digests() {
    (cd "$1" && shasum -a 256 -- * | sed 's/^\([0-9a-f]*\)  \(.*\)$/"\2":"\1"/' | paste -sd, - |
        sed 's/^/{/;s/$/}/')
}

# JSON object with the text of every X.EXTENSION file under its name X.
folder_texts() {
    set -- "$1" "$2" "$3"
    template=
    count=0
    list=$work/texts
    : >"$list"
    for name in "$1"/*."$2"; do
        count=$((count+1))
        base=${name##*/}
        template="$template,\"${base%."$2"}\":%$count"
        echo "$name" >>"$list"
    done
    output=$3
    set --
    while read -r name; do set -- "$@" "$name"; done <"$list"
    packet_json "$output" "{${template#,}}" "$@"
}

audit_modules() {
    names=$(cd "$1" && ls -- *.lean | sed 's/\.lean$//' | LC_ALL=C sort)
    [ "$(jq -r 'keys[]' "$2" | LC_ALL=C sort)" = "$names" ] || die 'proof module inventory'
    total=0
    for name in $names; do
        field "$2" "/$name" >"$work/log" || exit 1
        "$(reader operand_audit)" audit "$1/$name.lean" "$work/log" >"$work/claims" 2>/dev/null ||
            die "invalid proof dependencies in $name"
        total=$((total+$(cat "$work/claims")))
    done
    echo "$total" >"$work/audited"
    echo "$total"
}

lean_tools() { CDPATH='' cd -- "$1" && pwd -P; }

# replay_modules MODULES LEAN FOLDER LOGS JOBS: compile in dependency
# waves and check each compiled module with leanchecker.
replay_modules() {
    tools=$(lean_tools "$2")
    folder_texts "$1" lean "$work/modules.json"
    mkdir "$3"
    call "$work/plan" kernel_bundle dispatch "$work/modules.json" "$3"
    version=$(LEAN_PATH="$3" "$tools/lean" --version)
    case $version in 'Lean (version 4.30.0,'*) ;; *) die 'requires Lean 4.30.0' ;; esac
    cat >"$work/lean-module" <<'SCRIPT'
set -eu
cd "$1"
export LEAN_PATH="$1" LEAN_NUM_THREADS=1 PATH="$2:$PATH"
observe() {
    log=$1
    shift
    if ! "$@" </dev/null >"$log" 2>&1 || grep -Eq 'sorryAx|ofReduceBool' "$log"; then
        echo "failed $name" >&2
        tail -c 3000 "$log" >&2
        exit 255
    fi
}
name=$3
observe "$name.log" "$2/lean" -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
observe "$name.checked" "$2/leanchecker" "$name"
SCRIPT
    done=0
    total=$(wc -l <"$work/plan" | tr -d ' ')
    for wave in $(cut -d' ' -f1 "$work/plan" | uniq); do
        awk -v wave="$wave" '$1==wave{print $2}' "$work/plan" >"$work/wave"
        xargs -n 1 -P "$5" sh "$work/lean-module" "$3" "$tools" <"$work/wave" || exit 1
        while read -r name; do
            done=$((done+1))
            echo "$done/$total $name"
        done <"$work/wave"
    done
    [ "$done" = "$(find "$1" -name '*.lean' | wc -l | tr -d ' ')" ] || die 'missing kernel completion'
    folder_texts "$3" log "$4"
}

reject_claims() {
    call "$work/imports" json_packets text "$3" /imports
    jq -e '.negative|all(.[];test("[\n\r]")|not)' "$3" >/dev/null || die 'multi-line control'
    jq -j '.negative|join("\n")' "$3" >"$work/claims"
    call "$work/examples" operand_audit examples "$work/imports" "$work/claims"
    tail -n +2 "$work/examples" >"$1/False.lean"
    code=0
    (cd "$1" && LEAN_PATH="$1" LEAN_NUM_THREADS=1 "$(lean_tools "$2")/lean" -j1 False.lean) \
        </dev/null >"$work/diagnostics" 2>&1 || code=$?
    [ "$code" = 1 ] || { echo 'unexpected Lean exit' >&2; head -c 1500 "$work/diagnostics" >&2; exit 1; }
    printf '%s %s' "$(head -n 1 "$work/examples")" "$(jq '.negative|length' "$3")" >"$work/expected"
    "$(reader operand_audit)" diagnostics "$work/expected" "$work/diagnostics" >/dev/null 2>&1 || {
        echo 'unexpected negative replay' >&2
        head -c 1500 "$work/diagnostics" >&2
        exit 1
    }
}
