#!/bin/sh
# Run the four drivers on small inputs, then give each of them an input,
# a program or a reader that it must refuse.
# Usage: drivers.sh [READERS]
# READERS holds step_control and proof_archive. All other readers, Clang,
# the machines and Lean are stand-ins, so a successful run here says
# nothing about a proof. The site under test is a private copy whose pins
# name the small inputs. Its time limit is one second for a slow machine.
#
# Each kind of call is also replaced once by a program that prints and
# writes nothing and ends with status 0. EVERY=1 replaces each single call,
# which takes many times longer. KEEP=DIR keeps the packets.
set -eu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(dirname "$here")
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
finished=
trap 'status=$?; rm -rf "${work:?}"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
first='' second=''
# The process numbers contain no spaces.
# shellcheck disable=SC2086
trap 'kill $first $second 2>/dev/null; exit 1' HUP INT TERM
die() { printf '%s\n' "$1" >&2; exit 1; }
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }

real=$work/real
if [ "$#" -eq 0 ]; then
    mkdir "$real"
    for name in step_control proof_archive; do
        mkdir "$work/$name"
        cp -R "$root/$name/src" "$root/$name/Kamotsu.toml" "$work/$name/"
        "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
        mv "$work/$name/target/debug/$name" "$real/$name"
    done
else
    real=$(CDPATH='' cd -- "$1" && pwd -P)
fi

# The small Arm sources, the original C and the C of the repaired compiler.
mkdir "$work/arm" "$work/arm/src" "$work/lib" "$work/ref" "$work/col" "$work/gmp" "$work/tool" "$work/readers"
gzip -dc "$here/fixtures.json.gz" >"$work/all.json"
jq -r '.files|keys[]' "$work/all.json" >"$work/names"
while read -r name; do
    case $name in
        arith.sail) path=lib/$name ;;
        *.sail) path=arm/src/$name ;;
        *) path=$name ;;
    esac
    jq -j --arg k "$name" '.files[$k]' "$work/all.json" >"$work/$path"
done <"$work/names"
for name in impdefs.sail reset.sail; do echo "$name" >"$work/arm/src/$name"; done
for name in cJSON.c cJSON.h sail_config.c sail_config.h elf.c elf.h rts.c rts.h \
            sail.c sail.h sail_failure.c sail_failure.h; do echo "$name" >"$work/lib/$name"; done
echo object >"$work/model.o"

# A private copy of the drivers. `named` replaces the values of an object
# by the digests of the files in one directory.
site=$work/site next=$work/next
mkdir "$site" "$site/path_controls"
cp "$root/path_controls/enter.c" "$site/path_controls/"
for name in top_control.sh top_variant.sh thumb_reset.sh thumb_condition.sh step_host.sh proof_host.sh \
            TopControl.lean TopPaths.lean TopRepair.lean TopDepth.lean TopVariant.lean RuntimeWidth.lean \
            RuntimeClasses.lean ThumbWidth.lean ThumbCondition.lean top_depth.json top_probe.h \
            top_variant_probe.h thumb_condition.c thumb_machine.c sail-runtime-reads.patch; do
    cp "$root/$name" "$site/"
done
for name in step_control wrapper_repair top_probes exception_classes thumb_trials thumb_width \
            dispatch_clauses dispatch_decode thumb_predicates; do
    mkdir "$site/$name" "$site/$name/src"
    cp "$root/$name/Kamotsu.toml" "$site/$name/"
    for file in "$root/$name"/*.json "$root/$name"/*.lean.in; do
        [ ! -f "$file" ] || cp "$file" "$site/$name/"
    done
done
named() {
    jq -r "$2|keys[]" "$1" >"$work/keys"
    while read -r name; do
        for path in "$3/$name" "$3/$name.lean" "$work/lib/$name"; do [ ! -f "$path" ] || break; done
        pin=$(digest "$path")
        jq --arg k "$name" --arg v "$pin" "$2[\$k]=\$v" "$1" >"$next"
        mv "$next" "$1"
    done <"$work/keys"
}
# repin FILE renames the digest of an edited file in the private drivers.
repin() {
    old=$(digest "$root/$1")
    new=$(digest "$site/$1")
    for file in "$site"/*.sh; do
        sed "s/$old/$new/g" "$file" >"$next"
        cp "$next" "$file"
    done
}
patched() { jq "$2" "$1" >"$next"; mv "$next" "$1"; }
for name in TopControl TopPaths TopRepair; do cp "$root/$name.lean" "$work/ref/"; done
for name in TopWrappers TopCorrected; do echo "-- $name" >"$work/ref/$name.lean"; done
named "$site/top_depth.json" .modules "$work/ref"
repin top_depth.json
named "$site/top_probes/abi.json" .runtime "$work/lib"
repin top_probes/abi.json
for name in plan variant condition reset; do named "$site/step_control/$name.json" .sources "$work/arm/src"; done
control=$(digest "$work/control.c") fixed=$(digest "$work/fixed.c")
patched "$site/step_control/plan.json" ".model=\"$control\""
patched "$site/step_control/condition.json" ".model=\"$control\""
echo 'event native' >"$work/native.txt"
patched "$site/step_control/variant.json" \
    ".model=\"$fixed\"|.wrapper_trace=\"$(digest "$work/native.txt")\"|.width_trace=\"$(digest "$work/live.txt")\""

# Every stand-in reads this file first. If HUSH is set, it numbers the calls
# of the run in the state S and names their kind. The call HUSH, or each call
# of the program HUSH, prints and writes nothing and ends with status 0.
cat >"$work/tool/calls" <<'END'
name=${0##*/}
if [ -n "${HUSH:-}" ]; then
    [ "$HUSH" != "$name" ] || exit 0
    call=0
    [ ! -e "$S/count" ] || read -r call <"$S/count"
    call=$((call + 1))
    echo "$call" >"$S/count"
    echo "$call $name ${kind:-$1}" >>"$S/calls"
    [ "$HUSH" != "$call" ] || exit 0
fi
END

# The stand-in readers. FAULT names the fault of the run. Like the real
# readers, they refuse a machine or a Lean run that printed nothing.
cat >"$work/tool/reader" <<'END'
#!/bin/sh
set -eu
. "$SMALL/tool/calls"
sum() { cksum <"$1" | tr ' ' _; }
for last in "$@"; do :; done
# The first text of each kind is the unedited one.
again() {
    [ -e "$S/$1" ] || { sum "$2" >"$S/$1"; return 1; }
    [ "$(cat "$S/$1")" != "$(sum "$2")" ]
}
lost() {
    case ${FAULT:-} in
        silent) exit 1 ;;
        storage) echo 'invalid request or input' >&2; exit 1 ;;
    esac
}
# repaired EDITS FILE applies edits of the repair plan.
repaired() {
    jq -Rsj --slurpfile plan "$PLAN" 'reduce $plan[0].edits['"$1"'] as $e (.; split($e[0])|join($e[1]))' "$2"
}
case "$name $1" in
    'step_control '*)
        case "${FAULT:-} $*" in
            'mute definitions '*/edit*|'mute classifier '*/changed.c) exit 1 ;;
        esac
        if [ "${FAULT:-} $1" = 'agreement agreement' ]; then echo 'probe ABI differs' >&2; exit 1; fi
        status=0
        "$REAL/step_control" "$@" || status=$?
        # Another process may change an input after it was read.
        if [ "${FAULT:-}" = "after $1" ]; then echo changed >>"$VICTIM"; fi
        exit "$status" ;;
    'thumb_predicates setup') printf -- '-- %s\n' "$(sum "$last")" ;;
    'thumb_predicates links') echo '{}' ;;
    'thumb_predicates dispatch')
        if again dispatch "$last"; then lost; echo 'unexpected B T1 decision' >&2; exit 1; fi
        echo '{}' ;;
    'thumb_predicates values')
        if again values "$last"; then lost; echo 'wrong condition lookup' >&2; exit 1; fi
        echo '{"sail":[[1]],"c":[[1]]}' ;;
    'thumb_predicates sail')
        if [ "${FAULT:-}" = blind ]; then echo '{}'; exit 0; fi
        lost; echo 'Sail branch gate' >&2; exit 1 ;;
    'dispatch_clauses group') echo '[]' ;;
    'dispatch_decode unit') printf '["%s"]\n' "$(sum "$last")" ;;
    'top_probes instrument') cp "$6" "$last"; echo '{"declarations":["one"]}' ;;
    'top_probes witnesses')
        [ -s "$last" ] || { echo 'invalid top-level Arm probe' >&2; exit 1; }
        count=11
        if [ "${FAULT:-}" = probes ]; then count=12; fi
        jq -nc --argjson n "$count" '[(["import TopDepth"]+[range(10)|"-- inspect corrected \(.)"]
            +[if $n==11 then "-- inspect corrected 10" else "-- inspect corrected 10 inspect corrected 11" end]
            |join("\n")+"\n"),[range(11)|"probe\(.)"]]' ;;
    'top_probes wrong-payload') echo '-- payload' ;;
    'exception_classes tags') echo '[{},{}]' ;;
    'exception_classes sail') echo '[["row"],1]' ;;
    'exception_classes c')
        if [ "${FAULT:-}" = blind ]; then echo '[["same"],1]'; exit 0; fi
        if again "class$2" "$last"; then lost; fi
        printf '[["%s"],1]\n' "$(sum "$last")" ;;
    'exception_classes lean') cat "$SMALL/classes.lean" ;;
    'exception_classes edits')
        jq -nc --rawfile a "$2" --rawfile b "$3" '[
            ["changed number","zAArch32_ExceptionClass",($a|sub("INT64_C\\(";"INT64_C(1"))],
            ["changed exit","zAArch64_ExceptionClass",($b|sub("return ";"goto "))]]' ;;
    'wrapper_repair emission') printf 'wrapper patch\0'; cat "$SMALL/wrapper.c" ;;
    'wrapper_repair both') repaired 0,1 "$3" ;;
    'wrapper_repair rethrow') repaired 0 "$3" ;;
    'wrapper_repair width') repaired 1 "$3" ;;
    'wrapper_repair corrected'|'wrapper_repair rollback') printf -- '-- %s\n' "$1" ;;
    'thumb_trials observations')
        jq -e 'all(length>0)' "$last" >/dev/null || { echo 'invalid Thumb reset inputs' >&2; exit 1; }
        echo '[]' ;;
    'thumb_trials profile') echo '{"scope":"small"}' ;;
    'thumb_trials width') printf '[1]\nwidth patch\0derived width' ;;
    'thumb_trials bodies') printf 'a32\0a64\0pc' ;;
    'thumb_width manifest') echo '{}' ;;
    'thumb_width sail'|'thumb_width choices') echo '{}' ;;
    'thumb_width emit')
        jq -nc '{differences:{},cases:"-- cases\n",axioms:"#print axioms One\n",negative:"-- wrong\n",
            targets:["one"],edits:["one"],distinct:1,summary:{trials:1,states:1}}' ;;
    'thumb_width review')
        [ -s "$4" ] || { echo 'invalid Thumb width audit inputs' >&2; exit 1; }
        echo '{"one":[]}' ;;
    *) echo "stand-in for $name $1" >&2; exit 3 ;;
esac
END
for name in step_control thumb_predicates dispatch_clauses dispatch_decode top_probes exception_classes \
            wrapper_repair thumb_trials thumb_width; do
    cp "$work/tool/reader" "$work/readers/$name"
done
# The archive reader is watched only in the runs with HUSH.
mkdir "$work/watched"
cp "$work/readers"/* "$work/watched/"
cp "$real/proof_archive" "$work/readers/"
cat >"$work/watched/proof_archive" <<'END'
#!/bin/sh
set -eu
. "$SMALL/tool/calls"
exec "$REAL/proof_archive" "$@"
END
cat >"$work/tool/clang" <<'END'
#!/bin/sh
set -eu
case " $* " in
    *' --version '*) kind=version ;;
    *enter.c*) kind=launcher ;;
    *' -c '*) kind=object ;;
    *) kind=program ;;
esac
. "$SMALL/tool/calls"
case "$*" in
    --version)
        if [ "${FAULT:-}" = version ]; then exit 1; fi
        printf 'small clang\nsecond line\n'; exit 0 ;;
    *enter.c*) exec "${CC:-cc}" "$@" ;;
esac
case " $* " in
    *' -o '*) while [ "$1" != -o ]; do shift; done; cp "$SMALL/tool/machine" "$2" ;;
    *) for last in "$@"; do case $last in *.c) echo object >"${last%.c}.o" ;; esac; done ;;
esac
END
cat >"$work/tool/machine" <<'END'
#!/bin/sh
set -eu
case ${1:-} in ''|width) kind=${1:-wrappers} ;; *) kind=reset ;; esac
. "$SMALL/tool/calls"
# The first run of a slow machine takes three seconds and is correct.
late() {
    [ "${FAULT:-}" = slow ] && [ ! -e "$S/slept" ] || return 0
    : >"$S/slept"
    sleep 3
}
case ${0##*/} in
    observe)
        late
        cond=$((($2 - 0xd001) / 256))
        n=$(($1 >> 3)) z=$((($1 >> 2) & 1)) c=$((($1 >> 1) & 1)) v=$(($1 & 1))
        case $((cond / 2)) in
            0) hold=$z ;;
            1) hold=$c ;;
            2) hold=$n ;;
            3) hold=$v ;;
            4) hold=$((c && !z)) ;;
            5) hold=$((n == v)) ;;
            6) hold=$((n == v && !z)) ;;
        esac
        hold=$((hold ^ (cond & 1)))
        echo "$1 $2 2 $2 14 0 $1 1 5 4102 2852 $cond $hold 1" ;;
    machine)
        late
        echo row ;;
    probe) if [ "$#" = 0 ]; then cat "$SMALL/native.txt"; else cat "$SMALL/live.txt"; fi ;;
esac
END
cat >"$work/tool/lean" <<'END'
#!/bin/sh
set -eu
for last in "$@"; do :; done
case $last in
    --version) kind=version ;;
    *Axioms.lean) kind=axioms ;;
    *Bad*|ThumbWrong.lean) kind=false ;;
    *) kind=module ;;
esac
. "$SMALL/tool/calls"
case $last in
    --version) echo 'Lean (version 4.30.0, small, Release)' ;;
    *Axioms.lean) sed -n "s/^#print axioms \(.*\)/'\1' depends on axioms: [propext]/p" "$last" ;;
    *Bad*|ThumbWrong.lean) printf 'Tactic `rfl` failed\n'; exit 1 ;;
    *) while [ "$1" != -o ]; do shift; done; echo compiled >"$2" ;;
esac
END
cat >"$work/tool/leanchecker" <<'END'
#!/bin/sh
set -eu
kind=module
. "$SMALL/tool/calls"
[ -s "$1.olean" ] || { echo "uncaught exception: Could not find any oleans for: $1" >&2; exit 1; }
END
printf '#!/bin/sh\necho a refusal >&2\nexit 1\n' >"$work/tool/refusing"
chmod +x "$work/tool"/* "$work/readers"/* "$work/watched"/*

# What the collection of the reset trials would hold.
jq -Rsj --slurpfile plan "$root/wrapper_repair/plan.json" \
    'reduce $plan[0].edits[] as $e (.; split($e[0])|join($e[1]))' "$work/control.c" >"$work/wrapper.c"
printf 'derived width' >"$work/extended.c"
patched "$site/step_control/reset.json" ".models={original:\"$control\",wrapper:\"$(digest "$work/wrapper.c")\",
    extended:\"$(digest "$work/extended.c")\"}"
printf 'wrapper patch' >"$work/col/wrapper.patch"
printf 'width patch' >"$work/col/width.patch"
echo '[1]' >"$work/col/sites.json"
"$real/step_control" abi "$work/control.c" >"$work/col/thumb_abi.h"
cp "$root/thumb_machine.c" "$work/col/"
echo '{}' >"$work/col/collection.json"
for name in original wrapper extended; do echo '[]' >"$work/col/$name.json"; done
patched "$site/thumb_trials/plan.json" \
    ".profiles=(.profiles|with_entries(.value=\"$(digest "$work/col/original.json")\"))"
repin thumb_trials/plan.json

# drive CASE starts one driver. Each shell has its own site and inputs in
# $own. `in` is the folder of the run.
export SMALL="$work" REAL="$real" PLAN="$root/wrapper_repair/plan.json"
drive() {
    rm -rf "${own:?}/run"
    mkdir "$own/run" "$own/run/state"
    in=$own/run
    use=$own/inputs
    set -- "$1" --lean-bin "$work/tool" --clang "$work/tool/clang" --gmp "$work/gmp" --output "$in/out"
    case $1 in
        control) set -- top_control "$@" --arm "$use/arm" --model "$use/control.c" --native-runtime "$use/lib" ;;
        corrected)
            set -- top_control "$@" --arm "$use/arm" --model "$use/control.c" --native-runtime "$use/lib" --corrected ;;
        trace)
            set -- top_control trace --lean-bin "$work/tool" --output "$in/out" --arm "$use/arm" \
                --model "$use/control.c" --native-trace "$work/native.txt" ;;
        variant)
            set -- top_variant "$@" --arm "$use/arm" --model "$use/fixed.c" --runtime "$use/lib" --reference "$work/ref" ;;
        condition) set -- thumb_condition "$@" --arm "$use/arm" --model "$use/control.c" --runtime "$use/lib" ;;
        object)
            set -- thumb_reset object --output "$in/out" --model "$use/control.c" --runtime "$use/lib" \
                --gmp "$work/gmp" --clang "$work/tool/clang" --object "$use/model.o" ;;
        collect)
            set -- thumb_reset collect --output "$in/out" --model "$use/control.c" --runtime "$use/lib" \
                --gmp "$work/gmp" --clang "$work/tool/clang" --jobs "$jobs" ;;
        audit)
            set -- thumb_reset audit --output "$in/out" --model "$use/control.c" --arm "$use/arm" \
                --collection "$use/col" --lean-bin "$work/tool" ;;
    esac
    driver=$1
    shift 2
    code=0
    readers=$work/readers
    [ -z "$hush" ] || readers=$work/watched
    S=$in/state VICTIM=${victim:+$use/$victim} FAULT=$fault HUSH=$hush PROOF_READERS=$readers \
        "$shell" "$site/$driver.sh" "$@" </dev/null >"$own/stdout" 2>"$own/stderr" || code=$?
}
# refuse CASE FAULT REASON LABEL needs status 1 and the last line REASON.
refuse() {
    fault=$2
    drive "$1"
    [ "$code" = 1 ] || die "$shell $1 with $4: status $code instead of a refusal"
    [ "$(tail -n 1 "$own/stderr")" = "$3" ] || die "$shell $1 with $4: wanted $3, got $(cat "$own/stderr")"
    checked=$((checked + 1))
}
# replaced FILE CASE FAULT REASON LABEL changes an input during the run.
replaced() {
    victim=$1
    shift
    refuse "$@"
    cp "$work/$victim" "$own/inputs/$victim"
    victim=''
}
# hushed CASE KIND runs CASE without the answer of the call `hush`.
hushed() {
    drive "$1"
    [ "$code" = 1 ] || die "$shell $1 without the answer of $2: status $code"
    [ -s "$own/stderr" ] || die "$shell $1 without the answer of $2: no reason"
    for report in report collection; do
        [ ! -e "$in/out/$report.json" ] || die "$shell $1 without the answer of $2: published a $report"
    done
    silent=$((silent + 1))
}
# quiet CASE lists the calls of CASE and repeats it without one of them.
# leanchecker prints nothing when it succeeds, so a single silent call
# cannot be told from a good one. All its calls are replaced together.
quiet() {
    hush=0 jobs=1
    drive "$1"
    [ "$code" = 0 ] || die "$shell $1: status $code, $(cat "$own/stderr")"
    cp "$in/state/calls" "$own/calls"
    while read -r hush kind <&3; do
        key=$kind
        case $kind in
            'leanchecker '*) hush=leanchecker key=leanchecker ;;
            # One of the equal starts of the reset machines is enough.
            *' reset') ;;
            *) [ -z "${EVERY:-}" ] || key="$hush $kind" ;;
        esac
        [ -z "${EVERY:-}" ] || key="$1 $key"
        if grep -Fqx -e "$key" "$own/kinds"; then continue; fi
        echo "$key" >>"$own/kinds"
        hushed "$1" "$kind"
    done 3<"$own/calls"
    hush='' jobs=2
}
# altered FILE CASE... changes a file of the site that the drivers pin.
altered() {
    cp "$site/$1" "$own/kept"
    printf '\n' >>"$site/$1"
    changed=$1
    shift
    for case in "$@"; do refuse "$case" '' "wrong input ${changed##*/}" "a changed $changed"; done
    cp "$own/kept" "$site/$changed"
}


# trial SHELL runs all cases with one shell.
trial() {
    shell=$1
    own=$work/$shell
    mkdir "$own" "$own/inputs"
    cp -R "$work/site" "$own/"
    site=$own/site next=$own/next
    cp -R "$work/arm" "$work/lib" "$work/col" "$work/control.c" "$work/fixed.c" "$work/model.o" "$own/inputs/"
    : >"$own/kinds"
    checked=0 silent=0 victim='' fault='' hush='' jobs=2
    cat >"$own/told.sh" <<'END'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/proof_host.sh"
. "$here/step_host.sh"
step_start
ulimit -f 64
code=0
(echo first >&2; step_read "$work/reply" refusing) 2>"$work/reason" || code=$?
[ "$code" = 1 ]
[ "$(wc -c <"$work/reason")" -lt 100 ]
grep -q 'a refusal$' "$work/reason"
finished=yes
END
    for case in trace object audit collect control corrected variant condition; do
        drive "$case"
        [ "$code" = 0 ] || die "$shell $case: status $code, $(cat "$own/stderr")"
        [ ! -s "$own/stderr" ] || die "$shell $case: diagnostic $(cat "$own/stderr")"
        report=$in/out/report.json
        [ "$case" != collect ] || report=$in/out/collection.json
        [ -s "$report" ] || die "$shell $case: no report"
        if grep -Eq ':[[:space:]]*""' "$report"; then die "$shell $case: empty value in the report"; fi
        if [ -n "${KEEP:-}" ]; then
            mkdir -p "$KEEP/$shell"
            cp -R "$in/out" "$KEEP/$shell/$case"
            cp "$own/stdout" "$KEEP/$shell/$case.stdout"
        fi
        quiet "$case"
    done

    # Every driver checks both shared plans and compares their ABI with the reader.
    altered top_probes/abi.json control variant condition object audit
    altered wrapper_repair/plan.json control variant condition object audit
    altered thumb_trials/plan.json condition object audit
    for case in control variant condition object audit; do
        refuse "$case" agreement 'probe ABI differs' 'a reader that disagrees'
    done

    # A machine may take a limited time and Clang must name its version.
    cp "$site/step_host.sh" "$own/kept"
    sed 's/--seconds 60/--seconds 1/' "$own/kept" >"$site/step_host.sh"
    refuse condition slow 'reset failed' 'a slow machine'
    fault=slow
    drive object
    [ "$code" = 1 ] || die "$shell object with a slow machine: status $code"
    # Status 142 is the alarm signal.
    grep -q '^reset machine status 142 for ' "$own/stderr" || die "$shell object: $(cat "$own/stderr")"
    checked=$((checked + 1))
    cp "$own/kept" "$site/step_host.sh"
    for case in control variant condition collect; do
        refuse "$case" version 'no compiler version' 'a compiler without a version'
    done

    # An input that changes after the first reader has seen it.
    replaced control.c control 'after compare' 'wrong input control.c' 'a replaced model'
    replaced control.c condition 'after gate' 'wrong input control.c' 'a replaced model'
    replaced fixed.c variant 'after extract' 'wrong input fixed.c' 'a replaced model'
    replaced arm/src/v8_base.sail variant 'after extract' 'wrong input v8_base.sail' 'a replaced source'

    # A reader that does not see an edit, and one that fails on it.
    refuse condition blind 'undetected edit Sail explicit field' 'an unseen edit'
    refuse variant blind 'undetected class mutation changed number' 'an unseen edit'
    refuse condition mute 'reader failure in edit0.reason' 'a definition reader without a reason'
    refuse condition silent 'reader failure in edit0.reason' 'a predicate reader without a reason'
    refuse condition storage 'reader failure in edit0.reason' 'a failing reader'
    refuse variant mute 'reader failure in reason' 'a body reader without a reason'
    refuse variant silent 'reader failure in reason' 'a class reader without a reason'
    refuse variant storage 'reader failure in reason' 'a failing reader'
    refuse variant probes 'missing scripted probes' 'two probes on one line'

    # A refusal is printed once, also when stderr goes to the file that holds
    # it. A program that copies the file into itself meets the size limit.
    if ! PROOF_READERS=$work/tool "$shell" "$own/told.sh" "$site"; then die "$shell: a refusal was not printed once"; fi
    checked=$((checked + 1))

    cp "$site/step_control/reset.json" "$own/kept"
    patched "$site/step_control/reset.json" '.sources["extra.sail"]=.sources["reset.sail"]'
    refuse audit '' 'Sail source inventory' 'an unlisted source'
    cp "$own/kept" "$site/step_control/reset.json"
    echo "$checked refusals and $silent silent programs" >"$own/result"
}

(trial sh) & first=$!
(trial bash) & second=$!
failed=0
wait "$first" || failed=1
wait "$second" || failed=1
[ "$failed" = 0 ] || exit 1
cmp "$work/sh/result" "$work/bash/result"
finished=yes
echo "eight routes, $(cat "$work/sh/result") in two shells"
