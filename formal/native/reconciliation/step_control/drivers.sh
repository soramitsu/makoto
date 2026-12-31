#!/bin/sh
# Run the four drivers on small inputs, then give each of them an input,
# a program or a reader that it must refuse.
# Usage: drivers.sh [READERS]
# READERS holds step_control and proof_archive. All other readers, Clang,
# the machines and Lean are stand-ins, so a successful run here says
# nothing about a proof. The site under test is a private copy whose pins
# name the small inputs. Its time limit is one second for a slow machine.
set -eu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(dirname "$here")
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
finished=
trap 'status=$?; rm -rf "${work:?}"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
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
site=$work/site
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
        jq --arg k "$name" --arg v "$pin" "$2[\$k]=\$v" "$1" >"$work/next"
        mv "$work/next" "$1"
    done <"$work/keys"
}
# repin FILE renames the digest of an edited file in the private drivers.
repin() {
    old=$(digest "$root/$1")
    new=$(digest "$site/$1")
    for file in "$site"/*.sh; do
        sed "s/$old/$new/g" "$file" >"$work/next"
        cp "$work/next" "$file"
    done
}
patched() { jq "$2" "$1" >"$work/next"; mv "$work/next" "$1"; }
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

# The stand-in readers. `S` holds the state of one run and FAULT its fault.
cat >"$work/tool/reader" <<'END'
#!/bin/sh
set -eu
name=${0##*/}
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
    'thumb_trials observations') echo '[]' ;;
    'thumb_trials profile') echo '{"scope":"small"}' ;;
    'thumb_trials width') printf '[1]\nwidth patch\0derived width' ;;
    'thumb_trials bodies') printf 'a32\0a64\0pc' ;;
    'thumb_width manifest') echo '{}' ;;
    'thumb_width sail'|'thumb_width choices') echo '{}' ;;
    'thumb_width emit')
        jq -nc '{differences:{},cases:"-- cases\n",axioms:"-- axioms\n",negative:"-- wrong\n",
            targets:["one"],edits:["one"],distinct:1,summary:{trials:1,states:1}}' ;;
    'thumb_width review') echo '{"one":[]}' ;;
    *) echo "stand-in for $name $1" >&2; exit 3 ;;
esac
END
for name in step_control thumb_predicates dispatch_clauses dispatch_decode top_probes exception_classes \
            wrapper_repair thumb_trials thumb_width; do
    cp "$work/tool/reader" "$work/readers/$name"
done
cp "$real/proof_archive" "$work/readers/"
cat >"$work/tool/clang" <<'END'
#!/bin/sh
set -eu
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
    --version) echo 'Lean (version 4.30.0, small, Release)' ;;
    *Axioms.lean) sed -n "s/^#print axioms \(.*\)/'\1' depends on axioms: [propext]/p" "$last" ;;
    *Bad*|ThumbWrong.lean) printf 'Tactic `rfl` failed\n'; exit 1 ;;
    *) while [ "$1" != -o ]; do shift; done; echo compiled >"$2" ;;
esac
END
printf '#!/bin/sh\n' >"$work/tool/leanchecker"
chmod +x "$work/tool"/* "$work/readers"/*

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

# drive CASE starts one driver on private copies of the inputs.
export SMALL="$work" REAL="$real" PROOF_READERS="$work/readers" PLAN="$root/wrapper_repair/plan.json"
drive() {
    rm -rf "${work:?}/run"
    mkdir "$work/run" "$work/run/state"
    cp -R "$work/arm" "$work/lib" "$work/col" "$work/run/"
    cp "$work/control.c" "$work/fixed.c" "$work/model.o" "$work/run/"
    in=$work/run
    set -- "$1" --lean-bin "$work/tool" --clang "$work/tool/clang" --gmp "$work/gmp" --output "$in/out"
    case $1 in
        control) set -- top_control "$@" --arm "$in/arm" --model "$in/control.c" --native-runtime "$in/lib" ;;
        corrected)
            set -- top_control "$@" --arm "$in/arm" --model "$in/control.c" --native-runtime "$in/lib" --corrected ;;
        trace)
            set -- top_control trace --lean-bin "$work/tool" --output "$in/out" --arm "$in/arm" \
                --model "$in/control.c" --native-trace "$work/native.txt" ;;
        variant)
            set -- top_variant "$@" --arm "$in/arm" --model "$in/fixed.c" --runtime "$in/lib" --reference "$work/ref" ;;
        condition) set -- thumb_condition "$@" --arm "$in/arm" --model "$in/control.c" --runtime "$in/lib" ;;
        object)
            set -- thumb_reset object --output "$in/out" --model "$in/control.c" --runtime "$in/lib" \
                --gmp "$work/gmp" --clang "$work/tool/clang" --object "$in/model.o" ;;
        collect)
            set -- thumb_reset collect --output "$in/out" --model "$in/control.c" --runtime "$in/lib" \
                --gmp "$work/gmp" --clang "$work/tool/clang" --jobs 2 ;;
        audit)
            set -- thumb_reset audit --output "$in/out" --model "$in/control.c" --arm "$in/arm" \
                --collection "$in/col" --lean-bin "$work/tool" ;;
    esac
    driver=$1
    shift 2
    code=0
    S=$in/state VICTIM=${victim:+$in/$victim} FAULT=$fault "$shell" "$site/$driver.sh" "$@" \
        >"$work/stdout" 2>"$work/stderr" || code=$?
}
# refuse CASE FAULT REASON needs status 1 and the last line REASON.
refuse() {
    fault=$2
    drive "$1"
    [ "$code" = 1 ] || die "$shell $1 with $4: status $code instead of a refusal"
    [ "$(tail -n 1 "$work/stderr")" = "$3" ] || die "$shell $1 with $4: wanted $3, got $(cat "$work/stderr")"
    checked=$((checked + 1))
}
# altered FILE CASE... changes a file of the site that the drivers pin.
altered() {
    cp "$site/$1" "$work/kept"
    printf '\n' >>"$site/$1"
    changed=$1
    shift
    for case in "$@"; do refuse "$case" '' "wrong input ${changed##*/}" "a changed $changed"; done
    cp "$work/kept" "$site/$changed"
}

checked=0
for shell in sh bash; do
    victim='' fault=''
    for case in control corrected trace variant condition collect object audit; do
        drive "$case"
        [ "$code" = 0 ] || die "$shell $case: status $code, $(cat "$work/stderr")"
        [ ! -s "$work/stderr" ] || die "$shell $case: diagnostic $(cat "$work/stderr")"
        report=$in/out/report.json
        [ "$case" != collect ] || report=$in/out/collection.json
        [ -s "$report" ] || die "$shell $case: no report"
        if grep -Eq ':[[:space:]]*""' "$report"; then die "$shell $case: empty value in the report"; fi
        if [ -n "${KEEP:-}" ]; then
            mkdir -p "$KEEP/$shell"
            cp -R "$in/out" "$KEEP/$shell/$case"
            cp "$work/stdout" "$KEEP/$shell/$case.stdout"
        fi
    done

    # Every driver checks both shared plans and compares their ABI with the reader.
    altered top_probes/abi.json control variant condition object audit
    altered wrapper_repair/plan.json control variant condition object audit
    altered thumb_trials/plan.json condition object audit
    for case in control variant condition object audit; do
        refuse "$case" agreement 'probe ABI differs' 'a reader that disagrees'
    done

    # A machine may take a limited time and Clang must name its version.
    cp "$site/step_host.sh" "$work/kept"
    sed 's/--seconds 60/--seconds 1/' "$work/kept" >"$site/step_host.sh"
    refuse condition slow 'reset failed' 'a slow machine'
    fault=slow
    drive object
    [ "$code" = 1 ] || die "$shell object with a slow machine: status $code"
    # Status 142 is the alarm signal.
    grep -q '^reset machine status 142 for ' "$work/stderr" || die "$shell object: $(cat "$work/stderr")"
    checked=$((checked + 1))
    cp "$work/kept" "$site/step_host.sh"
    for case in control variant condition collect; do
        refuse "$case" version 'no compiler version' 'a silent compiler'
    done

    # An input that changes after the first reader has seen it.
    victim=control.c
    refuse control 'after compare' 'wrong input control.c' 'a replaced model'
    refuse condition 'after gate' 'wrong input control.c' 'a replaced model'
    victim=fixed.c
    refuse variant 'after extract' 'wrong input fixed.c' 'a replaced model'
    victim=arm/src/v8_base.sail
    refuse variant 'after extract' 'wrong input v8_base.sail' 'a replaced source'
    victim=''

    # A reader that does not see an edit, and one that fails on it.
    refuse condition blind 'undetected edit Sail explicit field' 'an unseen edit'
    refuse variant blind 'undetected class mutation changed number' 'an unseen edit'
    refuse condition mute 'refusal without a reason' 'a silent definition reader'
    refuse condition silent 'reader failure in edit0.reason' 'a silent predicate reader'
    refuse condition storage 'reader failure in edit0.reason' 'a failing reader'
    refuse variant mute 'refusal without a reason' 'a silent body reader'
    refuse variant silent 'reader failure in reason' 'a silent class reader'
    refuse variant storage 'reader failure in reason' 'a failing reader'
    refuse variant probes 'missing scripted probes' 'two probes on one line'

    cp "$site/step_control/reset.json" "$work/kept"
    patched "$site/step_control/reset.json" '.sources["extra.sail"]=.sources["reset.sail"]'
    refuse audit '' 'Sail source inventory' 'an unlisted source'
    cp "$work/kept" "$site/step_control/reset.json"
done
finished=yes
echo "eight routes and $((checked / 2)) refusals in two shells"
