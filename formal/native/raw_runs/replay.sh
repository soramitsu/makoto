#!/bin/sh
# Compile the actual modules and replay their assumption audit. Reuse of
# checked parent objects is explicit and restricted to matching sources.
set -eu
kind=$1 source=$2 assets=$3 work=$4 jobs=$5 checked=$6
cd "$work/lean"
s1=$source/formal/lean/audit/S1
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
lean_run() { lean -j1 -s131072 -M6800 -DwarningAsError=true "$@"; }
compile() {
    name=$1
    file=$name
    case "$name" in
        Makoto.Prelude|Makoto.V2)
            mkdir -p Makoto
            file=Makoto/${name#Makoto.}
            src=$source/formal/lean/$file.lean;;
        CoreJson) src=$source/formal/lean/audit/NativeProof/CoreJson.lean;;
        CoreBytes) src=$source/formal/native/windows/CoreBytes.lean;;
        *) src=$s1/$name.lean;;
    esac
    cp "$src" "$file.lean"
    if [ -n "$checked" ] && [ "$name" = "${name#Data}" ]; then
        cmp "$src" "$checked/$name.lean"
        test -f "$checked/$name.olean"
        ln -s "$checked/$name.olean" "$file.olean"
        return
    fi
    echo "Checking $name"
    if ! lean_run -o "$file.olean" "$file.lean" >"$name.log" 2>&1 ||
       ! leanchecker "$name" >>"$name.log" 2>&1; then
        tail -c 3500 "$name.log" >&2
        return 1
    fi
    cmp "$file.lean" "$src"
}
compile_group() {
    pids=
    failed=0
    pending=0
    for name in "$@"; do
        compile "$name" </dev/null &
        pids="$pids $!"
        pending=$((pending + 1))
        if [ "$pending" -ge "$jobs" ]; then
            for pid in $pids; do wait "$pid" || failed=1; done
            test "$failed" = 0
            pending=0
            pids=
        fi
    done
    for pid in $pids; do wait "$pid" || failed=1; done
    test "$failed" = 0
}
case "$kind" in
    goals) vm=DataGoalVM.lean;;
    values) vm=DataCallVM.lean;;
    loans|slices|vectors) vm=DataLoanVM.lean;;
    *) vm=;;
esac
if [ -n "$vm" ] || [ "$kind" = draw ] || [ "$kind" = files ]; then
    set -f
    while read -r layer; do
        # Dependencies are grouped by build order in the trusted plan.
        # shellcheck disable=SC2086
        compile_group $layer </dev/null
    done <"$assets/$kind.plan"
    lean_run --stdin <"$assets/$kind.lean.in" >audit.log 2>&1 ||
        { tail -c 3500 audit.log >&2; exit 1; }
    cat audit.log
    if [ -z "$vm" ]; then exit 0; fi
    cp "$s1/$vm" .
    ulimit -s "$(ulimit -H -s)"
    lean -j1 -s131072 -M6800 --run "$vm" "$work/generated" >"$kind.log" 2>&1 ||
        { tail -c 3500 "$kind.log" >&2; exit 1; }
    exit 0
fi
compile_group CoreJson SchemaSyntax
compile_group CoreBytes RawControl
compile_group Schema RawOwnership
if [ "$kind" = full ] || [ "$kind" = static ]; then compile_group RawStep DataTree
else compile_group RawStep RawVisibility; fi
for module in RawSimulation RawProgress RawRun RawPackage; do compile "$module"; done
if [ "$kind" = full ] || [ "$kind" = static ]; then
    for module in DataStore DataOps DataBalance DataConserve DataRun DataSuffix DataBridge DataInvariant DataRelations; do
        compile "$module"
    done
    compile_group DataFullNumber DataFullDrive
    compile_group DataFullArith DataFullStore
    compile_group DataFullWords DataFullOps
    compile_group DataFullRule DataFullConserve
    compile_group DataFullRun DataFullFaults
    compile_group DataFullAgree DataFullInstance
    compile_group DataFullRange DataFullSwitch
    if [ "$kind" = static ]; then
        for module in DataStaticType DataStaticPlace DataStaticCheck DataStaticEdit DataStaticModel \
                      DataStaticOps DataStaticStep DataStaticFlow DataStaticRun DataStaticInstance; do
            compile "$module"
        done
    fi
elif [ "$kind" = data ]; then
    for module in DataTree DataStore DataOps DataBalance DataConserve DataRun DataSuffix DataBridge; do
        compile "$module"
    done
fi
lean_run --stdin <"$assets/$kind.lean.in" >audit.log 2>&1 || { tail -c 3500 audit.log >&2; exit 1; }
cat audit.log
# The comparisons read a Core file as one list of bytes.
ulimit -s "$(ulimit -H -s)"
if [ "$kind" = static ]; then
    cp "$s1/DataStaticVM.lean" .
    for batch in earlier generated changed/SpelledPaths; do
        lean_run --run DataStaticVM.lean "$work/$batch" >"${batch##*/}.log" 2>&1 ||
            { tail -c 3500 "${batch##*/}.log" >&2; exit 1; }
    done
    exit 0
fi
if [ "$kind" = full ]; then
    cp "$s1/DataFullVM.lean" .
    lean_run --run DataFullVM.lean "$work/actual" >full.log 2>&1 || { tail -c 3500 full.log >&2; exit 1; }
    cat full.log
    exit 0
fi
cp "$s1/RawVM.lean" .
lean_run --run RawVM.lean "$work/observed" >control.log 2>&1 || { tail -c 3500 control.log >&2; exit 1; }
if [ "$kind" = data ]; then
    cp "$s1/DataVM.lean" .
    lean_run --run DataVM.lean "$work/actual" >data.log 2>&1 || { tail -c 3500 data.log >&2; exit 1; }
fi
cat "$kind.log"
