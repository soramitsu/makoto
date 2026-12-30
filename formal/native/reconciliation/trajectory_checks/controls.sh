#!/bin/sh
# Sourced by trajectory.sh in its private directory. Record the real
# command failures in stimulus order for the independent verdict checker.
: "${work:?}" "${check:?}" "${here:?}" "${carry:?}" "${dispatch:?}"
record() {
    if "$@" >"$work/unexpected" 2>"$work/rejection"; then
        echo "unexpected success in $1" >&2
        exit 1
    fi
    test ! -s "$work/unexpected"
    tr '\n' ' ' <"$work/rejection" >>"$work/replies"
    printf '\n' >>"$work/replies"
}

blank() {
    dd if=/dev/zero of="$1" bs=1 count=0 seek="$2" 2>/dev/null
}

zero=b09c14f821428bea62451990826995a5891bdec328045fa9a559bf55a6c025a4
"$check" sizes >"$work/sizes"
n=0
while read -r size; do
    mkdir "$work/$n"
    blank "$work/$n/out" "$size"
    n=$((n+1))
done <"$work/sizes"
checkpoints "$zero" "$work" >"$work/states"
"$check" plan >"$work/controls"
# The five file types enter through the production driver. A launch
# before authentication would leave a marker even if the command failed.
cat >"$work/lean" <<'EOF'
#!/bin/sh
: >"$0.called"
exit 1
EOF
chmod +x "$work/lean"
data=$work/data
: >"$work/replies"
: >"$work/generators"
while read -r operation value edit; do
    case $operation in
        input)
            "$check" input "$value" >"$data"
            record "$check" bundle "$data" ;;
        checkpoint)
            path=$work/$value/out
            size=$(wc -c <"$path")
            if test "$edit" = short; then
                blank "$path" "$((size-1))"
            else
                printf X | dd of="$path" bs=1 seek="$edit" conv=notrunc 2>/dev/null
            fi
            record checkpoints "$zero" "$work"
            blank "$path" "$((size))" ;;
        blocks|pages|joins)
            printf '%s\n' "$operation" >>"$work/generators" ;;
        *)
            rm -f "$data"
            case $operation in
                regular) printf '{}' >"$data" ;;
                large) blank "$data" 201326593 ;;
                link) ln -s "$here/trajectory.sh" "$data" ;;
                fifo) mkfifo "$data" ;;
                directory) mkdir "$data" ;;
                *) exit 1 ;;
            esac
            export TRAJECTORY_CHECKS="$check"
            record sh "$here/trajectory.sh" --bundle "$data" --lean-bin "$work"
            test ! -e "$work/lean.called" ;;
    esac
done <"$work/controls"

"$carry" handlers "$here" >"$work/handlers"
mkdir "$work/changed"
cp "$here"/Sail*.lean "$work/changed/"
printf 'def unused := 1\n' >"$work/changed/SailDirect.lean"
record "$carry" handlers "$work/changed"
printf '{"SailDirect":""}' >"$work/duplicate"
record "$check" extend "$work/duplicate" "$work/handlers"
printf '{}' >"$work/empty"
record "$check" verify direct "$work/empty"
: >"$work/blank"
record "$check" request "$work/blank"
blank "$work/zeros" 50542768
record "$check" request "$work/zeros"
record "$check" stream "$work/blank"
printf '%s' '{"TrajectoryLoaded":"import Unchecked\n"}' >"$work/open"
record closure TrajectoryLoaded "$work/open" "$work/reachable"
printf '{"TrajectoryLoaded":"no axioms"}' >"$work/none"
record "$check" verify base "$work/none"
while read -r group; do
    printf 'M\nimport Std\n' >"$work/$group"
    record "$check" proposals "$work/$group"
done <"$work/generators"
"$check" observed "$work/replies" "$work/handlers" "$work/states"

if test -n "${LEAN_BIN:-}"; then
    lean_bin=$(CDPATH='' cd -- "$LEAN_BIN" && pwd)
    "$check" broken "$here/TrajectoryRefl.lean" >"$work/Broken.lean"
    code=0
    (cd "$work" && LEAN_PATH=$work LEAN_NUM_THREADS=1 "$lean_bin/lean" -j1 Broken.lean) \
        >"$work/broken.log" 2>&1 || code=$?
    "$check" rejection "$code" "$work/broken.log"
fi
if test -n "${MAKOTO_TEST_TRAJECTORY:-}"; then
    "$check" bundle "$MAKOTO_TEST_TRAJECTORY" >"$work/raw"
    extend
    "$check" local "$here" >"$work/local"
    closure TrajectoryLoaded "$work/raw" "$work/names"
    "$check" archive "$work/raw" "$work/names" "$work/files" "$work/local" >"$work/offsets"
    : >"$work/replies"
    while read -r pos; do
        "$check" mutate "$work/raw" "$pos" >"$work/edit"
        record "$check" bundle "$work/edit"
    done <"$work/offsets"
    "$check" markers "$work/replies"
fi
