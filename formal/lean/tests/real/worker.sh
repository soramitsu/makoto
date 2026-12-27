#!/bin/sh
# Invoked by run.sh, first for packages and then for individual goals.
set -eu
program=$1
module=$2
scratch="$work/$program"
pkg="$scratch/MakotoPkg"
export LEAN_PATH="$scratch:$LEAN_PATH"
clean() {
    timeout 900 lean -j1 "$@" > "$log" 2>&1 && ! grep -q '[^[:space:]]' "$log"
}
compile() {
    clean $fixed --root "$scratch" -o "$pkg/$1.olean" "$pkg/$1.lean"
}
failure() {
    echo "$program: $1" >&2
    cat "$log" >&2
    exit 1
}
check_evidence() {
    [ "$audit" -eq 1 ] || return 0
    source="$scratch/Audit_$module.lean"
    sed "s/TEST_MODULE/$module/g;s/BASE_MODULE/MakotoPkg.Goals/g" "$tests/audit.lean.in" > "$source"
    timeout 900 lean -j1 -DwarningAsError=true "$source" >> "$log" 2>&1 && ! grep -q error "$log"
}
log="$scratch/$module.log"
case $module in
    0|1)
        cp "$golden/$program/Defs.lean" "$golden/$program/Goals.lean" "$pkg/"
        if [ "$module" = 1 ]; then
            if compile Defs || ! grep -Fq "makoto_decreasing could not establish a raw source decrease" "$log"; then
                failure "expected Lean to reject Defs with the makoto_decreasing diagnostic"
            fi
            if grep -Fq 'MakotoPkg.m_' "$pkg/Goals.lean"; then
                failure 'goals refer to rejected definitions'
            fi
            echo '   Defs rejected by makoto_decreasing (expected); goals elaborated against the empty Defs module' > "$scratch/note"
            "$producer" 1 0 > "$pkg/Defs.lean"
        fi
        compile Defs || failure 'Defs did not elaborate cleanly'
        compile Goals || failure 'Goals did not elaborate cleanly'
        exit 0
        ;;
    Refute)
        clean --root "$scratch" -o "$scratch/Refute.olean" "$scratch/Refute.lean" || failure 'refutation failed'
        check_evidence || failure 'refutation audit failed'
        exit 0
        ;;
    Auto_G*) script="$work/auto" ;;
    Script_G*) script="$scratch/${module#Script_G}.proof" ;;
    *) exit 2 ;;
esac
"$producer" 2 "${module#*_G}" "$script" > "$scratch/$module.lean"
result=error
if /usr/bin/time -p -o "$log.time" timeout 900 lean -j1 --root "$scratch" \
        -o "$scratch/$module.olean" "$scratch/$module.lean" > "$log" 2>&1; then
    if ! grep -q '[^[:space:]]' "$log" && check_evidence; then result=closed; fi
elif grep -Fq -e 'ukehi_auto left open goal' -e 'ukehi_auto exhausted its search budget' "$log"; then
    result=open
fi
awk -v result="$result" '$1=="real" {printf "%s %.1f\n",result,$2}' "$log.time" > "$scratch/$module.result"
