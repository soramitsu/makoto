#!/usr/bin/env bash
# Compile the probes and replay Lean. The native driver reads the actual
# emitted C, generates each plan and calculates the expected scalar stores.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
formal=$(dirname "$here")
work=$(mktemp -d)
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT

usage() { echo 'usage: parallel_shift_guards.sh [--makotoc FILE]'; }
if [[ $# == 2 && $1 == --makotoc ]]; then
    tool=$(cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
elif [[ $# == 0 ]]; then
    (cd "$formal/../.." && cargo build --locked --offline -p makotoc --message-format=json) > "$work/build.json"
    tool=$(jq -er 'select(.target.name == "makotoc" and .executable != null) | .executable' "$work/build.json")
elif [[ $# == 1 && $1 == --help ]]; then
    usage; exit 0
else
    usage >&2; exit 2
fi
[[ -x $tool ]] || { echo "missing compiler: $tool" >&2; exit 1; }
mkdir "$work/audit" "$work/driver"
cp -R "$here/shift/src" "$here/shift/Kamotsu.toml" "$work/driver/"
"${KAMOTSU:-kamotsu}" --package "$work/driver" build >&2
driver=$work/driver/target/debug/shift_audit
cp "$here/ParallelShiftGuards.lean" "$work/audit/"
cases=$work/audit/ShiftCases.lean
printf '%s\n' 'import audit.ParallelShiftGuards' 'open Makoto.ParallelShiftGuard' > "$cases"

emit() {
    mkdir -p "$folder/src"
    cat > "$folder/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
TOML
    cat > "$folder/src/main.mkt" <<MKT
fn transform(out: &mut [u$width], input: &[u$width], first: u32, second: u32)
    requires out.len() == input.len()
    requires first < $width && second < $width
{
    let mut i: usize = 0;
    while i < out.len()
        invariant i <= out.len()
        decreases out.len() - i
    {
        out[i] = ((input[i] >> first) <<% second) >> first;
        i += 1;
    }
}
fn main() {}
MKT
    (cd "$folder" && ELAN_HOME="$folder/no-elan" KAMOTSU_EVIDENCE_CACHE=off "$tool" emit-c) > "$folder/production.c"
}

build() {
    "$driver" plan "$width" "$1" > "$folder/plan"
    { read -r fn; read -r plan; } < "$folder/plan"
    {
        echo '#define main generated_main'
        cat "$1"
        cat <<C

#undef main
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint${width}_t word = (uint${width}_t)strtoull(argv[1], NULL, 10), result = 0;
    mk_slice_uint${width}_t input = {&word, 1}, out = {&result, 1};
    $fn(&out, &input, (uint32_t)strtoul(argv[2], NULL, 10), (uint32_t)strtoul(argv[3], NULL, 10));
    printf("%llu\\n", (unsigned long long)result);
    return 0;
}
C
    } > "$folder/shift.c"
    cc -std=c11 -O2 "$folder/shift.c" -o "$folder/shift"
}

sample() {
    local actual status=0 expected
    expected=$("$driver" sample "$width" "$1" "$2" "$3")
    actual=$("$folder/shift" "$1" "$2" "$3" 2>"$folder/stderr") || status=$?
    if [[ ${4:-} == mutant ]]; then
        [[ $status == 0 && $actual != "$expected" ]] && return 0
    elif [[ $expected == fault ]]; then
        [[ $status == 104 ]] && return 0
    elif [[ $status == 0 && $actual == "$expected" ]]; then
        return 0
    fi
    echo "unexpected C outcome at width $width for $* (status $status, output $actual)" >&2
    exit 1
}

counterexample() {
    "$driver" mutate "$1" "$folder/production.c" > "$folder/control.c"
    build "$folder/control.c"
    cat >> "$cases" <<LEAN
def $2 : Plan := $plan
example : run $2 ($3 : BitVec 16) $4 $5 ≠ source ($3 : BitVec 16) $4 $5 := by decide +kernel
LEAN
    sample "$3" "$4" "$5" mutant
}

for exponent in 3 4 5 6; do
    width=$((1 << exponent))
    folder=$work/$width
    emit
    build "$folder/production.c"
    cat >> "$cases" <<LEAN
def plan$width : Plan := $plan
theorem agrees$width (x : BitVec $width) (a b : BitVec 32) : run plan$width x a b = source x a b := emitted_agrees _ $exponent (by decide) rfl x a b
LEAN
    if [[ $width == 64 ]]; then max=18446744073709551615; else max=$(((1 << width) - 1)); fi
    sample 1 0 0
    sample 1 0 "$((width - 1))"
    sample "$max" "$((width - 1))" 0
    sample "$max" 2 3
    sample 1 "$width" 0
    sample 1 0 "$width"
    sample 1 0 4294967295
    if [[ $width == 16 ]]; then
        for edit in 1 2 3 4; do
            "$driver" mutate "$edit" "$folder/production.c" > "$folder/control.c"
            status=0
            "$driver" plan "$width" "$folder/control.c" > /dev/null 2>"$folder/message" || status=$?
            if [[ $status != 1 ]] || ! grep -q 'changed emitted C' "$folder/message"; then
                echo "caller control $edit did not reject as expected" >&2; exit 1;
            fi
        done
        counterexample 5 missingBound 1 0 16
        counterexample 6 swappedArgs 49 1 3
        counterexample 7 wrongMask 1 0 8
    fi
done

lean=$(cd "$formal" && lake env which lean)
checker=$(cd "$formal" && lake env which leanchecker)
(
    cd "$work"
    export LEAN_PATH=$work
    PATH="$(dirname "$lean"):$PATH"
    export PATH
    for unit in ParallelShiftGuards ShiftCases; do
        "$lean" -DwarningAsError=true -o "audit/$unit.olean" "audit/$unit.lean"
        "$checker" "audit.$unit"
    done
)
echo 'Shift guards agree at 8, 16, 32 and 64 bits. Rejected four caller changes. Lean and compiled C distinguished all three shift mutations.'
