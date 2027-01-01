#!/bin/sh
# Apply the same native source checker to negative controls and all authored
# inputs. Use a NUL-delimited inventory so file names are never shell syntax.
set -eu
tests=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
. "$tests/build.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/lean-tokens.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
case $# in
    0)
        build_driver tokens
        driver="$work/tokens/target/debug/lean_tokens" ;;
    1)
        driver=$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")
        test -x "$driver" ;;
    *) echo "Usage: sh check_tokens.sh [LEAN_TOKENS]" >&2; exit 2 ;;
esac
check() {
    "$driver" "$tests/tokens/words.txt" "$tests/tokens/signatures.txt" "$@"
}
reject() {
    if check "$1" "$2" > "$work/log" 2>&1; then
        echo "Token policy accepted a negative control for $1" >&2
        cat "$2" >&2
        exit 1
    fi
    if ! grep -Eq 'forbidden token|expected all bodyless host observations' "$work/log"; then
        cat "$work/log" >&2
        exit 1
    fi
    if [ "$#" -eq 3 ] && [ "$(wc -l < "$work/log")" -ne "$3" ]; then
        cat "$work/log" >&2
        exit 1
    fi
}
sample() {
    printf '%s\n' "$@" | sed 's/k_//g' > "$work/sample"
}
p="$work/sample"
audit=audit/NativeProof
host=$audit/fixture.py
sample 'theorem unfinished : False := k_sorry'
for file in Makoto/Fixture.lean "$audit/Generated.lean" tests/Fixture.lean.in; do reject "$file" "$p" 1; done
printf 'safe\r\nk_sorry\rk_axiom\r' | sed 's/k_//g' > "$p"
reject tests/Fixture.lean "$p" 2
grep -Fq 'Fixture.lean:2:' "$work/log"
grep -Fq 'Fixture.lean:3:' "$work/log"
sample 'k_sorry k_axiom k_native_decide k_bv_decide k_unsafe k_partial k_implemented_by k_extern k_opaque'
reject tests/Fixture.lean "$p" 9
sample 'αk_sorry k_axiom９ 𐐀k_partial k_unsafe_name'
check tests/Fixture.lean "$p"
sample '∀k_axiom → k_sorry∧'
reject tests/Fixture.lean "$p" 2
args='args = ["rustc", "--k_extern", artifact]'
sample "$args"
check "$host" "$p"
reject "$audit/subdir/fixture.py" "$p" 1
sample "$args" 'lean = """' 'theorem unfinished : False := k_sorry' '"""'
reject "$host" "$p" 1
sample '# "--k_extern"' 'lean = """' '"--k_extern"' '"""' 'f"--k_extern"'
reject "$host" "$p" 3
sample 'lean = """' 'k_opaque hidden : Nat := 0' '"""'
reject audit/S1/observers/s1_build.mkt "$p" 1
sample 'lean = "k_opaque" + " hidden : Nat := 0"'
reject audit/S1/observers/s1_build.mkt "$p" 1
sample 'k_partial fn another(x: u32) -> u32'
reject audit/S1/DataErasedSafety.mkt "$p" 1
sample 'k_partial fn retry(x: u32) -> u32'
reject audit/S1/DataErasedSafety.lean "$p" 1
while IFS='|' read -r path reviewed; do
    sample "    $reviewed"
    check "$path" "$p"
    reject "$audit/other.rs" "$p" 1
    sample "changed $reviewed"
    reject "$path" "$p" 1
    sample "    $reviewed // theorem unfinished : False := k_sorry"
    reject "$path" "$p"
done <<'END'
audit/S1/DataErasedSafety.mkt|k_partial fn retry(x: u32) -> u32
audit/S1/observers/goals.mkt|else if kind == ob_items::AXIOM_ITEM { cat(&mut out,b"\"k_axiom\""); }
audit/S1/observers/s1_build.mkt|if diverges { put(&mut out,b" k_partial"); }
audit/S1/observers/s1_vm.mkt|say(&mut out,b"],\"name\":{\"module\":\"main\",\"name\":\"root\"},\"params\":[{\"local\":0,\"mode\":\"RefMut\"}],\"k_partial\":true,\"public\":false,\"requires\":[],\"ret\":\"Bool\",\"span\":%s,\"test\":false}",0);
audit/S1/observers/programs.txt|(fn main::forever () i32 pub k_partial (mut i i32) (temp t i32)
audit/S1/observers/programs.txt|(fn main::spin ((n i32)) i32 pub k_partial (ensures (== (lift result) 3)) (temp x i32)
audit/S1/observers/programs.txt|(fn main::never () i32 pub k_partial (temp x i32) (temp c bool)
audit/S1/observers/programs.txt|(fn main::other () () pub k_partial (do (return)))
audit/S1/render/test.sh|'.cases[0].info.goals[2].statement="1 = 1; k_sorry"' \
audit/NativeProof/production/countdown_rules.mkt.in|let head = cst(b"core-k_opaque",&mut w.t);
audit/NativeProof/production/ledger_walk.mkt.in|b"k_axiom audit::unused: requires [] ensures []",
audit/NativeProof/assumption_cases/program.mkt.in|k_axiom premise(n: int) ensures n == n;
audit/NativeProof/assumption_cases/linked.json|"pub k_axiom premise(n: int) ensures n == n;\nfn main() { /* 試験 assume false; */ let assumed = true; assume assumed; assume assumed; }\n"
END

fixture=audit/NativeProof/selected_sources/fixture/manifest.json
(
    cd "$tests/.."
    printf '%s  %s\n' 92fc2c1f94289d01cdb8793fa0d504b59ed001dc7431fcad416da5a7ac821ec2 "$fixture" | shasum -a 256 -c - >/dev/null
)
check "$fixture" "$tests/../$fixture"
reject "$audit/other.json" "$tests/../$fixture" 1
printf ' ' > "$p"
cat "$tests/../$fixture" >> "$p"
reject "$fixture" "$p" 1

v2=Makoto/V2.lean
valid="$work/valid"
{
    printf 'namespace Makoto.V2\nend Makoto.V2\n'
    sed 's/^k_//' "$tests/tokens/signatures.txt" | while IFS= read -r signature; do
        printf '\n%s\n' "$signature"
    done
} > "$valid"
check "$v2" "$valid"
reject Makoto/Other.lean "$valid" 9
for line in 4 6 8 10 12 14 16 18 20; do
    sed "${line}d" "$valid" > "$p"
    reject "$v2" "$p"
    awk -v n="$line" '{print} NR==n {print "  := default"}' "$valid" > "$p"
    reject "$v2" "$p"
    sed "${line}s/List Int/List Nat/" "$valid" > "$p"
    reject "$v2" "$p"
done
first=$(sed -n '4p' "$valid")
second=$(sed -n '6p' "$valid")
for edit in 's/Env.lookup/Env.read/' 's/→ Int$/→ Prop/' "4s|.*|$second|" '6s/^/-- /'; do
    sed "$edit" "$valid" > "$p"
    reject "$v2" "$p"
done
awk '{print} NR==4 {print "  := fun _ _ => 0"}' "$valid" > "$p"
reject "$v2" "$p"
for extra in '  := fun _ => []' "$second"; do
    cat "$valid" > "$p"
    echo "$extra" >> "$p"
    reject "$v2" "$p"
done
awk -v sig="$second" 'NR==4 {print "/-- " sig " -/"} {print}' "$valid" > "$p"
reject "$v2" "$p"
printf 'def text := "%s"\n' "$first" > "$p"
cat "$valid" >> "$p"
reject "$v2" "$p"

cd "$(dirname "$tests")"
find . -type d \( -name .lake -o -name __pycache__ \) -prune -o \( -type f -o -type l \) -print0 > "$work/inputs"
check scan "$work/inputs"
echo 'Source token check passed'
