#!/usr/bin/env bash
# Exercise the host protocol and all source generators on disposable data.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/runner/build.sh"
cd "$tmp"
export MAKOTO_AUDIT_JOBS=2
group="$here/check_group.sh"
reject() {
    if "$@" > rejected.out 2> rejected.err; then
        cat rejected.out rejected.err >&2
        echo "Unexpected success: $*" >&2
        exit 1
    fi
}

# Quotes, empty words, escaped whitespace and literal shell punctuation.
cat > args.sh <<'ARGS'
set -eu
[[ $# = 5 && $1 = "two words" && -z $2 && $3 = '$HOME' && $4 = '*' && $5 = 'a b' ]] || exit 1
! read -r unexpected
ARGS
bash "$group" > good.log <<'COMMANDS'
# ignored
bash args.sh 'two words' "" '$HOME' * a\ b
true
COMMANDS
[[ $(sed -n '2p' good.log) = 'Checking true' ]] || exit 1
grep -qx 'Passed 2 audit commands.' good.log
reject bash "$group" </dev/null
MAKOTO_AUDIT_JOBS=0 reject bash "$group" <<< 'true'
reject bash "$group" <<'COMMANDS'
false
echo 'invalid
true
COMMANDS
grep -qx 'Passed true' rejected.out
printf "Failed checks:\nfalse\necho 'invalid\n" > expected
cmp expected rejected.err

# Check ordering across the two subprocesses in a worker. No local consumer
# can start if its import failed standalone replay.
audit="$tmp/lean/audit/NativeProof"
mkdir -p "$audit/runner" "$tmp/tools"
cp "$here/check_modules.sh" "$audit/"
cp "$here/runner/build.sh" "$here/runner/dispatch.sh" "$audit/runner/"
cat > tools/lean <<'LEAN'
#!/usr/bin/env bash
set -eu
[[ $1 = -DwarningAsError=true && $2 = -o ]] || exit 1
if [[ $4 = */Consumer.lean ]]; then
    [[ -f replayed ]] || exit 1
fi
touch "$3"
LEAN
cat > tools/leanchecker <<'CHECK'
#!/usr/bin/env bash
set -eu
[[ -f .lake/build/lib/lean/audit/NativeProof/${1##*.}.olean ]] || exit 1
if [[ $1 = audit.NativeProof.Provider ]]; then
    [[ -z ${FAIL_REPLAY:-} ]] || exit 1
    touch replayed
fi
CHECK
chmod +x tools/lean tools/leanchecker
export PATH="$tmp/tools:$PATH"
modules="$audit/check_modules.sh"
echo 'import audit.NativeProof.Provider' > "$audit/Consumer.lean"
reject bash "$modules"
grep -q 'missing module' rejected.err
echo 'import audit.NativeProof.Consumer' > "$audit/Provider.lean"
reject bash "$modules"
grep -q 'Cycle' rejected.err
echo 'import Lean' > "$audit/Provider.lean"
reject env FAIL_REPLAY=1 bash "$modules"
if grep -q '^Checking audit.NativeProof.Consumer' rejected.out; then exit 1; fi
echo 'import Lean audit.NativeProof.Provider' >> "$audit/Consumer.lean"
bash "$modules" > modules.log
grep -qx 'Compiled and independently checked 2 NativeProof modules.' modules.log

bash "$here/splice_selection.sh" --mutations
bash "$here/direct_constructor_refusal.sh" --mutations
bash "$here/canonical_strings.sh" --mutations
bash "$here/lowering.sh" vector_slice --mutations
bash "$here/lowering.sh" field_slice --mutations
bash "$here/lowering.sh" intern_cases --mutations
bash "$here/lowering.sh" scoped_render

# Both tables come from the live expansion. Refuse a recursive assignment,
# reading an unrelated gate, another queue or a changed sequence of a split.
bash "$here/lowering.sh" worklist_table
bash "$here/lowering.sh" scheduler
expand="$here/../../../../toolchain/nativeproof/np_expand.mkt"
for edit in 's/push(&mut c.changed,id);/let _again = assign(\&mut c,id,value);/' \
            's/let k = f.list\[at\];/let k = f.list[f.list[at+1] as usize];/' \
            's/push(&mut c.changed,id);/push(\&mut c.rows,id);/' \
            's/            save(&c,&mut stack);/            c.known[a as usize] = first; save(\&c,\&mut stack);/'; do
    sed "$edit" "$expand" > np_expand.mkt
    if cmp -s "$expand" np_expand.mkt; then echo "The change $edit has no effect" >&2; exit 1; fi
    # Only the digests refuse the copy, since the tables have valid shapes.
    for file in base neg iff fork; do
        { for i in {1..30}; do echo '[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]'; done
          echo '[0, 0, 0, 0, 0, 0]'; } > "$file"
    done
    reject "$NATIVE_PROOF_AUDIT" worklist 0 0
done
cp "$expand" np_expand.mkt
"$NATIVE_PROOF_AUDIT" worklist 0 0 > /dev/null

# The slice model must be derived from the operands. Change one comparison
# and require a corresponding change to the disposable Lean definition.
toolchain="$here/../../../../toolchain"
native="$toolchain/nativeproof"
cp "$native/"np_{goal,prep,term,num}.mkt "$toolchain/obligations/ob_term.mkt" .
cp "$here/VectorSlice.lean" "$here/runner/"{reviewed,vector_slice}.tsv .
sed 's/(< $1 $2)/(<= $1 $2)/' "$native/np_windows.mkt" > np_windows.mkt
reject "$NATIVE_PROOF_AUDIT" vector_slice 0
sed 's/(lo < hi)/(lo ≤ hi)/' "$here/VectorSlice.lean" > VectorSlice.lean
"$NATIVE_PROOF_AUDIT" vector_slice 0
sed 's/(< $1 $2)/(<= $1 $2 $0)/' "$native/np_windows.mkt" > np_windows.mkt
reject "$NATIVE_PROOF_AUDIT" vector_slice 0
# A constructor behind the rule is part of the reviewed text.
cp "$native/np_windows.mkt" "$here/VectorSlice.lean" .
"$NATIVE_PROOF_AUDIT" vector_slice 0
sed 's/assert parts.len() == 3; return mk(INFIX/return mk(INFIX/' \
    "$toolchain/obligations/ob_term.mkt" > ob_term.mkt
reject "$NATIVE_PROOF_AUDIT" vector_slice 0

# A renderer change outside the four choices must also be detected.
cp "$here/ScopedRender.lean" "$toolchain/obligations/"ob_{term,world,render}.mkt .
"$NATIVE_PROOF_AUDIT" scoped_render 0 > /dev/null
sed 's/if e.ids\[i\] == id {/if e.ids[i] <= id {/' "$toolchain/obligations/ob_render.mkt" > ob_render.mkt
reject "$NATIVE_PROOF_AUDIT" scoped_render 0

# A truncated observation of the string writer is no table.
printf '0 5c7530303030\ncount 1112064\n' > observed
reject "$NATIVE_PROOF_AUDIT" table

cat > inventory <<'DOC'
[ { "claim": ["True"], "premises": [["Hole"],["True"]], "supportedPremises": [false,true] } ]
DOC
"$NATIVE_PROOF_AUDIT" inventory > rows
printf '%s\n' '[true,["True"]]' '[false,["Hole"]]' '[true,["True"]]' > expected
cmp expected rows
for flags in '[]' '[true,false]' '[1]'; do
    printf '[{"claim":[],"premises":[[]],"supportedPremises":%s}]\n' "$flags" > inventory
    reject "$NATIVE_PROOF_AUDIT" inventory
done
echo "Checked audit scheduling, source mutations and premise framing."
