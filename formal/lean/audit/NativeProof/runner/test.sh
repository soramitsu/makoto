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

# Both tables come from live Rust methods. Refuse recursive assignment,
# reading an unrelated gate, a new state field or a changed fork sequence.
bash "$here/lowering.sh" worklist_table
bash "$here/lowering.sh" scheduler
lower="$here/../../../../crates/kamotsu/src/native_proof/lower.rs"
for edit in 's/self.changed.push(id);/self.assign(id, value);/' \
            's/match formulas\[id\]/match formulas[a]/' \
            's/self.changed.push(id);/self.other.push(id);/' \
            's/cases.push(other);/cases.push(case);/'; do
    sed "$edit" "$lower" > lower.rs
    reject "$NATIVE_PROOF_AUDIT" worklist 0 0
done

# The slice model must be derived from the operands. Change one comparison
# and require a corresponding change to the disposable Lean definition.
crates="$here/../../../../crates"
native="$crates/kamotsu/src/native_proof"
cp "$native/linear4.rs" "$crates/ukehi/src/term.rs" "$here/VectorSlice.lean" .
cp "$here/runner/constructors.txt" "$here/runner/vector_slice."{txt,tsv} .
sed 's/lt(lo.clone(), hi.clone())/le(lo.clone(), hi.clone())/' \
    "$native/linear4/vector_slice.rs" > vector_slice.rs
reject "$NATIVE_PROOF_AUDIT" vector_slice 0
sed 's/(lo < hi)/(lo ≤ hi)/' "$here/VectorSlice.lean" > VectorSlice.lean
"$NATIVE_PROOF_AUDIT" vector_slice 0
sed 's/lt(lo.clone(), hi.clone())/le(lo.clone(), hi.clone(), int(0))/' \
    "$native/linear4/vector_slice.rs" > vector_slice.rs
reject "$NATIVE_PROOF_AUDIT" vector_slice 0

# A renderer change outside the four choices must also be detected.
cp "$here/ScopedRender.lean" "$here/runner/renderer.txt" "$here/runner/scoped_render.tsv" .
sed 's/self.env.bound.get(\&b.0)/self.env.bound.get(\&b.1)/' "$crates/ukehi/src/render.rs" > render.rs
reject "$NATIVE_PROOF_AUDIT" scoped_render 0

# A writer probe alone cannot reveal a changed digest field or a truncated
# observation table. Exercise the digest constants, encoder and each caller.
base="$here/../../../../crates/makoto-base/src"
cp "$base/canon.rs" "$base/digest.rs" "$here/runner/paths.txt" .
"$NATIVE_PROOF_AUDIT" writer 0 > writer.rs
for edit in 's/b"sha256:"/b"sha257:"/' \
            's/PREFIX.len() + 64/PREFIX.len() + 63/' \
            's/0123456789abcdef/0123456789ABCDEF/' \
            's/\[PREFIX.len()\.\./[0../' \
            's/f\.write_str(self\.render.*$/f.write_str(\&self.to_hex())/' \
            's/s\.serialize_str(self\.render.*$/s.serialize_str(\&self.to_hex())/'; do
    sed "$edit" "$base/digest.rs" > digest.rs
    if cmp -s "$base/digest.rs" digest.rs; then
        echo "Digest writer mutation did not apply: $edit" >&2
        exit 1
    fi
    reject "$NATIVE_PROOF_AUDIT" writer 0
done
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
