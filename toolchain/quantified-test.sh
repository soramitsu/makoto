#!/bin/sh
# Check the quantified elaborator on freshly rendered statement shapes.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quantified.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main.mkt" <<'MKT'
mod quantified;
mod claim;
mod logic;
mod reduce;
mod statement;
mod variant;
mod witness;
mod bundle;
mod digest;
mod files;
use quantified::prove_quantified;
use files::argument;
use files::read_file;

fn main() -> u8 uses fs, alloc, env {
    let mut source: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut defs: Vec<u8> = vec_new();
    if !argument(1, &mut source) || !argument(2, &mut file) || !read_file(&file, &mut defs) { return 2; }
    if prove_quantified(&source, &defs) { return 0; }
    return 1;
}
MKT
set -- quantified claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$tmp/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$tmp/"; fi
done
sh "$here/input.sh" "$tmp" "$@" > "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/out.c" -o "$tmp/check"
check() {
    rc=0
    "$tmp/check" "$3" "$tmp/defs" || rc=$?
    if [ "$rc" != "$2" ]; then
        echo "Unexpected quantified check result $rc for $1" >&2
        exit 1
    fi
}
model() {
    cat > "$tmp/defs" <<EOF
import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_probe.sf_positive (x0_n : Int) : Prop :=
  $1

def m_probe.sf_all (x0_t : List Int) : Prop :=
  ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_t))) → (MakotoPkg.m_probe.sf_positive (Makoto.Seq.get x0_t b0_j))

end
end MakotoPkg
EOF
}
model 'x0_n > (0 : Int)'
yes='(MakotoPkg.m_probe.sf_all ([(4 : Int), (1 : Int), (9 : Int)] : List Int))'
no='(MakotoPkg.m_probe.sf_all ([(4 : Int), (0 : Int), (9 : Int)] : List Int))'
check finite 0 "$yes"
check empty-list 0 '(MakotoPkg.m_probe.sf_all ([] : List Int))'
check changed-middle-byte 1 "$no"
check negate-counterexample 0 "¬$no"
check negate-true 1 "¬$yes"
check wrong-declaration 1 '(MakotoPkg.m_probe.sf_missing (1 : Int))'
model 'x0_n > (1 : Int)'
check changed-declaration 1 "$yes"
model 'x0_n > (0 : Int)'
check lower-endpoint 0 '∀ b0_i : Int, (((2 : Int) ≤ b0_i) ∧ (b0_i < (4 : Int))) → ((2 : Int) ≤ b0_i)'
check earlier-endpoint 1 '∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < (4 : Int))) → ((2 : Int) ≤ b0_i)'
check wrong-comparison 1 '∀ b0_i : Int, (((2 : Int) ≤ b0_i) ∧ (b0_i ≤ (4 : Int))) → (b0_i < (4 : Int))'
check over-limit 1 '∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (65 : Int))) → (b0_i < (65 : Int))'
check fresh-collision 1 '∀ (x998 : Int),
  (h1 : x998 = (0 : Int)) →
  ∀ b0_i : Int, b0_i = (0 : Int)'
check outer-index 0 '∀ (b0_i : Int),
  b0_i = b0_i'
check distinct-outer 1 '∀ (b0_i : Int) (b1_i : Int),
  b0_i = b1_i'
header='∀ (x0_s : List Int) (x0_i : Int) (x1_i : Int),
  (h1 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < x0_i)) → (MakotoPkg.m_probe.sf_positive (Makoto.Seq.get x0_s b0_j))) →
  (h2 : (0 : Int) ≤ x0_i) →
  (h3 : x1_i = (x0_i + (1 : Int))) →'
goal='∀ b1_j : Int, (((0 : Int) ≤ b1_j) ∧ (b1_j < x1_i)) → (MakotoPkg.m_probe.sf_positive (Makoto.Seq.get x0_s b1_j))'
good='(h4 : (Makoto.Seq.get x0_s x0_i) > (0 : Int)) →'
bad='(h4 : (Makoto.Seq.get x0_s x0_i) = (0 : Int)) →'
check preservation 0 "$header
  $good
  $goal"
check missed-point 1 "$header
  $goal"
check failed-point 1 "$header
  $bad
  $goal"
check actual-counterexample 0 "$header
  $bad
  ¬($goal)"
check no-counterexample 1 "$header
  $good
  ¬($goal)"
check guarded-only 1 "∀ (x0_s : List Int) (x1_i : Int),
  (h1 : False → ($goal)) →
  $goal"
model 'x0_missing = x0_missing'
check free-variable-capture 1 '∀ (x0_missing : Int),
  (MakotoPkg.m_probe.sf_positive x0_missing)'
model 'x0_n > (0 : Int)

def m_probe.sf_positive (x0_n : Int) : Prop :=
  True'
check duplicate-definition 1 "$yes"
# Empty intervals still parse the predicate. A lower endpoint greater
# than the upper endpoint must neither trap nor imply a counterexample.
empty='∀ b0_i : Int, (((4 : Int) ≤ b0_i) ∧ (b0_i < (1 : Int))) → (b0_i < (0 : Int))'
check descending 0 "$empty"
check descending-negated 1 "¬($empty)"
check empty-malformed 1 '∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < (1 : Int))) → (x0_missing = x0_missing)'
check distinct-indices 1 '∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b1_i < (1 : Int))) → (b0_i < (0 : Int))'

# One additional positive element does not prove a two-element step.
# Neither does a fact about a different list, absent an alias proof.
model 'x0_n > (0 : Int)'
two=$(printf '%s\n' "$header" | sed 's/x0_i + (1 : Int)/x0_i + (2 : Int)/')
check nonunit-step 1 "$two
  $good
  $goal"
check nonunit-negative 1 "$two
  $good
  ¬($goal)"
check nonunit-counterexample 0 "$two
  $bad
  ¬($goal)"
both=$(printf '%s\n' "$header" | sed 's/(x0_s : List Int)/(x0_t : List Int) (x0_s : List Int)/')
other=$(printf '%s\n' "$good" | sed 's/get x0_s/get x0_t/')
check different-list 1 "$both
  $other
  $goal"
check same-list 0 "$both
  $other
  (h5 : x0_s = x0_t) →
  $goal"
check wrong-direction 1 "$header
  $bad
  ¬(∀ b1_j : Int, (((0 : Int) ≤ b1_j) ∧ (b1_j < x0_i)) → (MakotoPkg.m_probe.sf_positive (Makoto.Seq.get x0_s b1_j)))"

# Reject missing arguments and type errors even in definitions whose
# result would otherwise simplify to a tautology.
model 'x0_n = x0_n'
check valid-identity 0 '(MakotoPkg.m_probe.sf_positive (1 : Int))'
check wrong-scalar 1 '(MakotoPkg.m_probe.sf_positive true)'
check wrong-list 1 '(MakotoPkg.m_probe.sf_positive ([] : List Int))'
check missing-argument 1 '(MakotoPkg.m_probe.sf_positive)'
check extra-argument 1 '(MakotoPkg.m_probe.sf_positive (1 : Int) (2 : Int))'
model 'True'
check unused-missing-call 1 '(MakotoPkg.m_probe.sf_positive (MakotoPkg.m_probe.sf_missing (1 : Int)))'
model 'x0_n = x0_n

def m_probe.sf_wrong (x0_n : Int) : Int :=
  x0_n = x0_n'
check wrong-result 1 '(MakotoPkg.m_probe.sf_wrong (2 : Int))'
echo 'Quantifier, finite interval, declaration and mutation controls passed.'
