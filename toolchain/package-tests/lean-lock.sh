# A script that never ends: the watchdog stops Lean, which decides nothing.
# That is another end than a goal without a proof, and the lock keeps what it
# had.
. "$here/lib.sh"
[ -x "$elan/toolchains/leanprover--lean4---v4.30.0/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
export ELAN_HOME="$elan"
endless() { # PACKAGE FUNCTION GOAL
    mkdir -p "$1/proofs/main"
    printf -- '-- @goal %s\nrun_tac do\n  while true do\n    pure ()\n' "$3" > "$1/proofs/main/$2.proof"
}
ends() { must test "$status" = "$1"; } # STATUS
# The limit of 120 seconds becomes 15 for the commands up to `patient`.
hasty() { export SANIWA_TEST_WATCHDOG_MS=15000; }
patient() { unset SANIWA_TEST_WATCHDOG_MS; }
stopped() { # RECORDS
    must test "$(grep -c '"code":"K0201"' "$1")" = 1
    must grep -q '"code":"K0201".*after 15 s of host time.*\[W0012\]' "$1"
}

note 'An earlier proof is replayed when another goal is not decided'
copy "$fixtures/soundness/join_excludes_returning_arm" remaining
printf 'fn finished() { assert true; }\nfn waiting() { assert true; }\nfn main() {}\n' > remaining/src/main.mkt
unset KAMOTSU_EVIDENCE_CACHE
json --package remaining prove --lean-proofs
ends 0
brief
kernel=$(awk '/^\[/ { on = $0 == "[toolchain.kernel]" } on && $1 == "build" { print $3 }' remaining/Kamotsu.lock)
must test -n "$kernel"
printf '[policy]\nkernels = [%s]\n' "$kernel" > remaining/Kotowari.toml
goal=$(package_goals remaining | grep '^main::waiting#')
endless remaining waiting "$goal"
hasty
json --package remaining check
patient
ends 3
stopped "$log/$step.out"
must grep -qF "${goal%% *}" "$log/$step.out"
must grep -q '"code":"K0208"' "$log/$step.out"
brief
export KAMOTSU_EVIDENCE_CACHE=off

note 'A goal that had a proof'
copy "$fixtures/soundness/join_excludes_returning_arm" one
json --package one prove --lean-proofs
ends 0
brief
cp one/Kamotsu.lock before
goal=$(package_goals one)
must test "$(entries one)" = "$goal portfolio/ukehi_auto/1"
endless one early "$goal"
hasty
json --package one prove
ends 3
stopped "$log/$step.out"
must grep -q '"code":"K0201".*host watchdog' "$log/$step.out"
must grep -q '"code":"K0201".*reason: inconclusive' "$log/$step.out"
must test "$(grep '"kind":"status"' "$log/$step.out" | grep -c no_evidence)" = 0
brief
must cmp one/Kamotsu.lock before
json --package one build --release --unreviewed
patient
ends 3
must grep -q '"code":"K0301".*inconclusive' "$log/$step.out"
brief
unpublished one
must cmp one/Kamotsu.lock before
note 'the lock is as it was'

note 'Beside a goal without a proof'
copy "$fixtures/soundness/lie_justifies_unreachable" lie
package_goals lie > goals
endless lie use_lie "$(sed -n 2p goals)"
json --package lie prove --lean-proofs
ends 1
brief every
entries lie | record 'the lock'
must test "$(sed -n 's/^open [a-z]* \([^ ]*\) .*: \(.*\)$/\1 \2/p' "$log/$((step)).out" | tr '\n' ';')" = \
    'main::lie#s0.postcondition.1 no_evidence;main::use_lie#s1.unreachable.1 inconclusive;'
sed 's/$/ -/' goals > expected
entries lie | must cmp - expected
