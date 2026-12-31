# The same packages with Lean installed. A proof script for an obligation that
# is gone does not stop the proof of the present source.
. "$here/lib-profile.sh"
[ -x "$elan/toolchains/leanprover--lean4---v4.30.0/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
export ELAN_HOME="$elan" KAMOTSU_JOBS=1
start=$PWD
scaffold gap
cat > src/main.mkt << 'END'
spec fn count(n: int) -> int decreases n + 1 {
if n > 0 { 1 + count(n - 1) } else { 0 }
}

fn main() {}
END
once Kamotsu.toml "$native" ''
note 'without the profile'
json check
if grep -q 'using the Lean profile' "$log/$step.out"; then echo "$0: Lean was offered" >&2; exit 1; fi
brief
once Kamotsu.toml '[toolchain]
' "[toolchain]
$lean"
mkdir -p proofs/main
printf -- '-- @goal main::count#d.spec_wf.99 sha256:%064d\nfail\n' 0 > proofs/main/count.proof
note 'with the profile'
json check
must grep -q 'proof replay accepted all 1 obligations (saniwa/0.1)' "$log/$step.out"
must test ! -e Kamotsu.lock
cd "$start"
scaffold shift
once Kamotsu.toml "$native" "$lean"
cat > src/main.mkt << 'END'
spec fn rotr(x: u32, bits: u32) -> u32
    requires 0 < bits < 32
{ (x >> bits) | (x <<% (32u32 -% bits)) }

fn main() {}
END
json check
must grep -q 'proof replay accepted all 3 obligations (makoto-linear/3)' "$log/$step.out"
once src/main.mkt '0 < bits' '0 <= bits'
json check
brief
must test ! -e Kamotsu.lock
