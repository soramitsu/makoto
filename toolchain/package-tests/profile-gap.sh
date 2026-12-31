# A function whose definition the native checker does not admit, with no
# profile and with one of Lean that is not installed. The first is not told
# to use Lean, since the package does not ask for it. Then a package for Lean
# whose goals the native checker proves without it, and a shift that is wrong.
. "$here/lib-profile.sh"
start=$PWD
scaffold gap
cat > src/main.mkt << 'END'
spec fn count(n: int) -> int decreases n + 1 {
if n > 0 { 1 + count(n - 1) } else { 0 }
}

fn main() {}
END
once Kamotsu.toml "$native" ''
json check
if grep -q 'using the Lean profile' "$log/$step.out"; then echo "$0: Lean was offered" >&2; exit 1; fi
brief
once Kamotsu.toml '[toolchain]
' "[toolchain]
$lean"
json check
brief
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
brief
once src/main.mkt '0 < bits' '0 <= bits'
json check
brief
must test ! -e Kamotsu.lock
