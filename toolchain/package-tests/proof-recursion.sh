# A recursive definition with a measure that the native checker does not
# admit. That every goal is proved does not help.
. "$here/lib-proof.sh"
mkdir -p down/src
cp "$root/examples/transfer/Kamotsu.toml" down/
cat > down/src/main.mkt << 'END'
spec fn down(n: int) -> int
    decreases n + 1
{
    if n > 0 { down(n - 1) } else { 0 }
}

fn main() { assert 1 == 1; }
END
coverage down
must test "$(total)" -gt 0
must test -z "$(open_rows)"
stays_open down
