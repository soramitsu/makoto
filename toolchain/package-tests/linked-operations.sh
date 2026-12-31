# A library of language 0.1 keeps its names when a package of 0.2 links it,
# also those that 0.2 reserves for its own operations. A module of 0.2 can
# neither define nor import them.
. "$here/lib.sh"
library() { # NAME LANGUAGE MODULE [DEPENDENCY]
    mkdir -p "$1/src"
    {
        printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "%s"\n[library]\nmodules = ["%s"]\n' "$1" "$2" "$3"
        [ -z "${4:-}" ] || printf '[dependencies]\n%s = { path = "../%s" }\n' "$4" "$4"
    } > "$1/Kamotsu.toml"
}
library legacy 0.1.0 payload
cat > legacy/src/payload.spec.mkt << 'END'
pub spec fn capacity(radix: int, n: int) -> int
    requires n >= 0
    decreases n
{
    if n == 0 { radix } else { 1 + capacity(radix, n - 1) }
}
END
cat > legacy/src/payload.mkt << 'END'
fn vec_capacity(x: u8) -> u8 { x }
fn check(x: u8) -> u8 {
    assert capacity(7, 0) == 7;
    vec_capacity(x)
}
END
library bridge 0.1.0 forward legacy
printf 'use payload::capacity;\npub spec fn observed() -> int { capacity(7, 0) }\n' > bridge/src/forward.spec.mkt
: > bridge/src/forward.mkt
library service 0.2.0 caller bridge
cat > service/src/caller.mkt << 'END'
fn check(v: &Vec<u8>) {
    assert payload::capacity(7, 0) == 7;
    assert forward::observed() == 7;
    assert capacity(v) >= v@.len();
}
END
for package in bridge service; do
    json --package $package build --release --unreviewed
    brief
    out=$(released $package)
    json --package $package verify --unreviewed "$out/$package.ofuda" "$out/$package"
    brief
    flat "$out/$package.ofuda" | grep -E '^\.toolchain\.saniwa_profile|^\.obligations\[[0-9]+\]\.(id|status)' | record "$package.ofuda"
done
for source in 'spec fn capacity(x: int) -> int { x }' 'use payload::capacity;' 'fn vec_capacity(x: u8) -> u8 { x }'; do
    note "$source"
    echo "$source" > service/src/caller.mkt
    json --package service check
    brief
done
