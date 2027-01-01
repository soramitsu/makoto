#!/bin/sh
# Model pins are syntax at the compiler boundary. No pin may discharge
# a check or authorize the package driver to rewrite a declaration.
set -eu
regular=$1
checked=$2
package=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-attr.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Contract attribute failure ($1)" >&2; exit 1; }
ulimit -c 0
dir=$tmp/project
mkdir -p "$dir/src"
cat > "$dir/Kamotsu.toml" <<'TOML'
[package]
name = "verified_inputs"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
TOML
pin=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
model="#[contract_model(\"sha256:$pin\")]"
cases='#[contract_cases("(1) => (1)", "(2) => (2)")]'
echo 'mod table; fn main() { assert table::pick(3) == 3; }' > "$dir/src/main.mkt"
body=$dir/src/table.mkt
spec=$dir/src/table.spec.mkt
echo 'pub fn pick(x:u8) -> u8 { return x; }' > "$body"
echo "$model pub fn pick(x:u8) -> u8 ensures result == x;" > "$spec"
"$package" freeze "$dir" "$tmp/pin"
"$package" locked "$dir" "$tmp/pin" > "$tmp/input"
grep -F -x -f "$spec" "$tmp/input" > /dev/null
sed 's/sha256:0/sha256:1/' "$spec" > "$tmp/new"
cp "$tmp/new" "$spec"
if "$package" locked "$dir" "$tmp/pin" > "$tmp/leak" 2> "$tmp/err"; then fail changed; fi
[ ! -s "$tmp/leak" ] || fail leak
"$package" lock "$dir" > "$tmp/new.pin"
if cmp -s "$tmp/pin" "$tmp/new.pin"; then fail identity; fi

reject() {
    if "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then fail "$1"; fi
    count=$((count+1))
}
run() {
    "$tool" < "$1" > "$tmp/program.c" || fail compile
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
    "$tmp/program" || fail run
}
for tool in "$regular" "$checked"; do
    count=0
    run "$tmp/input"
    for attr in "$model" "$cases"; do
        echo "$attr fn pick(x:u8) -> u8 { return x; } fn main(){ assert pick(4) == 4; }" > "$tmp/inline"
        run "$tmp/inline"
        echo "$attr pub fn pick(x:u8) -> u8 { return x; }" > "$body"
        echo 'pub fn pick(x:u8) -> u8;' > "$spec"
        "$package" source "$dir" > "$tmp/bad"
        reject duplicate
    done
    for attr in '#[contract_model]' '#[contract_cases()]' '#[contract_model("sha256:abc")]' \
        "#[contract_model(\"sha512:$pin\")]" "#[contract_model(\"sha256:A${pin#?}\")]" \
        "#[contract_model(\"sha256:${pin#?}\")]" "#[contract_model(\"sha256:${pin}0\")]" \
        "#[contract_model(\"sha256:$pin\",\"sha256:$pin\")]" "$model $model" "$model $cases" "$cases $model" \
        '#[contract_cases("model:abc")]' '#[contract_cases("(1) => (1)", "\x6dodel:abc")]' \
        '#[contract_cases("(1) => (1)", "m\x6fdel:abc")]' '#[contract_cases(1)]'; do
        printf '%s fn pick(x:u8) -> u8 { x } fn main(){}\n' "$attr" > "$tmp/bad"
        reject "$attr"
        cp "$tmp/bad" "$dir/src/main.mkt"
        if "$package" lock "$dir" > "$tmp/out" 2> "$tmp/err"; then fail "lock $attr"; fi
        [ ! -s "$tmp/out" ] || fail "partial $attr"
    done
    for bad in 'partial fn pick() {}' 'fn pick<T>() {}' 'fn pick() uses io {}' \
        'fn pick(ghost x:u8) {}' 'struct Box { value:u8 }' '#[test] fn pick() {}'; do
        echo "$model $bad fn main(){}" > "$tmp/bad"
        reject "$bad"
    done
    for pair in 'fn pick() uses io;' 'fn pick();'; do
        impl='fn pick() {}'
        if [ "$pair" = 'fn pick();' ]; then impl="#[test] $impl"; fi
        printf 'mod table; fn main(){}\n#file table\n%s\n#spec table\n%s %s\n' "$impl" "$model" "$pair" > "$tmp/bad"
        reject "$pair"
    done
    echo 'mod table; fn main() { assert table::pick(3) == 3; }' > "$dir/src/main.mkt"
done
sed 's/result == x/result != x/' "$tmp/input" > "$tmp/false"
"$checked" < "$tmp/false" > "$tmp/false.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/false.c" -o "$tmp/false-program"
if "$tmp/false-program" > "$tmp/out" 2>&1; then fail postcondition; fi
echo "Contract declarations passed both modes, a changed source lock, a postcondition trap and $count refusals."

