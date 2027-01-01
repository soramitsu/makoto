#!/bin/sh
# Compile the complete text library including its original companion
# and proof module. Check the example count before invoking the runner.
set -eu
bin=${BIN:-target/toolchain}
src=${1:-std/text}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-text.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

"$bin/makoto-package" lock "$src" > "$tmp/pin"
"$bin/makoto-package" locked "$src" "$tmp/pin" > "$tmp/input"
[ "$(grep -c '^example ' "$tmp/input")" -eq 12 ]
"$bin/makoto-package" build-locked "$src" "$tmp/pin" > "$tmp/ordinary.c"
"$bin/makoto-checked" < "$tmp/input" > "$tmp/checked.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq 12 ]
for mode in ordinary checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/$mode.c" -o "$tmp/run"
    "$tmp/run"
done

# In a temporary copy exercise the executable methods, including an
# independent clone, embedded NUL and growth through several reallocations.
cat > "$tmp/growth" <<'MK'
fn string_roundtrip() -> Result<(), AllocError> uses alloc {
    let mut value: String = String::try_from("A\0")?;
    let other: String = value.try_clone()?;
    let mut count: usize = 0;
    while count < 17
        decreases 17 - count
    {
        let ok: Result<(), AllocError> = value.try_push_str("あ");
        match ok { Ok(_) => {}, Err(_) => { return Err(AllocError {}); } }
        count += 1;
    }
    assert value.byte_len() == 53;
    assert value.byte_at(1) == 0;
    assert value.byte_at(50) == 227;
    assert value.byte_at(52) == 130;
    assert other.byte_len() == 2;
    assert other.byte_at(0) == 65;
    Ok(())
}
#[test]
fn string_growth() uses alloc {
    let ok: Result<(), AllocError> = string_roundtrip();
    match ok { Ok(_) => {}, Err(_) => { assert false; } }
}
MK
awk -v ins="$tmp/growth" '/^#spec /{while((getline line < ins)>0)print line} {print}' "$tmp/input" > "$tmp/extra"
for compiler in "$bin/makoto-seed" "$bin/makoto-checked"; do
    "$compiler" < "$tmp/extra" > "$tmp/extra.c"
    grep -q '^f_[0-9]*_string_growth();' "$tmp/extra.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/extra.c" -o "$tmp/run"
    "$tmp/run"
done

# Change the proposed value at the embedded NUL.
sed 's/}, 1) == 0;/}, 1) == 1;/' "$tmp/input" > "$tmp/false"
if cmp -s "$tmp/false" "$tmp/input"; then exit 1; fi
"$bin/makoto-checked" < "$tmp/false" > "$tmp/false.c"
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/false.c" -o "$tmp/false-example"
status=0
"$tmp/false-example" 2> "$tmp/rejection" || status=$?
[ "$status" = 101 ]
grep -q 'Makoto runtime check failed' "$tmp/rejection"
echo 'text compiled in both modes, passed 12 examples and rejected the incorrect byte.'
