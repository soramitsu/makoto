#!/bin/sh
# Hold every other field fixed while changing a profile revision.
set -eu
program=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-revision.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
cat > "$tmp/source" <<'MKT'
mod z;
fn main() {}

#file z
pub fn tiny(x: u8) -> u8 { return x; }

#spec z
pub fn tiny(x: u8) -> u8 ensures result == x;
MKT
sed '/^#spec z$/a\
pub struct Data { pub bytes: [u8; 2], }
' "$tmp/source" > "$tmp/record"

refuse() {
    code=0
    "$program" qualified "$source" "$tmp/bad" > "$tmp/out" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected refusal for profile $version ($1)" >&2
        exit 1
    fi
}

for version in 1 2 3 4 5 6 7 8 9 10 11 12; do
    source="$tmp/source"
    printf 'makoto-qualified-statements/%s\n' "$version" > "$tmp/pin"
    if [ "$version" = 6 ]; then
        printf 'through z\n' >> "$tmp/pin"
    elif [ "$version" -ge 7 ]; then
        printf 'imports z\n' >> "$tmp/pin"
    fi
    if [ "$version" = 3 ]; then
        # The single-record profile needs the fixed array declaration.
        source="$tmp/record"
        cat >> "$tmp/pin" <<'PIN'
input a3b3220871535cf9588baef8a1ea6925c44408f5c13225044b7a4c391f116b72
statements 70e8a019e3f185fc09dae5de84eb8239e269b0e327063a732aa10a301e5a2d82
count 1
PIN
    else
        cat >> "$tmp/pin" <<'PIN'
input 1809db846ff4842d4dda3fbfd6c7af10304d879ec7892ceb4fc708a21e0c5390
statements 2aca9889885a8b6a7d7512482b76302e47f181e292c869ce1f08fdcf8edcff09
count 1
PIN
    fi
    "$program" qualified "$source" "$tmp/pin" > "$tmp/out"
    sed '1s|/|/0|' "$tmp/pin" > "$tmp/bad"
    refuse leading-zero
    sed '1s/.$//' "$tmp/pin" > "$tmp/bad"
    refuse truncated-revision
    printf 'makoto-qualified-statements/%s' "$version" > "$tmp/bad"
    refuse missing-newline
done

for invalid in 0 +12 '12 ' 12x 13 100 18446744073709551626; do
    sed "1s|/12$|/$invalid|" "$tmp/pin" > "$tmp/bad"
    refuse "$invalid"
done
sed '2s/imports /imports  /' "$tmp/pin" > "$tmp/bad"
refuse extra-space
sed '2s/$/!/' "$tmp/pin" > "$tmp/bad"
refuse extra-module-byte
echo 'Qualification revision controls passed.'
