#!/bin/sh
# A frame boundary is a token outside a literal or comment. Moving its
# byte offset must leave every statement and definition unchanged.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-frame.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/frame" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn keep(value: usize) -> usize { return value; }

#spec sample
pub fn keep(value: usize) -> usize
    ensures result == value;
MKT

"$derive" inventory-full "$work/frame" > "$work/reference"
test -s "$work/reference"
for size in 0 255 256 65535 65536 262144; do
    {
        printf '// #spec sample '
        LC_ALL=C awk -v size="$size" 'BEGIN { printf "%*s\n",size,"" }'
        printf '/*\n#file sample\n#spec sample\n#proof sample\n*/\n'
        cat "$work/frame"
    } > "$work/moved"
    "$derive" inventory-full "$work/moved" > "$work/output"
    cmp "$work/reference" "$work/output"
done
refuse() {
    rc=0
    "$derive" inventory-full "$work/bad" > "$work/output" 2> "$work/error" || rc=$?
    test "$rc" = 1 && test ! -s "$work/output" || {
        echo "Invalid source frame accepted ($1)" >&2
        exit 1
    }
}
for marker in '#file sample' '#spec sample' '#file main' '#junk sample' '#spec sample ' '#file'; do
    { cat "$work/frame"; printf '\n%s\n' "$marker"; } > "$work/bad"
    refuse "$marker"
done
for change in 's/^#spec sample/#spec missing/' 's/^#file sample/ #file sample/' 's/^#file sample/#file 7/' 's/^#spec sample/#file missing/'; do
    sed "$change" "$work/frame" > "$work/bad"
    refuse "$change"
done
echo "Six source frame offsets matched. Ten malformed or duplicate frames were refused."

