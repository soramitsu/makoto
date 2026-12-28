#!/bin/sh
# Exercise an already-built Makoto Vesta source filter against the pinned pair.
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: $0 VESTA_PROGRAM IROHA_PASTA" >&2
    exit 2
fi
export LC_ALL=C
program=$1
package=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vesta.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
matches() {
    "$program" < "$1" > "$work/got" 2> "$work/errors"
    cmp "$2" "$work/got"
    test ! -s "$work/errors"
}
rejects() {
    result=0
    "$program" < "$work/in" > "$work/got" 2> "$work/errors" || result=$?
    test "$result" = 1
    test ! -s "$work/got"
    grep -q '65536 bytes of ASCII input' "$work/errors"
}
for ext in mkt spec.mkt; do
    matches "$package/src/pallas.$ext" "$package/src/vesta.$ext"
    matches "$package/src/vesta.$ext" "$package/src/pallas.$ext"
done
: > "$work/in"
matches "$work/in" "$work/in"
cat > "$work/in" <<'EOF'
Fp Fq Pallas Vesta fp_ fq_ fp_a fq_b fp_Fp fq_Fq fp_fp_fq_ fq_x2
FP fP VESTA pallas fp fq _Fp Fq_ Vesta0 1Pallas _fp_ afq_a xFp Fqx
// Vesta::fp_mul(Fp, "Fq", Pallas) /* Pallas.fq_inv */
EOF
cat > "$work/want" <<'EOF'
Fq Fp Vesta Pallas fq_ fp_ fq_a fp_b fq_Fp fp_Fq fq_fp_fq_ fp_x2
FP fP VESTA pallas fp fq _Fp Fq_ Vesta0 1Pallas _fp_ afq_a xFp Fqx
// Pallas::fq_mul(Fq, "Fp", Vesta) /* Vesta.fp_inv */
EOF
printf 'Fq\000Fp\tfp_b\177\r\nPallas' >> "$work/in"
printf 'Fp\000Fq\tfq_b\177\r\nVesta' >> "$work/want"
matches "$work/in" "$work/want"

# Longest untouched word, then an exact-limit source with maximal expansion.
dd if=/dev/zero bs=65536 count=1 2>/dev/null | tr '\000' 'a' > "$work/in"
test "$(wc -c < "$work/in")" -eq 65536
matches "$work/in" "$work/in"
awk 'BEGIN { for (i = 0; i < 10922; i++) printf "Vesta "; printf "Fq__" }' > "$work/in"
awk 'BEGIN { for (i = 0; i < 10922; i++) printf "Pallas "; printf "Fq__" }' > "$work/want"
test "$(wc -c < "$work/in")" -eq 65536
matches "$work/in" "$work/want"

# A failing read must never emit a partial result.
printf '!' >> "$work/in"
rejects
printf '\200' > "$work/in"
rejects
printf 'Vesta Fq\377' > "$work/in"
rejects
printf 'Pallas \303\251' > "$work/in"
rejects
echo "Vesta source filter passed both module pairs, byte boundaries and rejection tests."
