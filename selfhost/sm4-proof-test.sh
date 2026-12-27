#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# These are bounds, shifts, casts, arithmetic, termination and call checks.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/sm4"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sm4-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:1cddb980ae5d64629c0f72c9dbaf1eec8ef51fc75e1a4fb75817d10f9cc83d7b\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/sm4.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}

# A prior qualification cannot silently acquire version 4 rules.
for prior in 1 2 3; do
    sed "s|statements/4|statements/$prior|" "$here/sm4.qualification" > "$tmp/old"
    reject "$tmp/input" "$tmp/old" "profile $prior"
done
sed 's/^count .*/count 0/' "$here/sm4.qualification" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "wrong count"

sed 's/round_constant/round_label/g' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/4
input 5c6394286eed6b101159331986010659d8612f57f715a471029f09de3e87a9d0
statements d957a712dc913d9249619a9e712248b57e87ea41c6b354e6961edef4b61805bb
count 88
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$here/sm4.qualification" "changed input"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/4\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$here/sm4.qualification" "$1 original pin"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse call 's/requires offset <= 12/requires offset <= 11/' \
    da8bd5b79dca4ce7e85f84dd61f9c9db7ec14c9fa09382d061fc53416f05811f \
    269415c090134ab740154b13835fb5927f57c81267f532b511a4640d24906f34 88
refuse index 's/requires offset <= 12/requires offset <= 13/' \
    55265caa8f985e1a24ab88f6d6fe66e115e8663e052f31021d988821c3661e7f \
    b9c36531edffb57887b427cf8937ef9bd04f05317615437122a8d21f23843397 88
refuse shift 's/bits < 32/bits < 23/' \
    964f976444f49c70c7ddc312f0825294fa1cd97c332a491fe816de02445b9854 \
    b6fcb99be80f39c2534280cce1961524a136391d3b4b3a5f60bdd574fe795e43 88
refuse zero 's/bits > 0/bits >= 0/' \
    72b9a3637a26fedaf0225ee383f85dae362bbbcd724dc330fc7c28e315889b98 \
    77aeca40f3deaca03954195a0391fc01eb455d51a3a94306fe9292c146c848fd 88
refuse width 's/bits < 32/bits <= 32/' \
    78c6944da85139c6c91b9349384e53a89f9ee726344fdb62464a055aa3a13874 \
    15d0637ccd2fdebbce2414e65e704df37a64679b712c762f90183472992b6b65 88
refuse loop 's/requires round < 32/requires round < 31/' \
    e1d0e877e7b255843d6751a86443b33a61bc07e14d776c154249c4e244cffc1a \
    05bc3cb8bd625c03ffd174eacca8586a3787114b1cb1efebfa32de539263bdfe 88
refuse row 's/decreases 32 - row/decreases row/' \
    eff492e7bf0d40b5203d33f266f2b5bd3bc328543525cc0cfa409b6304fb4a12 \
    53bec13ece0dbc088b058f1f02ba228a482ab69c6f7f8ee0fc1b91ef0025762c 88
refuse step 's/decreases 16 - i/decreases i/' \
    ba7cab9797b4ceaade1e61ef238e5036e0408602a21f1b5d1ab868c2dad579e7 \
    0ccdc6eae8de76c319f5ec223c5377386e9fcba97e0973ec3a839d54c7aeb99e 88
echo 'sm4 safety statements and rebound rejection controls passed.'
