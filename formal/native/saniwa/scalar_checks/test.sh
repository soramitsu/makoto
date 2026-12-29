#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/scalar_checks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1 && test ! -s partial && test -s error || {
        echo "unexpected verdict for $*" >&2
        exit 1
    }
}
word() {
    printf %s "$2" | xxd -r -p | dd of="$1" bs=1 seek="$3" conv=notrunc 2>/dev/null
}
digest() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
cat > entries <<'JSON'
{"fns":[{"module":"sha2","name":"rotate_right"},{"module":"sha512","name":"rotate_right"},{"module":"literal","name":"digit"}],
 "entries":[[0,2048,0,8],[1,2056,8,8],[2,2064,16,8]]}
JSON
echo '002cc11ac0035fd6002cc19ac0035fd60add0011c0035fd600008052c0035fd6' | xxd -r -p > image
check_case() {
    "$bin" examples entries image "$1" > changed
    head -n1 changed | jq -e --arg label "$2" --argjson id "$1" \
        '.=={id:$id,label:$label,last:($id==2)}' >/dev/null
    cp image expected
    word expected "$3" "$4"
    tail -c 32 changed > actual
    cmp expected actual
}
check_case 0 sha2 002cc01a 0
check_case 1 sha512 002cc09a 8
check_case 2 digit 0ad90011 16
refuse examples entries image 3
jq 'del(.entries[0])' entries > partial-table
refuse examples partial-table image 0
jq 'del(.entries[0:2])' entries > small
"$bin" examples small image 0 > changed
head -n1 changed | jq -e '.label=="digit" and .last' >/dev/null
for n in 0 4 8 16; do
    cp image changed
    word changed 00000000 "$n"
    refuse examples entries changed "$((n/8))"
done
cp image changed
word changed 0add0011 20
refuse examples entries changed 2
echo '[["digit","(a : Nat)","a = 0"]]' > rows
"$bin" render rows > actual
cat > expected <<'LEAN'
import Std
set_option linter.unusedVariables false
example : ¬ (∀ (a : Nat),
  a = 0) := by
  intro allInputs
  exact Bool.noConfusion (allInputs 0xA000 0 0 0 0 0)
LEAN
cmp expected actual
jq '.+. ' rows > two
refuse render two
echo '[24,8]' > unit
echo '{"image_sha256":"original","marker":"h₁","evidence":{"payload::fits":"A","text::length":"B"}}' > bundle
for i in 0 1 2 3; do
    "$bin" envelope unit image bundle "$i" > packet
    tail -n +2 packet > body
    head -c 32 body > actual
    tail -c +33 body > proof
    if [ "$i" -lt 3 ]; then
        grep -Fq '"marker": "h\u2081"' proof
    fi
    cp image expected
    case $i in
        0) word expected 20008052 24
           jq -e --arg d "$(digest expected)" '.image_sha256==$d and .evidence["payload::fits"]=="A"' proof >/dev/null ;;
        1) jq -e '.evidence=={"payload::fits":"B","text::length":"B"}' proof >/dev/null ;;
        2) jq -e '.evidence=={"text::length":"B"}' proof >/dev/null ;;
        3) word expected 20005fd6 28
           test ! -s proof ;;
    esac
    cmp expected actual
done
refuse envelope unit image bundle 4
refuse envelope unit actual bundle 0
jq 'del(.evidence["text::length"])' bundle > missing
refuse envelope unit image missing 1
jq 'del(.evidence["payload::fits"])' bundle > missing
refuse envelope unit image missing 2
echo 'Checked scalar image edits, Lean output and four bundle controls.'
