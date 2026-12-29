#!/bin/sh
# Exercise the native observers' host protocol without Cargo or Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/probe-tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
cd "$tmp"
probe=target/debug/proof_probe
reject() {
    if "$probe" "$@" > out 2> err || ! grep -q 'inconsistent probe' err; then
        echo "Expected rejection for $*" >&2
        exit 1
    fi
}
cat > cargo <<'JSON'
{"reason":"compiler-artifact","target":{"name":"other"},"filenames":["wrong.rlib"]}
{"reason":"compiler-artifact","target":{"name":"ukehi"},"filenames":["/dir name/\u03b1.rlib","/dir name/meta.rmeta"]}
{"reason":"build-finished","success":true}
JSON
[ "$("$probe" library cargo ukehi)" = '/dir name/α.rlib' ]
reject library cargo missing
echo '{}' > incomplete
reject library incomplete ukehi
awk 'BEGIN {for (i=0;i<13;i++) print i}' > expected
"$probe" tables expected expected 1
head -n 12 expected > short
reject tables short expected 1
cat expected expected expected expected expected expected expected > repeated
reject tables repeated expected 7
awk 'BEGIN {for (i=0;i<48;i++) print "bad"}' > malformed
reject cases "$here/terms.txt" malformed
reject diff malformed malformed
sed '1s/bad/change/' malformed > changed
[ "$("$probe" diff malformed changed)" = 1 ]
reject diff malformed short

# The checked expression occurs once in the target declaration and again
# outside it. Replacements must leave the second occurrence intact.
expr='(Makoto.Seq.get x0_data (x0_end - (1 : Int)))'
printf 'def m_frame.sf_checksum (a) := %s\ntermination_by a\n%s\n' "$expr" "$expr" > original
"$probe" checksum original > changed
printf 'def m_frame.sf_checksum (a) := (Makoto.Seq.get x0_data x0_end)\ntermination_by a\n%s\n' "$expr" > expected
cmp expected changed
cat original original > repeated
reject checksum repeated
reject continued original

: > empty
echo 'theorem case3 : (10673 : Int) = value := by' > terms
i=0
while [ "$i" -lt 9 ]; do
    echo '  ground_check' >> terms
    i=$((i+1))
done
"$probe" ground empty terms "$here/GroundFooter.lean.in" > Ground.lean
[ "$(grep -c '^private theorem bit' Ground.lean)" = 81 ]
grep -Fq 'private theorem crc9 : m_literal.sf_crc [49, 50, 51, 52, 53, 54, 55, 56, 57] = 10673' Ground.lean
line=$("$probe" crc-line Ground.lean)
"$probe" wrong-crc Ground.lean > changed
grep -Fq 'theorem case3 : (10672 : Int)' changed
[ "$(sed -n "${line}p" changed)" = '  decide' ]
reject wrong-crc changed
head -n 9 terms > short
reject ground empty short "$here/GroundFooter.lean.in"
echo '  ground_check' >> terms
reject ground empty terms "$here/GroundFooter.lean.in"
printf 'def m_payload.sf_digits (s) := (x0_value / x0_radix)\n\n' > original
"$probe" radix-edit original 2 > changed
grep -Fxq 'def m_payload.sf_digits (s) := x0_value' changed
reject radix-edit changed 2
printf 'theorem digits_equation (n) := by\n  step\ntheorem unrelated := by\n  step\n' > proof
echo 'Checked.lean:2:4: error: wrong digit' > log
"$probe" radix-error proof log 2
for bad in 'Checked.lean:3:4: error:' 'Checked.lean:2:4: warning:' 'Other.lean:2:4: error:'; do
    echo "$bad" > log
    reject radix-error proof log 2
done
echo "Probe protocol and rejection controls passed"
