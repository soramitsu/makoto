#!/bin/sh
# Describe and check a small packet. The retired replay driver gave the
# digest of each axiom report and of the manifest.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# With a trap, /bin/sh of macOS ends with status 0 after an unset variable or
# a syntax error. Only a run that reached its end counts.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/security_packet
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
expect() {
    if [ "$(digest <"$1")" != "$2" ]; then echo "$1 differs" >&2; exit 1; fi
}
refuse() {
    wanted=$1
    shift
    code=0
    "$reader" "$@" >partial 2>reason || code=$?
    if [ "$code" != 1 ] || [ -s partial ]; then echo "accepted $*" >&2; exit 1; fi
    if ! grep -Fxq "$wanted" reason; then echo "expected $wanted, found $(cat reason)" >&2; exit 1; fi
}
unreadable='unreadable security packet'
pins=$here/pins.json
plan=$here/../operand_checks/extensions.json
cd "$tmp"

# The axiom report of each module.
while read -r module hash; do
    "$reader" expected "$pins" "$plan" "$module" >report
    expect report "$hash"
done <<'EOF'
AddressFlow 7a554d5188a8deb0eaa029296fb408bc4d0d9d1879fd64c2835d1fa7e98990b8
AddressInstances 51405d2f63cae6c8e79f836fd374c7d3bd05b6bcd9ac4e7bffecb4c4beaa334a
EmulatorCallbacks 40d899711437075b06260230b1e2ef5dd63f9444b05ea1b789d3cf9f85f8fc43
EmulatorReadback c3fad8bf93fc8c6017d356bb46c2e8b726ef5d4851e74f68dfad0ac678bc4062
AddressContext e1811f0626ff4d9f53893cd723f6593430a082ffd81a41f34f5881b21b1f7a61
AddressRegisters e1af49d4d4d20b1e3caaa10d7424e2df471371d65978fe25fc6aa8e3c90870b6
ContextTables 29403bbf4cfcd52f1d74eeab4df2a784d5633eb222b4b2da15acc688fd0ec4ef
RegisterTables 1664622be60f8584b92b79ba89383f863be1e1c7da1d901b647c803509e36048
ArmSecurity d043ed9d3872e1b7497c4eef207a4ae5825bec121f6932a99da47994b24abefd
ArmSecurityEffects 6c57871c87d8552b1df729491b3f640068e33b7928fe222585c54cda4fbd48fb
ArmSecurityFlow c25122aa8b28c4f1b93238adfea23d60ba42e51148db854888935f3892c69dd1
SecurityTables 3c1771336ba4e9943596ea4c6ff48369d347fd11043a154ede983af67b8822e1
EOF
refuse "$unreadable" expected "$pins" "$plan" Unknown
jq '.claims.ArmSecurity[1]="113333"' "$pins" >short
refuse "$unreadable" expected short "$plan" ArmSecurity
jq '.claims.ArmSecurity[1]="1133334"' "$pins" >level
refuse "$unreadable" expected level "$plan" ArmSecurity

# The digest of the driver leaves out its two pins and nothing else.
mkdir -p a/src
echo main >a/src/main.mkt
echo b >b.sh
"$reader" digests b.sh a/src/main.mkt >readers
test "$(cat readers)" = "{\"a/src/main.mkt\":\"$(digest <a/src/main.mkt)\",\"b.sh\":\"$(digest <b.sh)\"}"
zero=$(printf '%064d' 0)
one=$(printf '%064d' 1)
printf 'set -eu\nmanifest=%s\ntable=%s\nlast\n' "$zero" "$one" >security_replay.sh
"$reader" digests security_replay.sh >first
hash=$(printf 'set -eu\nmanifest=<digest>\ntable=<digest>\nlast\n' | digest)
test "$(cat first)" = "{\"security_replay.sh\":\"$hash\"}"
printf 'set -eu\nmanifest=%s\ntable=%s\nlast\n' "$one" "$zero" >security_replay.sh
"$reader" digests security_replay.sh | cmp - first
printf 'set -eu\nmanifest=%s\ntable=%s\nother\n' "$zero" "$one" >security_replay.sh
if "$reader" digests security_replay.sh | cmp -s - first; then echo 'a change of the driver is hidden' >&2; exit 1; fi
printf 'set -eu\nmanifest=%s\n' "$zero" >security_replay.sh
refuse "$unreadable" digests security_replay.sh
printf 'manifest=%s\ntable=%s\ntable=%s\n' "$zero" "$one" "$one" >security_replay.sh
refuse "$unreadable" digests security_replay.sh
refuse "$unreadable" digests
refuse "$unreadable" digests missing

# The packet and its manifest.
mkdir packet
echo '{"new_sha256":"0"}' >packet/observations.json
cat >packet/security.json <<'EOF'
{"controls":[["c","label","different"],["sail","other","refused"]],"generated":{"el2":"root"},"malformed":[["el3","unsafe text!"]],"sail":{"el2":"root"}}
EOF
echo '{"cases":16,"results":{"root":9,"secure":7}}' >packet/native.json
echo 'theorem a : True := trivial' >packet/A.lean
echo "'NiuePay.A.a' does not depend on any axioms" >packet/A.log
files='A.lean A.log native.json observations.json security.json'
# shellcheck disable=SC2086
(cd packet && "$reader" digests $files) >digests
"$reader" summary "$pins" "$plan" readers digests packet/security.json packet/native.json >manifest
expect manifest dc546c140a4bcd549ff80b3b29079bc45048dbdafdbde6b1a01dddd93410cf87
"$reader" names manifest files_sha256 >names
for name in $files; do echo "$name $(digest <"packet/$name")"; done | cmp - names
"$reader" names "$pins" runtime | cut -d' ' -f1 | LC_ALL=C sort | tr '\n' ' ' >runtime
test "$(cat runtime)" = 'sail.c sail.h sail_failure.c sail_failure.h '
for name in ../A.lean .hidden 'a b' a/b ''; do
    jq -c --arg n "$name" '.files_sha256={($n):.files_sha256["A.lean"]}' manifest >unsafe
    refuse "$unreadable" names unsafe files_sha256
done
jq -c '.files_sha256["A.lean"]="x"' manifest >unsafe
refuse "$unreadable" names unsafe files_sha256

# check compares everything with the manifest. The observations are pinned.
jq --arg o "$(digest <packet/observations.json)" '.observations=$o' "$pins" >own
"$reader" summary own "$plan" readers digests packet/security.json packet/native.json >manifest
jq -c .malformed packet/security.json >controls
verdict() { "$reader" check own manifest "$1" "$2" "$3" "$4"; }
test "$(verdict digests manifest packet/security.json controls)" = '114 conclusions, 16 native inputs'
jq -c '."A.log"="0"' digests >other
refuse 'changed packet file' check own manifest other manifest packet/security.json controls
jq -c 'del(."A.log")' digests >other
refuse 'changed packet file' check own manifest other manifest packet/security.json controls
refuse 'changed observations' check "$pins" manifest digests manifest packet/security.json controls
jq -c '.conclusions=113' manifest >other
refuse 'wrong summary or reader sources' check own manifest digests other packet/security.json controls
jq -c '.sail.el2="realm"' packet/security.json >other
refuse 'different semantic programs' check own manifest digests manifest other controls
echo '[]' >other
refuse 'bad schema controls' check own manifest digests manifest packet/security.json other
refuse "$unreadable" check own manifest digests manifest other controls

printf 'a "b"\n' >out
: >errors
test "$("$reader" run 3 out errors)" = '[3,"a \"b\"\n",""]'
refuse "$unreadable" run 256 out errors
refuse "$unreadable" run 03 out errors
refuse "$unreadable" run x out errors
refuse "$unreadable" other own
echo 'Matched 12 axiom reports, one manifest and its refusals.'
finished=yes
