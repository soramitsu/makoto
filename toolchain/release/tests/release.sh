#!/bin/sh
# Releases of one small program: locks, policies and existing generations.
# usage: release.sh PROGRAM NEW_DIRECTORY
# tiny/ is described in verify.sh. release.expected has what the last Rust
# kamotsu that signed releases wrote for the same cases, after the name of
# each, without the lines of its front end and proof producer.
set -eu
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir "$2"
cd "$2"
work=$(pwd -P)
# The shell of Git for Windows must not give the program another path than it
# compares with. chmod changes nothing there, and target/release is a file.
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1; work=$(cygpath -m -- "$work") ;; esac
in=$here/tiny
gzip -dc "$in/tiny.gz" > built
mkdir root
cp "$in/package.json" package.json

kind=
evidence=$in/tiny.evidence
release() {
    label=$1
    shift
    status=0
    "$program" --json release "$work/root" package.json "$in/core.json" "$in/${kind}goals.json" "$in/toolchain.json" \
        --outcomes "$in/${kind}outcomes.json" "$in/native.json" built "$in/${kind}plans.json" "$evidence" "$@" > answer 2> errors || status=$?
    [ ! -s errors ] || { cat errors >&2; exit 1; }
    sed "s!$work/root!@!g;s/^/$label /" answer >> answers
    echo "$label exit $status" >> answers
}
same() { cmp "$1" "$2" || { echo "release.sh: $1 differs from $2" >&2; exit 1; }; }
mode() { find "$1" -prune -type "$2" -perm "$3" | grep -q . || { echo "release.sh: $1 does not have mode $3" >&2; exit 1; }; }
if [ -n "$windows" ]; then
    echo "releases: modes and the cases private, permissions and search were NOT RUN on Windows"
    mode() { :; }
fi

release missing --locked --unreviewed
release first --unreviewed
same root/Kamotsu.lock "$in/Kamotsu.lock"
g=$(cd root/target/releases && ls)
if [ -n "$windows" ]; then
    printf '%s\n' "$g" > pointer
    same root/target/release pointer
else [ "$(readlink root/target/release)" = "releases/$g" ]; fi
g=root/target/releases/$g
same "$g/tiny.ofuda" "$in/tiny.ofuda"
if [ -n "$windows" ]; then same "$g/tiny" built; else same root/target/release/tiny built; fi
for e in "$in"/tiny.evidence/*; do same "$g/tiny.evidence/$(basename "$e")" "$e"; mode "$g/tiny.evidence/$(basename "$e")" f 0644; done
[ "$(ls "$g" | wc -l)" -eq 3 ] && [ "$(ls "$g/tiny.evidence" | wc -l)" -eq 12 ]
mode "$g" d 0755
mode "$g/tiny.evidence" d 0755
mode "$g/tiny" f 0755
mode "$g/tiny.ofuda" f 0644
[ -z "$(ls root/target/kamotsu/staging)" ]
release again --locked --unreviewed

z=0000000000000000000000000000000000000000000000000000000000000000
sed "s/^proof = \"portfolio.*/proof = \"sha256:$z\"/;s/^version = \"4.*/version = \"9.9.9\"/" "$in/Kamotsu.lock" > root/Kamotsu.lock
release stale --locked --unreviewed
echo '# x' >> root/Kamotsu.lock
cp root/Kamotsu.lock before
release unreadable --locked --unreviewed
same root/Kamotsu.lock before
cp "$in/Kamotsu.lock" root/Kamotsu.lock

printf x >> "$g/tiny"
release content --unreviewed
rm -r "$g"
release restored --unreviewed
if [ -z "$windows" ]; then
    chmod 600 "$g/tiny.ofuda"
    release private --unreviewed
    mode "$g/tiny.ofuda" f 0600
    chmod 644 "$g/tiny"
    release permissions --unreviewed
    chmod 755 "$g/tiny"
    chmod 700 "$g/tiny.evidence"
    release search --unreviewed
    chmod 755 "$g/tiny.evidence"
fi
: > "$g/note"
release extra --unreviewed
rm "$g/note"

printf '[policy]\nminimum_stage = "S1"\n[specification]\nreview_attestations = 0\n' > stage.toml
printf '[policy]\nallow_partial = true\n[specification]\nreview_attestations = 0\nnegative_examples = 2\n' > examples.toml
release outside --unreviewed --policy examples.toml
release outside-stage --unreviewed --policy stage.toml
policy() { sed "$1" "$in/package.json" > package.json; ! cmp -s "$in/package.json" package.json; }
policy 's/"allow_partial": true/"allow_partial": false/'
release partial --unreviewed
policy 's/"negative_examples": 1/"negative_examples": 2/'
release examples --unreviewed
policy 's/"minimum_stage": "S0"/"minimum_stage": "S1"/;s/"verified_codegen": false/"verified_codegen": true/'
release stage --unreviewed

# A false contract: open.spec.mkt says that both returns true and false.
cp "$in/package.json" package.json
rm -r root
mkdir -p root/src
cp "$in/open.spec.mkt" root/src/m.spec.mkt
kind=open.
release open --unreviewed
same root/Kamotsu.lock "$in/open.lock"
[ ! -e root/target ]
release open-locked --locked --unreviewed

expected=$here/release.expected
if [ -n "$windows" ]; then
    # The words name the generation in place of target/release.
    expected=windows.expected
    sed '/^private /d; /^permissions /d; /^search /d
        s!\(wrote @/target/release\)\(/tiny[.]ofuda (sha256:\)\([0-9a-f]*\)!\1s/\3\2\3!
        s!\(published release @/target/release\)\(/tiny (.* from generation @/target/releases/\)\([0-9a-f]*\)!\1s/\3\2\3!' \
        "$here/release.expected" > $expected
fi
diff "$expected" answers >&2 || exit 1

# Two cases that the original cannot be led into. The words are those of
# crates/kamotsu/src/release.rs at revision ffcb95ce7.
says() { grep -qF "$1" answers || { cat answers >&2; echo "release.sh: no $1" >&2; exit 1; }; }
unpublished() { [ ! -e root/target/release ] && [ ! -e root/target/releases ] && [ -z "$(ls root/target/kamotsu/staging 2> /dev/null)" ]; }
kind=
rm -r root
mkdir root
mv answers compared
release changed --changed --unreviewed
says '; a second build did NOT reproduce the bytes"'
says '"code":"O0904"'
says '{"code":"K0304","kind":"diagnostic","labels":[],"location":null,"message":"release refused by the bootstrap floor or the package policy"'
says 'changed exit 1'
unpublished
mkdir evidence
cp "$in"/tiny.evidence/* evidence
rm "evidence/$(ls evidence | sed -n 3p)"
evidence=evidence
release incomplete --unreviewed
says '"code":"O0805"'
says 'incomplete exit 1'
unpublished
echo "releases: $(cat compared answers | grep -c ' exit ') cases"
