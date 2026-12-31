# What the contracts of host operations promise, and what they do not: a
# handshake can fail, a write can be short, a read can return anything. Then
# a release of a program with file windows, whose certificate and evidence are
# changed (kotowari/09 section 4).
. "$here/lib.sh"
# The order of the accepted goals is part of the text.
export KAMOTSU_JOBS=1
host() { # DIRECTORY SOURCE CAPABILITY ...
    mkdir -p "$1/src"
    to=$1
    cp "$2" "$1/src/main.mkt"
    sed '/^\[capabilities\]$/q' "$fixtures/services_gate/gate/Kamotsu.toml" > "$1/Kamotsu.toml"
    shift 2
    for name do echo "$name = true"; done >> "$to/Kamotsu.toml"
    policy "$to/Kotowari.toml" "$@"
}
files=$fixtures/services_gate/files.mkt
contracts=$fixtures/services_gate/host_contracts.mkt
note 'The bounds of the results'
host ranges "$contracts" fs net
host files "$files" fs
run --package ranges check
run --package files check

note 'A handshake on a valid stream can fail'
host failure "$contracts" fs net
once failure/src/main.mkt 'assert -4095 <= server && server <= 0;' 'assert server == 0;'
json --package failure prove
brief
json --package failure build --release --unreviewed
brief
unpublished failure

note 'A window promises no full write and no value that is read'
host wrong "$files" fs
once wrong/src/main.mkt 'assert h != 0;' 'assert h > 0;'
once wrong/src/main.mkt 'assert w <= 1;' 'assert w == 1;'
once wrong/src/main.mkt 'assert b[0] == 7 && b[2] == 7;' 'assert b[1] == 37;'
json --package wrong prove
brief
json --package wrong build --release --unreviewed
brief
unpublished wrong

note 'The release'
cd files
cp Kotowari.toml verifier-policy.toml
release_twice gate
certificate=target/release/gate.ofuda
evidence=target/release/gate.evidence
note "$(find $evidence/ -type f | wc -l | tr -d ' ') pieces of evidence"
status=0
target/release/gate || status=$?
note "the program ended with $status"
chmod -R u+w "$(released .)"
verify() {
    json verify --unreviewed --policy Kotowari.toml $certificate target/release/gate
    brief
}
note 'The contract of a read becomes that of a write'
cp $certificate ../certificate
at() { flat ../certificate | sed -n "s/^\\.intrinsics\\[\\([0-9]*\\)\\]\\.name \"$1\"\$/\\1/p"; }
contract() { flat ../certificate | sed -n "s/^\\.intrinsics\\[$(at "$1")\\]\\.contract //p"; }
must test "$(contract os_write)" != "$(contract os_read_at)"
graft $certificate "set .intrinsics[$(at os_read_at)].contract $(contract os_write)"
verify
note 'Evidence without its weights, under its new digest'
cp ../certificate $certificate
must test "$(flat ../certificate | sed -n 's/^\.obligations\[0\]\.class //p')" = '"assert"'
old=$(flat ../certificate | sed -n 's/^\.obligations\[0\]\.evidence "sha256:\(.*\)"$/\1/p')
must test -f "$evidence/$old"
must test -z "$(flat "$evidence/$old" | grep '^\.weights \[\]')"
cp "$evidence/$old" ../witness
graft ../witness 'set .weights []'
new=$(digest_of evidence ../witness)
rm "$evidence/$old"
cp ../witness "$evidence/$new"
graft $certificate "set .obligations[0].evidence \"sha256:$new\""
verify
