#!/bin/sh
# The input digests and branch ABI are from the independent reference.
# No large Sail source or archived executable is needed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/callback_checks
fi
deny() {
    if "$@" >partial 2>error; then
        echo "accepted $*" >&2
        exit 1
    fi
    test ! -s partial && test -s error
}
mkdir "$tmp/trial"
cd "$tmp/trial"
"$bin" commands . >plan
test "$(wc -l <plan)" -eq 17
shasum -a 256 -c "$here/inputs.sha256" >/dev/null
deny "$bin" commands .
deny "$bin" prepare . "$here/.." positive.input
grep -q 'unrecognized model' error
deny "$bin" check .
deny "$bin" report . "$tmp/report"
test ! -e "$tmp/report"
cp "$here/kind.h" "$here/../regenerated_run.h" "$here/../callback_fixture.c" .
"$bin" step-header "$here/.." >step_stream.h
shasum -a 256 -c - <<'HASHES'
0b8e648f32dc61769c44562696289a116b240f2bc3bdf192cb5592e3ae7723f9  kind.h
68b5e20c1d8f9deb0a4e34853aaa8c608b067a7f79fc323285df4d7c36fd859b  step_stream.h
HASHES
deny "$bin" step-header .
deny sh "$here/../regenerated_callbacks.sh" --out alone
echo 'Checked all 17 callback inputs, branch ABI, observer and failure paths.'
if [ -z "${CALLBACK_GMP:-}" ]; then exit 0; fi
sh "$here/observe.sh" "$tmp/trial" "$CALLBACK_GMP"
"$bin" check . >actual
shasum -a 256 -c - <<'HASHES'
e0c86ead1dd8817d3c3a1b11c0135d2007b3ec5ba62764780c9253d993156e3c  positive/bank.bin
8ba68ec70bcd963bf188891934ebe2450fb329fe810bdcaaafea7a6c9dbdb296  positive/instructions.bin
93ccf79b79eed554dce7c1e897c269390406110991b487ec9e3ca5a49722f159  positive/branches.bin
HASHES
for file in positive/bank.bin positive/branches.bin positive/instructions.bin positive.input positive/status \
            positive/stderr missing/status twice/stderr kind5.input kind10/stderr; do
    cp "$file" original
    printf x >>"$file"
    deny "$bin" check .
    mv original "$file"
done
printf '1\n' >missing/status
deny "$bin" check .
printf '41\n' >missing/status
"$bin" check . | cmp - actual
echo 'Checked C recorder, exact exit codes, error messages, changed inputs and streams.'
