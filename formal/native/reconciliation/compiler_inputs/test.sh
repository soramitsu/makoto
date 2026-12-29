#!/bin/sh
# Use independent file digests for the small generated C and build log.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/compiler_inputs
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

prior=$fixtures/prior.json
reports=$fixtures/reports.json
"$bin" controls "$prior" "$reports" "$fixtures/fixed-args.json" "$fixtures/no-fold-args.json"
reject 'unrecognized compiler profile' verify other
mkdir -p arm-v9.4-a/c
code=arm-v9.4-a/c/armv9.c
printf 'void test(void) {}\n' >"$code"
printf 'fixture\n' >build.log
identity=$(digest "$code")

for profile in fixed no-fold; do
    cp "$fixtures/$profile.json" inputs.json
    args=$fixtures/$profile-args.json
    printf '{"inputs_sha256":"%s","build_log_sha256":"%s","output_bytes":%s,"output_sha256":"%s"}\n' \
        "$(digest inputs.json)" "$(digest build.log)" "$(wc -c <"$code")" "$identity" >generation.json
    test "$("$bin" verify "$profile" "$prior" "$reports" "$args" .)" = "$identity"
    for file in inputs.json build.log "$code"; do
        cp "$file" saved
        printf ' ' >>"$file"
        reject 'different generation ledger' verify "$profile" "$prior" "$reports" "$args" .
        mv saved "$file"
    done
    sed 's/"output_bytes":[ ]*[0-9]*/"output_bytes":0/' generation.json >bad
    mv bad generation.json
    reject 'different generation ledger' verify "$profile" "$prior" "$reports" "$args" .
    sed 's/Sail 0.19.0/Sail 0.18.0/' "$fixtures/$profile.json" >inputs.json
    reject 'different recipe or inputs' verify "$profile" "$prior" "$reports" "$args" .
done
echo 'Rejected changed inputs, model bytes, build logs, versions and output sizes.'
