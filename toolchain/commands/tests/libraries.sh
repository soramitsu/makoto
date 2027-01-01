# The approval of a checked build names the installed libraries that it links
# and the headers that its host runtime reads, by their content. What
# MAKOTO_BLST_PREFIX says decides where blst is read, not which bytes count.
# The programs and what has to hold are those of
# `checked_build_approvals_bind_the_host_libraries` in
# crates/kamotsu/tests/replace_and_approval.rs at revision ffcb95ce7.
# The digests are those of the OpenSSL and the SDK of this machine, so the
# transcript says which of them are equal and not what they are.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1 ELAN_HOME="$work/no-elan"
openssl=/opt/homebrew/opt/openssl@3
if [ "$(uname -s)-$(uname -m)" != Darwin-arm64 ] || [ ! -f "$openssl/lib/libcrypto.a" ] || [ ! -f "$openssl/include/openssl/evp.h" ]; then
    echo "libraries.sh: this part needs macOS on arm64 and OpenSSL 3 in $openssl" >&2
    exit 1
fi

quiet() { # PREFIX ARGUMENT ...
    MAKOTO_BLST_PREFIX=$1
    export MAKOTO_BLST_PREFIX
    shift
    step=$((step+1))
    status=0
    "$tool" --message-format json "$@" > "$log/$step.out" 2> "$log/$step.err" || status=$?
}
planned() { # PREFIX PACKAGE ARGUMENT ...
    prefix=$1 from=$2
    shift 2
    quiet "$prefix" --package "$from" plan --resolve-tools "$@"
    [ "$status" -eq 0 ] || note "plan $* ended with $status"
}
# One value in the `host_libraries` of the last plan.
host() {
    awk -v want="$1" '{
        at = index($0, "\"host_libraries\":{")
        if (!at) next
        s = substr($0, at)
        if (!match(s, /"status":"[^"]*"/)) next
        s = substr(s, 1, RSTART + RLENGTH - 1)
        if (want == "status") print substr(s, RSTART + 10, RLENGTH - 11)
        else if (want == "names") { while (match(s, /"name":"[^"]*"/)) { printf "%s ", substr(s, RSTART + 8, RLENGTH - 9); s = substr(s, RSTART + RLENGTH) } print "" }
        else if (want == "operations") { if (match(s, /"operations":\[[^]]*\]/)) print substr(s, RSTART + 13, RLENGTH - 13) }
        else if (match(s, "\"" want "\":\"[^\"]*\"")) { s = substr(s, RSTART, RLENGTH - 1); sub(/^"[^"]*":"/, "", s); print s }
    }' "$log/$step.out"
}
recorded() { sed -n "s/.*\"$1\":\"\\([^\"]*\\)\".*/\\1/p" "$2"; } # MEMBER FILE
same() { if [ -n "$2" ] && [ "$2" = "$3" ]; then note "the same $1"; else note "not the same $1"; fi; }
says() { for words do if grep -qF -- "$words" "$log/$step.out"; then note "  it says: $words"; else note "  it does not say: $words"; fi; done; }
matched() { grep -o '"matched":[a-z]*' "$log/$step.out" | head -1; }
built() { if grep -q 'front end checked\|native witnesses\|native code generated' "$log/$step.out" || [ -e app/target/debug ]; then note '  something was built'; else note '  nothing was built'; fi; }
blst() { # DIRECTORY ARCHIVE
    file "$1/include/blst.h" '#include "blst_aux.h"'
    file "$1/include/blst_aux.h" '/* aux */'
    file "$1/lib/libblst.a" "$2"
}

profile=makoto-linear/3
package app app -
file app/src/main.mkt 'fn main() -> u8 uses io {
    let scalar = [1u8; 32];
    let dst = [100u8];
    let aug = [97u8];
    let message = [98u8, 99u8];
    let mut signature = [0u8; 96];
    let signed = os_bls_sign(&scalar, &message, 2, &dst, &aug, &mut signature);
    0
}'
package clock clock -
file clock/src/main.mkt 'fn main() -> u8 uses io {
    let now = os_unix_seconds();
    0
}'

note 'The same bytes under two prefixes'
first=$work/first second=$work/elsewhere/second
blst "$first" 'archive one'
blst "$second" 'archive one'
planned "$first" app
check=$(approval check) build=$(approval build) place=$(host location) headers=$(host runtime_headers)
note "$(host status), libraries $(host names)for $(host operations)"
same 'approval of the build and of the native tests' "$build" "$(approval 'test --native')"
planned "$second" app
same location "$place" "$(host location)"
same 'approval of the checks' "$check" "$(approval check)"
same 'approval of the build' "$build" "$(approval build)"
same 'runtime headers' "$headers" "$(host runtime_headers)"
planned "$first" app --release
release=$(approval 'build --release')
note "a release: $(host status)"
quiet "$first" --package app plan --emit "$work/build.json" --for build
same 'runtime headers in the record' "$headers" "$(recorded host_runtime build.json)"

note 'A header of blst that includes one more header of the SDK'
blst including 'archive one'
file including/include/blst.h '#include <fnmatch.h>
#include "blst_aux.h"'
planned "$work/including" app
same 'runtime headers' "$headers" "$(host runtime_headers)"
same 'approval of the build' "$build" "$(approval build)"
same 'approval of the checks' "$check" "$(approval check)"

note 'A program with one operation that needs no library, and no such prefix'
planned "$work/nowhere" clock
note "$(host status), libraries $(host names)for $(host operations)"
timed=$(host runtime_headers) clocked=$(approval build)
same 'runtime headers as with the signature' "$headers" "$timed"
quiet "$work/nowhere" --package clock plan --emit "$work/clock.json" --for build
same 'runtime headers in the record' "$timed" "$(recorded host_runtime clock.json)"
grep -q host_libraries clock.json || note 'the record has no host libraries'
planned "$work/nowhere" clock --release
note "a release: $(host status)"
edit clock/src/main.mkt 'os_unix_seconds()' 7u8
planned "$work/nowhere" clock
note "without the operation: $(host status)"
same 'approval of the build' "$clocked" "$(approval build)"
quiet "$work/nowhere" --package clock plan --emit "$work/plain.json" --for build
note "its record has $(sed 's/.*"native":{\([^}]*\)}.*/\1/' plain.json | grep -o '"[a-z_]*":' | tr -d '\n')"

note 'Another archive under the second prefix'
file "$second/lib/libblst.a" 'archive two'
planned "$second" app
other=$(approval build)
same 'approval of the checks' "$check" "$(approval check)"
same 'approval of the build' "$build" "$other"
same 'approval of that build and of the native tests' "$other" "$(approval 'test --native')"
planned "$second" app --release
same 'approval of the release' "$release" "$(approval 'build --release')"
for words in build 'test --native'; do
    # shellcheck disable=SC2086
    quiet "$second" --package app $words --expect-plan "$build" --plan-file build.json
    note "$words under the old approval: $status, $(matched), $(grep -o '"changes":\[[^]]*\]' "$log/$step.out" | grep -o '"input":' | wc -l | tr -d ' ') change"
    says '"code":"K0007"' 'refused before building' 'host library blst lib/libblst.a' 'first affects native'
    built
done

note 'A prefix without the library'
mkdir empty
quiet "$work/empty" --package app build --expect-plan "$build"
note "build under the old approval: $status"
says '"code":"K0007"' 'is incomplete' 'host libraries and host runtime headers of the checked native build' 'never replaced by null'
built
planned "$work/empty" app
same 'approval of the checks' "$check" "$(approval check)"
note "the libraries are $(host status), the approval of the build is '$(approval build)'"

note 'The approved bytes again, under both prefixes'
file "$second/lib/libblst.a" 'archive one'
for prefix in "$first" "$second"; do
    quiet "$prefix" --package app build --expect-plan "$build"
    note "build: $(matched)"
done
quiet "$first" --package app check --expect-plan "$check"
note "check: $(matched)"
