#!/bin/sh
# Check the Windows process hosts with modeled external tools. The Makoto
# checkers and OpenSSL are real. Lean and every Windows program are stand-ins,
# so this proves nothing about a module and nothing about Windows itself.
# CLANG selects a compiler for the checks of the actual service objects.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
root=$(CDPATH='' cd -- "$win/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/windows-host.XXXXXXXX")
finished=''
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
if [ "$#" != 0 ]; then echo "usage: $0" >&2; exit 2; fi
export MAKOTO_WINDOWS_TOOLS="${MAKOTO_WINDOWS_TOOLS:-$tmp/tools}"
build() {
    mkdir -p "$MAKOTO_WINDOWS_TOOLS"
    if [ ! -x "$MAKOTO_WINDOWS_TOOLS/$1" ]; then
        sh "$win/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$win/$1" "$MAKOTO_WINDOWS_TOOLS/$1" >&2 || return 1
    fi
    printf '%s\n' "$MAKOTO_WINDOWS_TOOLS/$1"
}
cases=${MAKOTO_PE_CASES:-$(build pe_cases)}
histories=${MAKOTO_IO_CASES:-$(build io_cases)}
driver=${MAKOTO_SCHEDULER_CASES:-$(build scheduler_cases)}
MAKOTO_IO_EXPECTATIONS=${MAKOTO_IO_EXPECTATIONS:-$(build io_expectations)}
export MAKOTO_PE_CASES="$cases" MAKOTO_SCHEDULER_CASES="$driver" MAKOTO_IO_EXPECTATIONS
cd "$tmp"

# Bash 3.2 would leave with status 0 in the first four cases.
cat >early <<'EOF'
set -eu
win=$1
. "$win/host/common.sh"
unset absent
inner() { echo "$absent"; }
case $2 in
    unset) echo "$absent" ;;
    required) : "${absent:?}" ;;
    syntax) . "$3" ;;
    stop) exit 0 ;;
    prefixed) prefixed 'check failed: ' inner ;;
    worker) jobs=1; pool 1 inner ;;
esac
finished=yes
EOF
echo 'if true; then' >broken
for end in unset required syntax stop prefixed worker; do
    if sh ./early "$win" "$end" "$tmp/broken" >partial 2>error; then
        echo "accepted a host command that ended early by $end" >&2
        exit 1
    fi
done
sh ./early "$win" none "$tmp/broken"
echo 'Refused six early ends of a host command.'

# refuse STATUS LAST-LINE COMMAND... permits earlier lines on stderr.
refuse() {
    wanted=$1 reason=$2 status=0
    shift 2
    "$@" >partial 2>error || status=$?
    if [ "$status" != "$wanted" ] || [ "$(tail -n 1 error)" != "$reason" ]; then
        echo "expected status $wanted and '$reason' from $*, got $status" >&2
        cat error >&2
        exit 1
    fi
}
same() { if [ "$1" != "$2" ]; then echo "expected '$2', got '$1'" >&2; exit 1; fi; }
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }

# The complete order of Lean calls and every generated source must equal
# the audit issued by the replaced Python host for the same image and Core.
# Compare the staged models with the checkout instead of pinning them here.
mkdir lean
for name in lean leanchecker; do ln -s "$here/lean_model.sh" "lean/$name"; done
export LEAN_MODEL_LOG="$tmp/calls"
echo '{}' >empty
"$cases" empty >images
reader() {
    arch=$1
    shift
    : >calls
    env PATH="$tmp/lean:$PATH" "$@" sh "$win/refine.sh" reader "$arch" --image "image.$arch" \
        --core "$win/projection/example.json" --bound 1 --jobs 1
}
for arch in x86_64 aarch64; do
    jq -j --arg arch "$arch" '.[$arch].imports_0' images | xxd -r -p >"image.$arch"
    reader "$arch" env >report
    printf "$arch checked %s/32 reader batches\n" 8 16 24 32 >expected
    echo "$arch reader translation checked for all byte streams, at most 1 reads, 1 branches, 32 batches" >>expected
    cmp expected report
    while read -r tool first rest; do
        source=${rest% *} source=${source##* }
        case $source in CoreJson.lean) staged=$root/formal/lean/audit/NativeProof/$source ;; *) staged=$win/$source ;; esac
        if [ "$tool" = lean ] && [ -f "$staged" ]; then
            same "${rest##* }" "$(digest "$staged")"
            rest=${rest% *}
        fi
        printf '%s %s %s\n' "$tool" "$first" "$rest"
    done <calls >"log.$arch"
    same "$(grep -c '^lean ' "log.$arch") $(grep -c '^leanchecker ' "log.$arch")" '49 49'
done
same "$(digest log.x86_64)" 88af495199f5abed521ee6ee02892d077e3a071d52035dda499640ca0566e402
same "$(digest log.aarch64)" 8b0ff78e0d1e05aa81f7331b850a7f68a6f0d90ccf1e94ee60aa6074fa035be4
refuse 1 'invalid reader plan or proof inputs' reader x86_64 LEAN_MODEL_OMIT=translation
refuse 1 'Batch3.lean:1:0: error: modeled failure' reader x86_64 LEAN_MODEL_ERROR=Batch3.lean
grep -Fxq 'Batch3 failed Lean checking' error
refuse 1 'leanchecker refused ReaderProof' reader x86_64 LEAN_MODEL_REPLAY=ReaderProof
echo 'Matched 98 modeled Lean calls on each target and refused three failed modules.'

# Verify detached signatures with fresh keys. The policy needs two of the
# three reviewers, and both of the supplied signatures must be valid.
# shellcheck disable=SC1091,SC2154
OPENSSL=$(. "$here/common.sh"; . "$here/approval.sh"; find_openssl; printf '%s' "$ssl"; finished=yes)
export OPENSSL
printf 'reviewed specification' >subject
pin=$({ printf 'makoto.review.v1\0'; cat subject; } | shasum -a 256 | cut -d ' ' -f1)
for name in a b c; do
    "$OPENSSL" genpkey -algorithm ED25519 -out "$name.key"
    "$OPENSSL" pkey -in "$name.key" -pubout -outform DER | tail -c 32 | xxd -p -c 64 >"$name.id"
    "$OPENSSL" pkeyutl -sign -rawin -inkey "$name.key" -in subject -out "$name.sig"
done
printf '[specification]\nreview_attestations = 2\nreviewers = ["ed25519:%s", "ed25519:%s", "ed25519:%s"]\n' \
    "$(cat a.id)" "$(cat b.id)" "$(cat c.id)" >policy.toml
jq -cn --rawfile policy policy.toml \
    '["console","crypto","echo","files","gate","tls"]|map({(.):($policy+"# "+.+"\n")})|add' >policies
signatures() {
    for pair do
        jq -cn --arg pin "$pin" --arg key "$(cat "${pair%:*}.id")" --arg sig "$(xxd -p -c 200 "${pair#*:}.sig")" '{($pin):{($key):$sig}}'
    done | jq -cs 'reduce .[] as $row ({}; .*$row)'
}
record() {
    MAKOTO_WINDOWS_POLICIES=$(cat policies) MAKOTO_WINDOWS_SIGNATURES=$1 sh "$win/approval.sh" record mask subject
}
record "$(signatures a:a c:c)" >accepted
jq -jr .console policies >console.toml
jq -e --arg pin "sha256:$pin" --arg policy "$(digest console.toml)" --rawfile a a.id --rawfile c c.id \
    '.=={subject:$pin,policy_sha256:$policy,required:2,reviewers:([$a,$c]|map(rtrimstr("\n"))|sort)}' accepted >/dev/null
refuse 1 'invalid signature for trusted reviewer' record "$(signatures a:a c:b)"
refuse 1 'invalid signature for trusted reviewer' record "$(signatures a:c b:b)"
refuse 1 'invalid Windows review policy or detached signatures' record "$(signatures a:a)"
grep -Fxq 'reviewer quorum not met' error
refuse 1 'production needs independent operator policies and signatures' record ''
echo 'Verified two of three Ed25519 reviewers and refused exchanged, foreign and missing signatures.'

# Run the complete scheduler probe on modeled Windows programs. Check
# their order and refuse each wrong history, file, status and walk result.
printf '{"mode":"files"}' >request
"$MAKOTO_IO_EXPECTATIONS" request >files
printf '{"mode":"histories"}' >request
"$MAKOTO_IO_EXPECTATIONS" request >rows
{ printf '{"files":'; cat files; printf ',"histories":'; cat rows; printf '}'; } >request
"$histories" request >io.json
mkdir -p model/bin
( cd model && "$driver" histories "$tmp/io.json" )
cp files model/files
cp "$here/windows_model.sh" model/bin/model
for name in uname cygpath cmd.exe clang.exe lld-link.exe; do cp model/bin/model "model/bin/$name"; done
export MODEL="$tmp/model"
probe() {
    arch=$1
    shift
    : >model/log
    env PATH="$tmp/model/bin:$PATH" MODEL_MACHINE=34404 "$@" sh "$win/scheduler.sh" --architecture "$arch" \
        --clang "$tmp/model/bin/clang.exe"
}
probe x86_64 env >report
cat >expected <<'END'
NTFS walk passed 22 paths in both modes
x86_64 Windows scheduler matched eight transfer and four DNS histories, passed directory flush controls
NTFS publication passed eight abrupt termination points and two flush failures
END
cmp expected report
{
    printf 'clang.exe %s\n' 'runtime.c runtime.obj' 'stack.S stack.obj' 'observer.c observer.obj'
    printf 'lld-link.exe /lib %s.lib\n' kernel32 shell32 observer
    echo 'lld-link.exe /machine:x64 observer.exe'
    printf 'clang.exe %s\n' 'runtime.c runtime.obj' 'stack.S stack.obj' 'scheduler.c scheduler.obj'
    printf 'lld-link.exe /lib %s.lib\n' kernel32 services ntdll shell32 advapi32 ws2_32 bcrypt probe
    echo 'lld-link.exe /machine:x64 scheduler.exe'
    echo 'cmd.exe /d /c mklink /J junction real'
} >expected
cmp expected model/log
failed='scheduler check failed:'
refuse 1 "$failed aarch64 is not the native Windows architecture" probe aarch64
refuse 1 "$failed unexpected scheduler history" probe x86_64 MODEL_HISTORY=invalid0
refuse 1 "$failed unexpected Windows I/O observation" probe x86_64 MODEL_WALK=1
refuse 1 "$failed clang did not compile runtime.c" probe x86_64 MODEL_FAILURE=clang.exe
refuse 1 "$failed mklink failed" probe x86_64 MODEL_FAILURE=cmd.exe
for fault in MODEL_COPY=4 MODEL_COPY=9 MODEL_EXTRA=2 MODEL_OFFSET=1; do
    if probe x86_64 "$fault" >partial 2>error; then echo "accepted $fault" >&2; exit 1; fi
    tail -n 1 error | grep -Eq "^$failed unexpected publication at cut [0249] with status 2000[1-9]: "
done
echo 'Matched the modeled probe and refused nine wrong Windows observations.'

if [ -z "${CLANG:-}" ]; then
    echo 'Skipped the service objects. Set CLANG to a Clang that targets Windows to check them.'
    finished=yes
    exit 0
fi
# Compile the real services and the observer. No Windows program runs here.
for arch in x86_64 aarch64; do
    sh "$win/scheduler.sh" clocks --architecture "$arch" --clang "$CLANG"
    sh "$win/scheduler.sh" machine --architecture "$arch" --clang "$CLANG"
    "$CLANG" --no-default-config "--target=$arch-pc-windows-msvc" -nostdinc -ffreestanding -fno-strict-aliasing \
        -O3 -Wall -Wextra -Werror -I "$root/crates/makoto-cgen/src/recipe/windows/include" \
        -I "$root/crates/makoto-cgen/src/recipe/windows" -I "$root/crates/makoto-cgen/src" \
        -c "$here/observer.c" -o "observer.$arch.obj"
done
echo 'Compiled the observer and matched the service objects on both targets.'
finished=yes
