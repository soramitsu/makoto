#!/usr/bin/env bash
# Build and run the C test harness of the Makoto host runtime: the scheduler tests
# (tests/runtime), the host-contract conformance suite and TLS tests
# (tests/host_contracts), in three builds: plain, AddressSanitizer with
# UndefinedBehaviorSanitizer, and ThreadSanitizer. On an arm64 Mac with Rosetta, the plain
# scheduler tests also run as x86-64 to exercise rt_switch_x86_64.S.
#
#   tests/runtime/run.sh [OUT_DIR]
#
# Environment: MAKOTO_OPENSSL_PREFIX (default /opt/homebrew/opt/openssl@3 on macOS, /usr
# elsewhere) holds include/ and lib/libssl.a, lib/libcrypto.a. With no override
# on Linux, use pkg-config for the multiarch directory and private dependencies.
# CC (default clang).
# Optional MAKOTO_BLST_PREFIX holds include/blst{,_aux}.h and lib/libblst.a for BLS.
# Tests bind loopback ports only (port 0) and start no processes that outlive them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$here/../../src
contracts=$here/../host_contracts
out=${1:-$(mktemp -d "${TMPDIR:-/tmp}/mk-rt-test.XXXXXX")}
mkdir -p "$out"
cc=${CC:-clang}
case "$(uname -s)" in
    Darwin) openssl=${MAKOTO_OPENSSL_PREFIX:-/opt/homebrew/opt/openssl@3}; host=macos ;;
    *) openssl=${MAKOTO_OPENSSL_PREFIX:-/usr}; host=linux ;;
esac
case "$(uname -m)" in
    arm64|aarch64) native=arm64 ;;
    x86_64) native=x86_64 ;;
    *) echo "unsupported architecture $(uname -m)" >&2; exit 2 ;;
esac

warn=(-std=c11 -Wall -Wextra -Werror -Wshadow -fwrapv -fno-strict-aliasing -g)
[ "$host" = linux ] && warn+=(-fstack-clash-protection)
runtime=("$src/rt_sched.c" "$src/host_io.c" "$src/host_net.c")
ssl=(-I"$openssl/include")
contract_flags=(-DMK_OPENSSL -DMK_TLS -DMK_RT_TESTING "${ssl[@]}")
libdir=$openssl/lib
private=()
if [ "$host" = linux ] && [ -z "${MAKOTO_OPENSSL_PREFIX:-}" ]; then
    libdir=$(pkg-config --variable=libdir openssl)
    # Some static distributions enable compression support. Keep the two
    # OpenSSL archives explicit even if shared objects are installed as well.
    libs=$(pkg-config --static --libs-only-l openssl)
    for lib in $libs; do
        case "$lib" in -lssl|-lcrypto) ;; *) private+=("$lib") ;; esac
    done
fi
contract_libs=("$libdir/libssl.a" "$libdir/libcrypto.a" "${private[@]}")
if [ -n "${MAKOTO_BLST_PREFIX:-}" ]; then
    blst=$MAKOTO_BLST_PREFIX
    for file in include/blst.h include/blst_aux.h lib/libblst.a; do
        [ -f "$blst/$file" ] || { echo "missing MAKOTO_BLST_PREFIX file: $blst/$file" >&2; exit 2; }
    done
    contract_flags+=(-DMK_BLS -I"$blst/include")
    contract_libs+=("$blst/lib/libblst.a")
    echo "BLS enabled with $blst"
else
    echo "BLS skipped: set MAKOTO_BLST_PREFIX to enable blst checks"
fi
threads=()
[ "$host" = linux ] && threads=(-pthread -ldl)

# build NAME ARCH VARIANT SOURCES... -- EXTRA FLAGS
build() {
    local name=$1 arch=$2 variant=$3; shift 3
    local flags=() target=()
    case $variant in
        plain) flags=(-O2) ;;
        asan) flags=(-O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer) ;;
        tsan) flags=(-O1 -fsanitize=thread -fno-omit-frame-pointer) ;;
    esac
    [ "$host" = macos ] && target=(-arch "$arch")
    local exe="$out/$name-$arch-$variant"
    "$cc" "${warn[@]}" "${flags[@]}" "${target[@]}" "$@" "$src/rt_switch_$arch.S" -o "$exe" "${threads[@]}" || return $?
    echo "$exe"
}

# run LABEL TIMEOUT_S COMMAND...: the command must exit 0 within the time limit.
run() {
    local label=$1 limit=$2; shift 2
    local start=$SECONDS
    if ! "$here/../host_contracts/limit.sh" "$limit" "$@" > "$out/$label.log" 2>&1; then
        echo "FAIL $label (see $out/$label.log)"; tail -20 "$out/$label.log"; exit 1
    fi
    echo "pass $label ($((SECONDS - start)) s)"
}

# expect_signal LABEL COMMAND...: the command must die of SIGSEGV or SIGBUS.
expect_signal() {
    local label=$1; shift
    # SIGBUS is 7 on Linux and 10 on macOS. On Linux 10 means SIGUSR1.
    local bus segv
    bus=$(kill -l BUS)
    segv=$(kill -l SEGV)
    set +e
    "$@" > "$out/$label.log" 2>&1
    local rc=$?
    set -e
    if (( rc != 128 + segv && rc != 128 + bus )); then
        echo "FAIL $label: exit status $rc, expected death by SIGSEGV or SIGBUS"; exit 1
    fi
    echo "pass $label (status $rc)"
}

sched_sources=("${runtime[@]}" "$here/sched_test.c")
contract_sources=("$src/rt_sched.c" "$src/host_io.c" "$src/host_net.c" "$src/host_crypto.c" "$contracts/contracts.c")

for variant in plain asan tsan; do
    exe=$(build snapshot "$native" "$variant" "${runtime[@]}" "$here/env_snapshot.c")
    run "snapshot-$variant" 120 "$exe"
    exe=$(build world "$native" "$variant" "${runtime[@]}" "$here/world_inputs.c")
    run "world-$variant" 120 "$exe"
    exe=$(build sched "$native" "$variant" "${sched_sources[@]}")
    stack=256
    [ "$variant" != plain ] && stack=1024
    for workers in 1 2 8; do
        run "sched-$variant-w$workers" 1800 "$exe" "$workers" "$stack"
    done
    run "sched-$variant-abandon" 300 "$exe" 4 "$stack" abandon
    set +e; "$exe" 2 "$stack" exit-code > /dev/null 2>&1; rc=$?; set -e
    [ $rc -eq 42 ] || { echo "FAIL sched-$variant-exit-code: $rc"; exit 1; }
    echo "pass sched-$variant-exit-code"

    exe=$(build contracts "$native" "$variant" "${contract_flags[@]}" \
          "${contract_sources[@]}" "${contract_libs[@]}")
    # Generous limits: the suite is I/O-bound and sanitizers slow it several times over.
    run "contracts-$variant-thread" 5400 "$exe" thread
    run "contracts-$variant-tasks" 5400 "$exe" tasks
done

exe=$(build sched "$native" plain "${sched_sources[@]}")
expect_signal guard-small "$exe" 1 256 guard-small
expect_signal guard-big "$exe" 1 256 guard-big

if [ "$host" = macos ] && [ "$native" = arm64 ] && arch -x86_64 /usr/bin/true 2>/dev/null; then
    exe=$(build sched x86_64 plain "${sched_sources[@]}")
    for workers in 1 4; do run "sched-x86_64-w$workers" 1800 arch -x86_64 "$exe" "$workers" 256; done
    expect_signal guard-small-x86_64 arch -x86_64 "$exe" 1 256 guard-small
fi
# The Linux branches (epoll, eventfd, futex, getrandom), compiled but neither linked nor run:
# with an Android NDK when one is installed (bionic headers, not the musl of the Linux
# recipes). MAKOTO_NDK_BIN names its toolchain bin directory.
ndk=${MAKOTO_NDK_BIN:-$HOME/Library/Android/sdk/ndk/30.0.16248370/toolchains/llvm/prebuilt/darwin-x86_64/bin}
if [ "$host" = macos ] && [ -x "$ndk/aarch64-linux-android30-clang" ]; then
    for t in aarch64:arm64 x86_64:x86_64; do
        triple=${t%%:*} arch=${t##*:}
        for unit in "rt_sched.c" "host_io.c" "host_io.c -DMK_OPENSSL" "host_net.c" "host_net.c -DMK_TLS" \
                    "host_crypto.c" "rt_switch_$arch.S"; do
            set -- $unit; file=$1; shift
            "$ndk/$triple-linux-android30-clang" "${warn[@]}" -O2 -fno-builtin "${ssl[@]}" "$@" \
                -c "$src/$file" -o "$out/linux-$triple-${file%.*}.o" ||
                { echo "FAIL linux-compile $triple $unit"; exit 1; }
        done
        echo "pass linux-compile-$triple (NDK bionic headers; not linked, not run)"
    done
fi
echo "all runtime harness runs passed; logs in $out"
