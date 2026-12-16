#!/usr/bin/env bash
# Run the scheduler with the two allocator configurations from D-185 and Q-6.
# This harness exercises C runtime behavior. linux_services.rs separately
# checks the actual measured recipe and exact input closure.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$here/../../src
mi=$here/../../vendor/mimalloc
arch=$(uname -m)
case "$arch" in
    aarch64) context=arm64 ;;
    x86_64) context=x86_64 ;;
    *) echo "unsupported architecture $arch" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
clang_dir=$(clang -print-resource-dir)
sys=/usr/lib/$arch-linux-musl
flags=(--no-default-config -target "$arch-unknown-linux-musl" -nostdinc
       -isystem "$clang_dir/include" -isystem "/usr/include/$arch-linux-musl"
       -std=c11 -O3 -fwrapv -fno-strict-aliasing -fstack-clash-protection
       -fno-stack-protector -fno-builtin -fno-pic -fno-pie -Wall -Wextra -Werror)
clang "${flags[@]}" -I"$mi/include" -DMI_STATIC_LIB -DNDEBUG -c "$mi/src/static.c" -o "$out/allocator.o"
clang "${flags[@]}" -c "$src/host_io.c" -o "$out/io.o"
clang "${flags[@]}" -c "$src/host_net.c" -o "$out/net.o"
clang "${flags[@]}" -c "$here/sched_test.c" -o "$out/test.o"
clang "${flags[@]}" -c "$here/env_snapshot.c" -o "$out/snapshot.o"
clang "${flags[@]}" -c "$here/world_inputs.c" -o "$out/world.o"
clang -target "$arch-unknown-linux-musl" -c "$src/rt_switch_$context.S" -o "$out/switch.o"
for allocator in musl mimalloc; do
    defines=()
    extras=()
    if [ "$allocator" = mimalloc ]; then
        defines=(-DMK_MIMALLOC -I"$mi/include")
        extras=("$out/allocator.o")
    fi
    clang "${flags[@]}" "${defines[@]}" -c "$src/rt_sched.c" -o "$out/scheduler.o"
    ld.lld --static --no-undefined --fatal-warnings -z noexecstack \
        "$sys/crt1.o" "$sys/crti.o" "$out"/{io,net,test,switch,scheduler}.o "${extras[@]}" \
        "$sys/libc.a" "$clang_dir/lib/linux/libclang_rt.builtins-$arch.a" "$sys/crtn.o" -o "$out/sched"
    echo "Running $arch with $allocator"
    for probe in snapshot world; do
        ld.lld --static --no-undefined --fatal-warnings -z noexecstack \
            "$sys/crt1.o" "$sys/crti.o" "$out"/{io,net,switch,scheduler}.o "$out/$probe.o" "${extras[@]}" \
            "$sys/libc.a" "$clang_dir/lib/linux/libclang_rt.builtins-$arch.a" "$sys/crtn.o" -o "$out/$probe"
        "$out/$probe"
    done
    "$out/sched" 2 256 all
done
