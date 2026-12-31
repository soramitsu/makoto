#!/bin/sh
# Run actual unit tests and the selected checked example proposals from
# immutable source closures. A proposal count is not proof coverage.
set -eu
export LC_ALL=C
case $# in
    1|2) all=0 ;;
    3) [ "$3" = --all-examples ] || exit 2; all=1 ;;
    *) echo "usage: $0 ROOT [current|--ports [--all-examples]]" >&2; exit 2 ;;
esac
bin=${BIN:-target/toolchain}
regular=$bin/makoto-seed
checked=$bin/makoto-checked
pkg=$bin/makoto-package
root=$1
mode=${2:-current}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-current.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "$name failed $1" >&2; exit 1; }
case "$mode" in current|--ports) ;; *) exit 2 ;; esac
if [ "$all" = 1 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
    sh "$here/maintainer/build-closure-reader.sh" "$bin" "$tmp"
fi
while read -r group name pin tests proposals; do
    [ "$group" = "$mode" ] || continue
    lock=$root/locks/$name
    dir=$root/makoto/libraries/$name
    if [ "$name" = x25519_dalek ] && [ -f "$root/original-x25519.toml" ]; then
        pin=a7d38319529e59306117b240a508e7f3a4df21fcc9c9740bd067020fa745d0b0
    fi
    [ "$(cat "$lock")" = "makoto-seed/1 sha256:$pin" ] || fail lock
    "$pkg" locked "$dir" "$lock" > "$tmp/source"
    "$pkg" build-locked "$dir" "$lock" > "$tmp/built.c"
    found=$(grep -c '^#\[test\]' "$tmp/source" || :)
    [ "$found" = "$tests" ] || fail tests
    for tool in "$regular" "$checked"; do
        "$tool" < "$tmp/source" > "$tmp/out.c"
        if [ "$tool" = "$regular" ]; then
            cmp "$tmp/out.c" "$tmp/built.c"
        else
            "$pkg" build-checked-locked "$dir" "$lock" > "$tmp/built-checked.c"
            cmp "$tmp/out.c" "$tmp/built-checked.c"
            accepted=$(grep -c '^m_bool admitted=1;' "$tmp/out.c" || :)
            [ "$accepted" -ge "$proposals" ] || fail "only $accepted checked proposals"
        fi
        set -- -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types -pthread
        if [ "$all" = 1 ] && [ "$tool" = "$checked" ]; then
            declared=$("$tmp/check" count "$tmp/source")
            [ "$accepted" = "$declared" ] || fail "$accepted of $declared declared examples"
            set -- "$@" -DMAKOTO_REQUIRE_ALL_EXAMPLES
        fi
        if [ "${SANITIZE:-0}" = 1 ]; then
            set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
        fi
        "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/test"
        "$tmp/test" > "$tmp/${tool##*/}.out"
    done
    cmp "$tmp/makoto-seed.out" "$tmp/makoto-checked.out"
    echo "$mode $name passed $tests tests and $accepted checked proposals."
done <<'PINS'
current iroha_version 76eca3e713a1064932d71da90a8374dcbe3813801530cb172d8bb34441e29a6c 34 194
current iroha_plonk 3ea27650897aa186b31359ebc8b0a926cab1860bb23b69fae6d749d942c2ac73 41 536
current soranet_pq 85f6408e45834fc473263c5ccac71c83e1b490f477b87fee159f521b44723a43 4 38
current iroha_sccp 7547e935c31c373d51896da19709bea557dd96e1e0f788531ed91b2e476e9e40 4 40
current num_bigint 7837a16c1881c427fa1fd75e05558d84c6b9aa7e549f4d93ce2d074e9cccdc91 5 18
current percent_encoding 71152e5b073677cea05f3e5d647e08d25bbfd42cb7b1e70163dcaa4c47df20c3 3 22
current aes_gcm 6839f8b9d61f8b11ea1a894293495c8fcd56f6759361084275e24a8f1fe7fbb6 4 79
current itoa ab8abab965643cec4831f9f7779111020494c84b90de031c2c3b6747506b9de4 2 8
current httparse 8e890e53fdbce92739fdcb21f79c5c3b908aca753ae9406f675c4356416fea05 5 18
current x25519_dalek a0ec99e6b85d80d1dc3b42f2bca90780b0e6af0e32e845d748398fd57b7d6591 0 13
current memchr 2ec73b64b3be0e5fa5159f4d6af0d3bb02f0913dc69c65410f2c7f949c0509f8 2 16
current aes e92600227af6ea4e1db536d9c009b98ce3f98c119cfef9f75ba7806b747542e2 2 16
current iroha_pasta 127fa971766b57d2aab788c8a9405fe72f6b95a839f7494598a260e6eb9ed28c 0 156
current http 141714661e7bb6f350a99bfe629fccda0ca65b2bc74ccf5b21f9bed8485cdb88 2 12
current ivm_abi eff9f2e91687402049ccfcc8e1b02cde31bca457bdc77d56a6246aac3e015d2b 71 316
current tempfile a6193d8c8dddea03b8039b137bb4031dae1eda5266683a756424d13109807a7b 4 7
current hex 879f5f3880c290b7dd9e6bbdddcc43d1f7593b33c0440bf96b824fe85d87fc12 4 6
current norito 302e5abaafc1b5354f2b2c979a20db63f2af42fa8a45cfc72a49083742083862 31 176
current ghash 16aa78f4649b2e8ba06e0e3f8fc6cb491be8b0c95288c6f0d5ab7daa4dec9128 0 18
current chacha20 ad1e7968b3c4458ee214469bd04d070e977cb0b51c0acd0a33e30f4edbd3bf41 2 2
current chacha20poly1305 28c8e74ea266e4991c8ab5cc7acac5be77b174970b1f8a38f661c6c32f092aad 6 51
current poly1305 bc45abb92f174215a6a5728fec96c72ab37f71269ae2948ff46b0c776923f369 0 8
current keccak 2c3d4f51240c80ba36186501784b54129ca5b26b57b9478be3a08fe2cdbd75e6 1 4
current module_lattice bf0a265ea3eb24f4648cde991234c10d7f8949034286efee3784d336b2404b27 2 2
current blake2 0294937d7795457a7658387dc07ed1084c1e71c98482e5ce486bdfd89ebd5392 10 22
current ml_kem ec0d66248b9d16ea36d47a272618d7ac407e2c7d45713df99bb3213a51e5f938 8 26
current ml_dsa aa19d40ca50e72a54f9c94ed757a59395d8ffb2f68520974491f3cbe8fa46df6 9 24
current p256 615fe05c4b989bdc9efa5a4f9848995be0c7ae5b373a072cedf220e6b732c737 8 76
--ports hmac d4555d64cb209923792efcae321d4399b8450949bf06c75bda72859b7e933b9c 12 64
--ports pbkdf2 a68d758345907b4c8ab32dfb09cd3f98186a81013f8179add2ab17d91cb236ec 13 68
--ports totp 042d7b11cc6e600f0ce438c20b5fd55e6da5b7a3de070d6473d0fdd51f5d31e2 14 144
PINS
