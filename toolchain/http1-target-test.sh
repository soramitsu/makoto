#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope includes h1_target and h1_bytes. The other eight modules are input-bound only.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/http1"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:8137a7ba7e1249c59b2654a8af54dc68aafc875ee96f7364d0ad0fde5ca6bab4\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/http1-target.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-target.qualification"
sed 's/^imports h1_target/through h1_target/' "$pin" > "$tmp/broader"
reject "$tmp/input" "$tmp/broader" "not a resolver prefix"
sed 's/^imports h1_target/imports h1_bytes/' "$pin" > "$tmp/narrow"
reject "$tmp/input" "$tmp/narrow" "smaller closure"

# Files outside the selected imports are also bound by the input digest.
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed imported implementation"
sed 's/let l: i64 = request_line/let changed: i64 = request_line/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "changed unrelated module"
sed '/^#file h1_target$/,/^#/ s/    found$/    assert found >= 0; found/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/8
imports h1_target
input ffc2a15bcafefd054858cccb0f74632ee9a4c46f99f8f76f52496de9485b1a92
statements 09ad595a5ac749cfbc55ad83a93f11aa7228cfa54d2092ee21b000da28999e83
count 309
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/8\nimports h1_target\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse skip_output '/^#file h1_target$/,/^#/ s/        w += 1;/        w += 2;/' \
    36c844a842aa9cec069054dc4a46d210507f0ea7ec924070c5672dbaa817f1ae \
    f32dffe50f93801e9e47009dc492d680d7c24eb3611bf8b3dc5bdbcb6d4c1ee2 308
refuse overwrite 's/        out\[w\] = v;/        out[w] = v; if out.len() > 1 { out[1] = v; }/' \
    75a0acf0901d7ce493898ff170706711f557f189930be0f8aab9d0f2a25a2d54 \
    3502d302ae56482a344b4034ebb9c1f98a2466655d4ea6ba4b7653f5cf1f3181 309
refuse extra_capture 's/            n += 1;/            n += 2;/' \
    41165d9fdef61d09ad69981753ab4d173ca12e1b3526ba659c5e195a0a30e062 \
    204df3d7cc2e1acaf97e5be15a897e5b066061ee38b1e9f9b22a5b07f24d403c 308
refuse stall_route '/^pub fn route_match(/,/^}$/s/            \([ip]\) += 1;/            \1 += 0;/' \
    8e44ebdbab73db62dee96fe36d920a34891de863ee671909f23fbcfe5fece6aa \
    5f9ca8dcc2d54bbf92610cc99af7e0c6c39be05e8f65dd4d15b0f4d3d3716837 308
refuse bad_capture_example 's/\[1, 2\]) != 2;/[1, 2]) != 1;/' \
    a42d886f214f4206b80e41517a0b1258f7a3c1c35dcf6214159c16bda2a29df2 \
    cbc081a0821197b0a87cbc302e4429faabb2e943e3818c6f9606b3f7bbc44075 308
refuse too_negative 's/true, false, false) == E_PCT;/true, false, false) == -45;/' \
    485c5fe5c565a62e9066c23ea7ad6ab246fcc4fb43d9ed83192bbea9681baa93 \
    39052b7c1d35e8448524960d9c049afce528e93a20843718179b095d28dcf971 308
refuse magnitude 's/\[0, 0\]) == -1;/[0, 0]) == -9223372036854775809;/' \
    9817733d95bb072329b43580116bfba73bac396e3ae40eb5857d3936d8cca6d7 \
    bb9b4dfeda183bee7555c398ecf1a929fa3ab0cdacba1c70a87396ecd7f44d1e 308
refuse scope 's/^use h1_bytes::TARGET_BYTE;/use h1_target::TARGET_BYTE;/' \
    2df662ee662bd542561674c56eea0987700890d8f4445f1b43744be13ab54835 \
    bb9b4dfeda183bee7555c398ecf1a929fa3ab0cdacba1c70a87396ecd7f44d1e 308
echo 'HTTP/1 target import closure and mutation controls passed.'
