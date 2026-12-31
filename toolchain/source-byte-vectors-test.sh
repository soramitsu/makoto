#!/bin/sh
# Exercise scoped imports of the original bytes sources. The archive
# digests and changed goal hashes come from the independent S0 observer.
set -eu
export LC_ALL=C
test "$#" = 3
derive=$1
driver=$2
standard=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-vectors.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

# Immutable byte slices with a unit result have no result-domain
# conjunct. Check the old example identity before the vector cases.
cat > "$work/unit" <<'MKT'
mod checks;
fn main() {}

#file checks
pub fn check(xs: &[u8]) {}

#spec checks
pub fn check(xs: &[u8])
    ensures xs.len() <= 67108864;

example check(b"abc");
MKT
"$derive" inventory-full "$work/unit" > "$work/unit.archive"
test "$(digest < "$work/unit.archive")" = 7fbb9b95a5a85f2e1ba5f5f0a6125de763a56adb343c9298ca875cd573b86abd
"$derive" replay-stream "$work/unit" > "$work/unit.stream"
grep -Fx 'makoto-stream-replay/1 3 sha256:e6fdca055c66178063b9a9b575b3d28dfc037a8ecc894ff224b9bfa950a8afa3' "$work/unit.stream" > /dev/null
sed 's/67108864/2/' "$work/unit" > "$work/false"
for mode in inventory-full replay-stream; do
    reject 1 "$mode" "$work/false"
    grep -q '^Cannot establish checks::' "$work/err"
done

pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
sed -n '/^lemma concat_length(/,/^{}/p' "$standard/bytes.proof.mkt" > "$pkg/src/test.proof.mkt"
test -s "$pkg/src/test.proof.mkt"

prepare() {
    "$driver" lock "$pkg" > "$work/lock"
    "$driver" locked "$pkg" "$work/lock" > "$work/input"
    "$driver" source "$pkg" | cmp - "$work/input"
    grep -Fx '#proof test' "$work/input" > /dev/null
    printf 'makoto-source-payload/2 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$(digest < "$work/input")" "$1" "$count" > "$work/expected"
}

for item in copy concat; do
    printf 'mod test;\nuse test::%s;\nfn main() {}\n' "$item" > "$pkg/src/main.mkt"
    # Keep the selected implementation, its dependencies and all its
    # examples. The declarations start with pub fn and end at ;.
    for ext in mkt spec.mkt; do
        awk -v name="$item" -v ext="$ext" '
            /^pub fn / {
                take = index($3, name "(") == 1 || (name == "copy" && $3 ~ /^append\(/)
            }
            take {
                print
                if ((ext == "mkt" && $0 == "}") || (ext == "spec.mkt" && /;$/)) {
                    print ""
                    take = 0
                }
            }
            /^example / && index($2, name "(") == 1 {print}
        ' "$standard/bytes.$ext" > "$pkg/src/test.$ext"
    done
    case "$item" in
        copy)
            count=18
            method=1254
            failure='test::copy#s12.postcondition.1'
            archive=23ad3ba1bf539f8a3abd2f31ab20a8644658b3137024872a18636088c1840370
            changed=b3b5689d9ab1fd460c7bcdbd7a11a74182602c657e65409f0b67b7804013af09
            cat > "$work/goals" <<'HASHES'
11 sha256:290a56301fd15e3f3626a41c6e8c18f9e6b17432fa836d04c54d238b0453044f
12 sha256:78592ff103af22e9c9984fb602279fcd487f0d66d502f402493d3ba81d5cbe4f
14 sha256:e6e4d101793d4d0c8a6f88f402f884246c36396ebdff371732a1e79ef80b025d
16 sha256:fb33de4e16796075e91b5e5f2acbcb425d3877135c3714a94c681f2c1412196a
18 sha256:d43cb99f24f2c80492fa87349de375806a99104f394fc6cce53c17d778919097
HASHES
            ;;
        concat)
            count=19
            method=1255
            failure='test::concat#s25.postcondition.1'
            archive=f1cc2813da311bc85ba2b322baa9a5210b5c4f0ff8ded40e2aa7a4bd5fc70fb5
            changed=cf6c7902c5bc63ed3477ca7e7a4ae4fcaea2cf4db573b4525b95126ef20aac56
            cat > "$work/goals" <<'HASHES'
3 sha256:029ab2570d85600d42ac6f4d80fb13978f8c9ba18a273a8e2f5d9097ed2717f8
5 sha256:724b6d97a1200a41224dca4d53148cdc58fd5908aeb89434b8bcd298b109f1ff
9 sha256:1864993d656daead295921940c57e276ce342bb05e58bd678eda02f7e882d0df
11 sha256:816338b3d2081a97112a69151d19c9610756d6aa6448288b12b7ca5a1453a1b5
13 sha256:64a186b4c6e1480568906022c300a26517ae670e03035f37d36a31687e3a8445
15 sha256:962dce5bd7e314bc94d8221141c6f25ac9d3193dc42cea94c40954a77d1911f7
17 sha256:f57a3292ebe54a6783d64885d698eafabbd7c3e2f28a65f489e1e6125b63885d
19 sha256:f8ea172fb32a0ae613c78b9a1986c8f2e015dbeddc2a03f6730a5dfd7cf1e795
HASHES
            ;;
    esac
    prepare "$archive"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/pin"
    cmp "$work/expected" "$work/pin"
    "$derive" issue-payload-v2 "$pkg" "$work/pin" > "$work/wire"
    for n in 1242 1253 "$method"; do grep -q '"method":'"$n"'}' "$work/wire"; done
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" > "$work/result"
    grep -Fx "$count declared source payload proofs independently replayed." "$work/result" > /dev/null
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
    for mode in build build-checked; do
        "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        test -s "$work/built.c"
        cmp "$work/locked.c" "$work/built.c"
        "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
        "$work/bin"
    done
    reject 3 source-payload-candidate-v1 "$pkg"
    reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/wire"
    for edit in '$d' '1p' 's|selection/2|selection/1|' 's/"method":1242/"method":1243/' \
        "s/\"method\":$method/\"method\":0$method/" \
        "s/\"method\":$method/\"method\":1253/" \
        "s/\"method\":1253/\"method\":$method/"; do
        sed "$edit" "$work/wire" > "$work/bad"
        if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
        reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
    done

    # Negate the returned list equality. Rebind the valid evidence to
    # the changed package and every changed goal, including examples.
    sed '/Some(out)/s/out@ ==/out@ !=/' "$pkg/src/test.spec.mkt" > "$work/altered"
    mv "$work/altered" "$pkg/src/test.spec.mkt"
    prepare "$changed"
    reject 3 source-payload-candidate-v2 "$pkg"
    grep -Fq "$failure" "$work/err"
    reject 3 issue-payload-v2 "$pkg" "$work/expected"
    grep -Fq "$failure" "$work/err"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire"
    base=$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
    awk -v base="$base" '
        BEGIN {FS = "\""; OFS = "\""}
        NR == FNR {split($0, row, " "); changed[row[1]] = row[2]; next}
        {$4 = "sha256:" base; if (FNR in changed) $8 = changed[FNR]; print}
    ' "$work/goals" "$work/wire" > "$work/rebound"
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound"
    grep -Fq "$failure" "$work/err"
done
echo 'Matched three unit-result and 37 vector obligations, four builds and two independently rebound false claims.'
