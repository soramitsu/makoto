#!/bin/sh
# Rebind both receipt layers after mutating a small record or a branch
# condition. Each inventory is from an independent syntax export.
set -eu
derive=${1:?expected makoto-derive}
issuer=${2:?expected makoto-reissue}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reduction.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    code=0
    "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then
        printf 'Expected rejection without output for %s\n' "$*" >&2
        exit 1
    fi
}

# Each case has a fixed source and statement commitment. For edits
# also supply the new base and the changed goal identities. Every
# unlisted statement and projection remains unchanged.
pin() {
    sed -n "s/^$1 //p" "$work/pins" > "$work/$1.pin"
    "$derive" library-inventory-v1 "$work/$1" "$work/$1.pin" > "$work/$1.claims"
}
valid() {
    pin "$1"
    "$issuer" issue-library-v1 "$work/$1.pin" "$work/$1.claims" > "$work/$1.proofs"
    "$derive" source-library-evidence-v1 "$work/$1" "$work/$1.pin" "$work/$1.proofs" > "$work/count"
    printf '%s pinned library proofs independently replayed.\n' "$2" | cmp - "$work/count"
    "$derive" source-library-evidence-v1 "$work/$1" "$work/$1.pin" "$work/$1.proofs" --build-checked > "$work/published"
    test -s "$work/published"
}
rebind() {
    base=$(sed -n "s/^$1 0 //p" "$work/bindings")
    [ "${#base}" = 64 ]
    printf 's/"base":"sha256:[0-9a-f]*"/"base":"sha256:%s"/g\n' "$base" > "$work/rebind"
    while read -r name line outer inner; do
        if [ "$name" = "$1" ] && [ "$line" != 0 ]; then
            printf '%ss/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:%s"/\n' "$line" "$outer"
            printf '%ss/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:%s"/2\n' "$line" "$inner"
        fi
    done < "$work/bindings" >> "$work/rebind"
    sed -f "$work/rebind" "$work/$2.proofs" > "$work/rebound"
    # A wire-format change must fail this fixture if either rebind stopped
    # working, even if the stale proof would also be rejected.
    while read -r name line outer inner; do
        if [ "$name" = "$1" ] && [ "$line" != 0 ]; then
            sed -n "${line}p" "$work/rebound" | grep -F '"base":"sha256:'"$base"'","goal":"sha256:'"$outer"'"' |
                grep -Fq '"base":"sha256:'"$base"'","goal":"sha256:'"$inner"'"'
        fi
    done < "$work/bindings"
}
invalid() {
    pin "$1"
    reject "$issuer" issue-library-v1 "$work/$1.pin" "$work/$1.claims"
    grep -Fq "Cannot produce witness for $3" "$work/err"
    rebind "$1" "$2"
    reject "$derive" source-library-evidence-v1 "$work/$1" "$work/$1.pin" "$work/rebound" --build-checked
}

cat > "$work/pins" <<'PINS'
plain makoto-source-archive/1 archive-coverage-v151 sha256:9e17a4c39b32a5e75e6dfc0aeeb8b7b1d53acfa7fdd8a15a56ec424efe75f218 sha256:67da06f8f27020732f70531aa0c386511d8d800012fb59ef7da4c11310991315 3
swapped makoto-source-archive/1 archive-coverage-v151 sha256:e9adc383b59e359be360e7a6db6b71787cd563e44e52901911a7c784ddf10064 sha256:ea6793964a2c902d53c761f15b0979375e55f380bd2fe5be5b520032697a927f 3
other makoto-source-archive/1 archive-coverage-v151 sha256:fec28d0c360d2cb356a94a1f1f9453c0ada4dc343f8f8bc857c593e2586b46be sha256:d9659109c0fafc297bee5c4049539650bd23fff3a442311e4dbf210949599202 3
nonzero makoto-source-archive/1 archive-coverage-v151 sha256:cdbed7f83a0dd73cfe776830f61a3791120cddcacac036998e93c3e03e5b97c2 sha256:077c4dcc3248e301712cc7b11fe4dd389bb01c54344a157bf95670b30d3a31c4 3
xor makoto-source-archive/1 archive-coverage-v151 sha256:9011aac18d5909a19bf69ea4d7765054c35400e3098ae201104f18309648c2fa sha256:4c248ad27f512ac2916e807342562dee3816b4ea57f6e1b64457125d495ac65c 3
case makoto-source-archive/5 archive-coverage-v156 sha256:c289b4e98394231a84b35d9e5fae03df32f3978ca8b8d674be4060effe12ed71 sha256:00fee36590c603217f96f1b931dc2a4cf46bd8f7905824dc2a81978a407e8ca0 9
reverse makoto-source-archive/5 archive-coverage-v156 sha256:8b4cf61d4f23227387f861ed7f104e2ecc017f438b729cf67d734faebba1cce7 sha256:51ff8f681fa821f6a7d949b55f4a202a1f00c628545b96f2f7e4909b8f53ec1e 9
endpoint makoto-source-archive/5 archive-coverage-v156 sha256:e416318eb6a4aa105b0caa63b3bcbad8fdd23d01106e1e073f05cff41019d2e7 sha256:564adac69f2658ea40fd9366c39645dedb675ada276fa40490f5f7c830a4dbab 9
PINS
cat > "$work/bindings" <<'BINDINGS'
swapped 0 4737dfe421ee78310854000710fbae335b7a810ae5984ff79ee8248df203f47d
swapped 1 998a40176f3aed2d0175c16bde21e844f5af8745fe77165165e772e8eb281131 35bce959eeb72e1e2e3e7c8143e28024ab0b178db32c9d72cc1bafb93f85e472
other 0 507703b8407a672fb4c47af9773708819b16599b358c05a2b4f8f0e725980f97
other 2 19c477db967ada5ce81c699a7891940f869f1c6b2be6db06e267bf7f3abc75b2 6522adb4c9d4d7ff6cc9805693d7047f583231eb1d50ddaf8dcca26f97129284
nonzero 0 2875d7bb29e4895836a31fdd533371b2bb99c120fb9a06ef71b24a90148d10be
nonzero 2 11655230c02663e45a568b1f831fb43d9e1e80282d3b7c412a34b0e868dbb45d 0d1c85211eb29f245948c097ba21d3683843c7bb93bd032277131e1ffaf344e4
xor 0 15fb09a622068820b9006402461b641195f81220cf6df8d4f7ea5980d08b854d
xor 3 77d2fce9dee1ca02b87a8fbf7de31123aa2478e0079b44165053f961d38aad0f 6d0d6a7c6b9022a197ed0d23110f8aebecc0f95c79185800112d8ae035fa85a4
reverse 0 ac8c7fa20e1af97ad749450355ec8c9a57ede45a858e5815833240aa338b3d41
reverse 8 358ae5064e8f2b3a7f7b7415b2af5793a80d50f7f1801b90cbdfd6b59b749ae5 483e75a8713d49aa30a9b0b7670c954fb44d9c08146559f952d66cca9d84e1e9
reverse 9 5eb3658d9703a6c275147d1895e4a5a298fe0d3600bf145d8b68436401ca5630 92cf4fcaa04c64308b2fe02bc4fcd2116fc218c200e62ed7f9538218537ff558
endpoint 0 5918bdf34a22ae2204e73067c32cc7799c30a69d9f64280525b8523de0d31186
endpoint 8 159028d3e5f75a1db1f29ed481c13dda69643eaf7363088d9bd4cc8150d57a0b e530eae735e88a4a8b1eccc3118a0b1a7224571d1e7d3cf2e0d8b9fdfb74735e
endpoint 9 101cc365c9a7111dcef303c74edf7cda1532b47310149b351e3b8e60f607854e 741d1a7e754b03d2e042da02929d88423993e5f236f6b61ff801cb0e0a348ea9
BINDINGS

mkdir -p "$work/plain/src"
cat > "$work/plain/Kamotsu.toml" <<'EOF'
[package]
name = "twins"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["twins"]
EOF
cat > "$work/plain/src/twins.spec.mkt" <<'EOF'
#[derive(Copy)]
pub struct Pair {
    lo: u32,
    hi: u32,
}

pub fn make(a: u32, b: u32) -> Pair
    ensures result.lo == a && result.hi == b;

pub fn clear(p: &mut Pair)
    ensures p.lo == 0 && p.hi == old(p).hi;

pub fn keep(a: u32, b: u32) -> u32
    requires a == b || (a ^ b) == 7
    ensures result == a;
EOF
cat > "$work/plain/src/twins.mkt" <<'EOF'
pub fn make(a: u32, b: u32) -> Pair {
    Pair { lo: a, hi: b }
}

pub fn clear(p: &mut Pair) {
    p.lo = 0;
}

pub fn keep(a: u32, b: u32) -> u32 {
    a
}
EOF
valid plain 3
cp -R "$work/plain" "$work/swapped"
sed 's/lo: a, hi: b/lo: b, hi: a/' "$work/plain/src/twins.mkt" > "$work/swapped/src/twins.mkt"
invalid swapped plain twins::make#s1.postcondition.1
cp -R "$work/plain" "$work/other"
sed 's/p\.lo = 0;/p.hi = 0;/' "$work/plain/src/twins.mkt" > "$work/other/src/twins.mkt"
invalid other plain twins::clear#s1.postcondition.1
cp -R "$work/plain" "$work/nonzero"
sed 's/p\.lo = 0;/p.lo = 1;/' "$work/plain/src/twins.mkt" > "$work/nonzero/src/twins.mkt"
invalid nonzero plain twins::clear#s1.postcondition.1

# A disjunction involving an opaque XOR may be forgotten only as a
# whole. Keeping a == b would falsely validate returning b at (0, 7).
cp -R "$work/plain" "$work/xor"
sed 's/^    a$/    b/' "$work/plain/src/twins.mkt" > "$work/xor/src/twins.mkt"
invalid xor plain twins::keep#s0.postcondition.1

# A starting index past the end excludes the in-range choice. Equality
# permits the empty slice, where a constant zero is incorrect. Projection
# 7 must replay its arithmetic side condition even for an unchanged body.
mkdir -p "$work/case/src"; cp "$here/source-pinned/subtle/Kamotsu.toml" "$work/case/"
{
 sed -n '1,/^}/p' "$here/source-pinned/subtle/src/subtle.spec.mkt"
 sed -n '/^pub spec fn differences(/,/^}/p;/^pub spec fn equal_bit(/,/^}/p' "$here/source-pinned/subtle/src/subtle.spec.mkt"
 sed -n '/^pub fn equal_range(/,/^    } else { 0u8 });$/p' "$here/source-pinned/subtle/src/subtle.spec.mkt" |sed '/^pub fn equal_range(/a\
    requires a_start > a.len()
'
} > "$work/case/src/subtle.spec.mkt"
cat > "$work/case/src/subtle.mkt" <<'EOF'
pub fn equal_range(a: &[u8], a_start: usize, b: &[u8], b_start: usize, count: usize) -> Choice {
    Choice { value: 0 }
}
EOF
valid case 9
sed -n '9p' "$work/case.proofs" | grep -Fq '"projection":7,"proof":'

# Reversing the strict inequality preserves its arithmetic certificate.
# A rebound proof must match the fresh one exactly for this valid edit.
cp -R "$work/case" "$work/reverse"
sed 's/a_start > a.len()/a.len() < a_start/' "$work/case/src/subtle.spec.mkt" > "$work/reverse/src/subtle.spec.mkt"
valid reverse 9
rebind reverse case
cmp "$work/rebound" "$work/reverse.proofs"

cp -R "$work/case" "$work/endpoint"
sed 's/requires a_start > a.len()/requires a_start >= a.len()/' "$work/case/src/subtle.spec.mkt" > "$work/endpoint/src/subtle.spec.mkt"
invalid endpoint case subtle::equal_range#s1.postcondition.1
echo 'Replayed 21 obligations, matched an equivalent edit and rejected five freshly bound false reductions.'
