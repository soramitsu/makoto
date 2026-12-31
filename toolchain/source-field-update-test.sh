#!/bin/sh
# A constant record contains a literal byte list. The update is an
# independent replicate expression. Keep the two distinct throughout
# source regeneration, selector issuance, replay and emission.
set -eu
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Expected $expected, got $code for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$expected" = 1 ]; then test ! -s "$work/out"; fi
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}

pkg=$work/packet
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "explicit_constants"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["packet"]
MANIFEST
cat > "$pkg/src/packet.spec.mkt" <<'SPEC'
pub struct Packet {
    octets: [u8; 4],
    count: usize,
}

const EMPTY: Packet = Packet { octets: [7u8; 4], count: 0 };

pub fn initial() -> Packet
    ensures result.count == 0
    ensures result.octets[1] == 7;

pub fn live() -> Packet
    ensures result.octets[1] == 9;

pub fn restore() -> Packet
    ensures result.octets[0] == 11;
SPEC
cat > "$pkg/src/packet.mkt" <<'BODY'
pub fn initial() -> Packet { EMPTY }
pub fn live() -> Packet { Packet { octets: [9u8; 4], count: 1 } }
pub fn restore() -> Packet {
    let mut pkt = EMPTY;
    pkt.octets = [11u8; 4];
    pkt
}
BODY
packet=$work/packet
make_edit() {
    cp -R "$packet" "$work/$1"
    sed "$2" "$packet/src/packet.spec.mkt" > "$work/$1/src/packet.spec.mkt"
    sed "$3" "$packet/src/packet.mkt" > "$work/$1/src/packet.mkt"
}
make_edit claimed 's/== 11;/== 12;/' ''
make_edit stored '' 's/11u8/12u8/'
make_edit corrected 's/== 11;/== 12;/' 's/11u8/12u8/'
rename='s/Packet/Frame/g; s/octets/data/g; s/count/flags/g; s/usize/u16/g; s/pkt/fresh/g; s/; 4]/; 6]/g; s/11u8/255u8/; s/\[0\] == 11;/[5] == 255;/; s/7u8/37u8/; s/== 7;/== 37;/'
make_edit renamed "$rename" "$rename"

echo 'makoto-source-archive/13 archive-coverage-v164 sha256:59c0110f946c1f4db7ef62893c9368393cda15c4ebb6e59097fd1b778e7e0d30 sha256:ee9f37c47ae2f5c78ce8ec9800d9a4a9099a33e4461571a254f2641f1af551ba 7' > "$work/packet.pin"
echo 'makoto-source-archive/13 archive-coverage-v164 sha256:3aab1ea36c4e530e86d3308692dce26eb1448b5e4c6eb49a40a4902cabf05b1c sha256:df0ff8bc0d9f76bed9880f807bb1a58bad1893f30210bf779921ff044152a291 7' > "$work/claimed.pin"
echo 'makoto-source-archive/13 archive-coverage-v164 sha256:62d582d384dc48ca424511f74715c6014feb79acc7d6ac65ca6b677d5bb5d32f sha256:932cc7a9f55983123b012eaec78c0586e7398ce2ebb8524de148b9008c8ac5f4 7' > "$work/stored.pin"
echo 'makoto-source-archive/13 archive-coverage-v164 sha256:ac87f3b2ba64e1c7b90bd3d4e1f8c4e1791fb60a436eb0c21bae45287cc14fc0 sha256:89bbd00af5a5675066fff786a15ea8db0a0e3f966fc4f27b5373a4bc0bfefbc3 7' > "$work/corrected.pin"
echo 'makoto-source-archive/13 archive-coverage-v164 sha256:c615dd5f3658a0b88275d9ca95d6695f708c88e8a4e9850aca42dbb92262b02a sha256:51685c4d63defbffbf7f2a343f512ab9f373f71232e0e6587740f1447a77b4c9 7' > "$work/renamed.pin"
echo 'makoto-source-archive/12 archive-coverage-v163 sha256:59c0110f946c1f4db7ef62893c9368393cda15c4ebb6e59097fd1b778e7e0d30 sha256:41413cba71241e26069fa399078624a4ac7604d6f88bdd60d5dfcd08671bbaec 7' > "$work/old.pin"

# Source digests and inventories are fixed for every edit. The v13
# statement bytes come from an independent export_identity_inventory
# run. The v12 pin records its historical constant rendering.
valid() {
    pkg=$work/$1
    pin=$pkg.pin
    wire=$pkg.wire
    check 0 source-archive-v13 "$pkg" "$pin"
    grep -q '^total 7 .* field_update 1 open 0$' "$work/out"
    "$derive" issue-selections-v13 "$pkg" "$pin" > "$wire"
    [ "$(digest "$wire")" = "$2" ]
    [ "$(wc -l < "$wire")" -eq 7 ]
    grep -Fq '"id":"packet::restore#s4.postcondition.1","profile":"makoto-source-selection/13","method":188}' "$wire"
    check 0 source-selections-v13 "$pkg" "$pin" "$wire"
    printf '7 declared library source proofs independently replayed.\n' | cmp - "$work/out"
    "$driver" lock "$pkg" > "$pkg.lock"
    for mode in build build-checked; do
        "$driver" "$mode-locked" "$pkg" "$pkg.lock" > "$work/plain.c"
        "$derive" source-archive-v13 "$pkg" "$pin" "--$mode" > "$work/source.c"
        "$derive" source-selections-v13 "$pkg" "$pin" "$wire" "--$mode" > "$work/replayed.c"
        test -s "$work/plain.c"
        cmp "$work/plain.c" "$work/source.c"
        cmp "$work/plain.c" "$work/replayed.c"
    done
}

valid packet 28ffb95a118f16b7bda7dd646a0367689843a7fabc86def9c82a6f4daa9a68ba
valid renamed 8a30cd7f802dbfb6a0aa3b61ba3a7870f9731b703e8f407a638d8a1e21980cb5
valid corrected 3bd1db61f929cd82c2c2a70ba73e5a892a50970e1e334b1f990e6e37c6a27bcf

# Only the last claim changes when either the assignment or the
# postcondition changes. Rebind every base and the last goal. The
# corrected pair must match fresh issuance byte for byte.
rebind() {
    sed -e "s/\"base\":\"sha256:[0-9a-f]*\"/\"base\":\"sha256:$1\"/" \
        -e "7s/\"goal\":\"sha256:[0-9a-f]*\"/\"goal\":\"sha256:$2\"/" \
        "$packet.wire" > "$work/rebound"
}
rebind 0c6a070b7aa800e48f468d80cdb0e48e393a6079758cadb76f04dc225b6b8cd0 \
       19a001851be859b2dabcc0d8c2774d464b8ea3952108a22dee01e1af560830fd
cmp "$work/rebound" "$work/corrected.wire"

invalid() {
    pkg=$work/$1
    pin=$pkg.pin
    check 3 source-archive-v13 "$pkg" "$pin"
    grep -Fxq 'open packet::restore#s4.postcondition.1' "$work/out"
    grep -q '^total 7 .* field_update 0 open 1$' "$work/out"
    check 3 source-archive-v13 "$pkg" "$pin" --build-checked
    test ! -s "$work/out"
    check 1 issue-selections-v13 "$pkg" "$pin"
    check 1 source-selections-v13 "$pkg" "$packet.pin" "$packet.wire" --build
    rebind "$2" "$3"
    [ "$(digest "$work/rebound")" = "$4" ]
    check 1 source-selections-v13 "$pkg" "$pin" "$work/rebound" --build-checked
}
invalid claimed \
    a822c10ca1e5ea8ac7e4a552bb7f66eca6caa7a8828e8d4f4143b12b135e2239 \
    c4571140a75728a4c3f522fcb2ade80a8b0e1f64d7cd805662c39bcbef1105a6 \
    0f725c58b455214757239c21dc46f698eaad7e623050a090a8d6fe762780be68
invalid stored \
    1c52ffd2b286fbdfbbb600a1af6ba324ce102d77196155e63462639809c06372 \
    b708dced272d5ac04a04aff6262974a1f38bf6fe9a5058a4458f60f5ac652749 \
    f0fb9047a9606ff40b86c47fd242ec157e2f92519e645fb1b8e86565fc019b2c

for edit in '7s/"method":188/"method":0188/' '7s/"method":188/"method":187/' \
    '7s/"method":188/"method":29/' '1s/"method":2/"method":188/' \
    '7s/restore/initial/' '7s|"profile":"makoto-source-selection/13"|"profile":"makoto-source-selection/12"|' \
    '7d' '7p'; do
    sed "$edit" "$packet.wire" > "$work/changed"
    if cmp -s "$packet.wire" "$work/changed"; then exit 1; fi
    check 1 source-selections-v13 "$packet" "$packet.pin" "$work/changed" --build
done

# The old renderer wrote List.replicate for the constant as well.
# Rebind all three affected goals, the base and the version.
check 1 source-archive-v12 "$packet" "$packet.pin"
check 1 source-archive-v13 "$packet" "$work/old.pin"
check 3 source-archive-v12 "$packet" "$work/old.pin"
grep -Fxq 'open packet::restore#s4.postcondition.1' "$work/out"
grep -q '^total 7 .* open 1$' "$work/out"
check 1 issue-selections-v12 "$packet" "$work/old.pin"
rebind c9f6f52df8bf586985add31ea5ac0898dccbc75eb7344a96129ee9ce2f06334c \
       f583baf00ea71e0209140ec72514d514c35cbdfccb31fee77a152e38556badd5
sed '
s|selection/13|selection/12|
2s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:df846a1f38863d3f46247f3994b0e90d6b0c107179ef4b9dd088b7ccb03ddf08"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:e7d6824c78d22411321a9a23316b06074ab564d28cc3ad3cd0866ed4b8015494"/
' "$work/rebound" > "$work/legacy"
[ "$(digest "$work/legacy")" = c3df13885c0a568d0e71042ce9498038dc67f3858d0a9b0c57bc822602a04c14 ]
check 1 source-selections-v12 "$packet" "$work/old.pin" "$work/legacy"

# Raw proposition tests isolate receiver, field, extent and binder
# errors that would be caught earlier by a well-typed source front end.
defs='import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_packet.T_Packet where
  f_octets : List Int
  f_count : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_packet.T_Packet :=
  ⟨({ f_octets := ([] : List Int), f_count := (0 : Int) } : MakotoPkg.m_packet.T_Packet)⟩

end
end MakotoPkg
'
claim='∀ (t0_0 : List Int) (x0_pkt : MakotoPkg.m_packet.T_Packet) (t1_0 : List Int) (x1_pkt : MakotoPkg.m_packet.T_Packet),
  (h1 : t0_0 = ([(7 : Int), (7 : Int), (7 : Int), (7 : Int)] : List Int)) →
  (h2 : ((Makoto.Seq.len t0_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t0_0 w0)) ∧ ((Makoto.Seq.get t0_0 w0) ≤ (255 : Int)))))) →
  (h3 : x0_pkt = ({ f_octets := t0_0, f_count := (0 : Int) } : MakotoPkg.m_packet.T_Packet)) →
  (h4 : (((Makoto.Seq.len x0_pkt.f_octets) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_pkt.f_octets w0)) ∧ ((Makoto.Seq.get x0_pkt.f_octets w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_pkt.f_count) ∧ (x0_pkt.f_count ≤ (18446744073709551615 : Int)))) →
  (h5 : t1_0 = (List.replicate (4 : Nat) (11 : Int))) →
  (h6 : ((Makoto.Seq.len t1_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t1_0 w0)) ∧ ((Makoto.Seq.get t1_0 w0) ≤ (255 : Int)))))) →
  (h7 : x1_pkt = ({ x0_pkt with f_octets := t1_0 })) →
  (h8 : (((Makoto.Seq.len x1_pkt.f_octets) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_pkt.f_octets w0)) ∧ ((Makoto.Seq.get x1_pkt.f_octets w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x1_pkt.f_count) ∧ (x1_pkt.f_count ≤ (18446744073709551615 : Int)))) →
  (Makoto.Seq.get x1_pkt.f_octets (0 : Int)) = (11 : Int)'
sample() {
    printf '%s\000array::observe#s0.postcondition.1\000%s\000' "$2" "$3" > "$work/sample"
    check "$1" archive-coverage-v164 "$work/sample" "$(digest "$work/sample")"
    if [ "$1" = 0 ]; then grep -q '^total 1 .* field_update 1 open 0$' "$work/out"
    else grep -q '^total 1 .* field_update 0 open 1$' "$work/out"
    fi
}
sample 0 "$defs" "$claim"
check 3 archive-coverage-v163 "$work/sample" "$(digest "$work/sample")"

# The old elements do not determine this read. The new value and actual
# in-range index are both parameters, including the last element.
changed=$(printf '%s\n' "$claim" | sed '2s/7 : Int/3 : Int/;6s/11 : Int/0 : Int/;$s/(0 : Int)) = (11 : Int)/(3 : Int)) = (0 : Int)/')
sample 0 "$defs" "$changed"
for edit in \
    '10s/= (11 : Int)/= (7 : Int)/' '10s/= (11 : Int)/< (11 : Int)/' \
    '10s/x1_pkt/x0_pkt/' '10s/f_octets/f_count/' '10s/(0 : Int)/(4 : Int)/' \
    '10s/(0 : Int)/(00 : Int)/' '10s/$/ ∧ False/' \
    '8s/f_octets :=/f_count :=/' '8s/x0_pkt with/x1_pkt with/' \
    '8s/:= t1_0/:= t0_0/' '8s/x1_pkt =/x0_pkt =/' '8s/ = / ≠ /' \
    '6s/(4 : Nat)/(3 : Nat)/' '6s/(4 : Nat)/(04 : Nat)/' \
    '6s/(11 : Int)/(10 : Int)/' '6s/(11 : Int)/(011 : Int)/' \
    '7s/(4 : Int)/(3 : Int)/' '9s/(4 : Int)/(3 : Int)/' \
    '2s/(7 : Int), //' '2s/(7 : Int)/(256 : Int)/' \
    '1s/t1_0 : List Int/t0_0 : List Int/' '4s/f_octets :=/f_extra :=/' \
    '6d' '8d'; do
    changed=$(printf '%s\n' "$claim" | sed "$edit")
    test "$changed" != "$claim"
    sample 3 "$defs" "$changed"
done
for edit in 's/f_octets : List Int/f_octets : Int/' 's/f_octets : List Int/f_data : List Int/' \
    's/T_Packet where/T_Other where/'; do
    changed=$(printf '%s\n' "$defs" | sed "$edit")
    test "$changed" != "$defs"
    sample 3 "$changed" "$claim"
done

echo 'Replayed 21 record-array proofs and rejected both rebound false sources and 27 altered statements or declarations.'
