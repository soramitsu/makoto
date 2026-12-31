#!/bin/sh
# Option sizes, enum-selected returns, forwarded bounds and copied slots.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slots.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v23
issue=issue-model-selections-v23
check=source-model-selections-v23

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

# Compare ordered identities with independent S0 releases. The selection
# methods and all requested compiler outputs are checked separately.
verify_package() {
    source=$1
    name=$2
    count=$3
    pin=$pins/$name.pin
    wire=$work/$name.wire
    "$driver" lock "$source" > "$work/lock"
    refuse 3 source-model-candidate-v22 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v23 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/23","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$5"
    "$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
    grep -Fxq "$count declared library source proofs independently replayed." "$work/replayed"
    for action in build build-checked; do
        "$d" "$check" "$source" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$source" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    refuse 1 source-model-selections-v22 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    # The wire accepts method numbers up to 967. Parsing a number
    # inside that range never grants access to an unselected rule.
    for method in 439 499 711 713 722 967 968 999; do
        sed '4s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/slots" slots 53 'slots::fit#s4.postcondition.1' \
    5b8ad20c45b4fec4e544ee014fc24efec4cd169a61638d1fc289bb4e8e84b5cf
# Select each new checker directly, then reuse those choices with the changed sources.
sed \
    -e '4s/"method":[0-9]*}/"method":712}/' \
    -e '5s/"method":[0-9]*}/"method":713}/' \
    -e '9s/"method":[0-9]*}/"method":714}/' \
    -e '35s/"method":[0-9]*}/"method":716}/' \
    -e '36s/"method":[0-9]*}/"method":717}/' \
    -e '39s/"method":[0-9]*}/"method":715}/' \
    -e '40s/"method":[0-9]*}/"method":718}/' \
    -e '41s/"method":[0-9]*}/"method":719}/' \
    -e '44s/"method":[0-9]*}/"method":720}/' \
    -e '49s/"method":[0-9]*}/"method":721}/' \
    "$wire" > "$work/full"
for method in 712 713 714 715 716 717 718 719 720 721; do
    grep -q '"method":'"$method"'}$' "$work/full"
done
"$d" "$check" "$source" "$pin" "$work/full" > "$work/full-report"
cmp "$work/replayed" "$work/full-report"

# Each mutation gets a fresh lock, pin and complete selection binding,
# including both goal identities on every changed line. Reuse only the
# original method choices. Check refusal at the exact changed claim.
check_false() {
    root=$work/$1
    cp -R "$source" "$root"
    sed "$3" "$source/src/$2" > "$root/src/$2"
    other=$pins/${name}_$1.pin
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    test "$(grep -c "$5" "$work/rebound")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$6"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open $4" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:c2169e884ce727e3d6bdd93c0319838304e77232546a76750beb8930522f1f0b/g' \
    -e '4s/sha256:0c97d13a17f73cdf5ad2a326ece2b53250e9d8fccc8d50877c08b490135573ad/sha256:d15ab8d8ceeed335285fc745ccef4376ba2a8bfd747a2e2683d00cf9b4c6a42f/g' \
    -e '5s/sha256:6112e8042f338afe0bdbb63ca0e6071e85e2ebe7dcd1c0fe282a8a0c67df9be4/sha256:55a5bc99e8b307715b9b9559023057ce7866b045ebe15ee390fd2cd195b9be52/g' \
    -e '6s/sha256:2d7fca1547d90b4c8b2d67e4befcbff88e337a88e7f1afbe359da9cb1a7ef506/sha256:857992e4e902b5b7e37d4815fc84b54611b27ac84857da4650e3578dbf0248b2/g' \
    "$work/full" > "$work/rebound"
check_false empty slots.mkt 's/start > end || end > capacity/start > end + 1 || end > capacity/' 'slots::fit#s4.postcondition.1' \
    c2169e884ce727e3d6bdd93c0319838304e77232546a76750beb8930522f1f0b 7b937f7a55e49f2d3a88cbf75471fb737a154a7fbeefb8ba0ce40b02a5825c34

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:0f76dccab428aef33d05e0c2f9460e9c5f7fe10025e5be35b5399e1bd51960a0/g' \
    -e '4s/sha256:0c97d13a17f73cdf5ad2a326ece2b53250e9d8fccc8d50877c08b490135573ad/sha256:1c22c2079dedafba1ec85cf152b900d25cfd96da97a2054a6c856611fa713965/g' \
    -e '5s/sha256:6112e8042f338afe0bdbb63ca0e6071e85e2ebe7dcd1c0fe282a8a0c67df9be4/sha256:4f723120a5452ea5f086199724e61d5688c07f59418ea580e46fe79257260a8f/g' \
    -e '6s/sha256:2d7fca1547d90b4c8b2d67e4befcbff88e337a88e7f1afbe359da9cb1a7ef506/sha256:618387f17b4c173e27f0791bbd8200f8c83e1a4f4728ccfb97ee245b191295eb/g' \
    "$work/full" > "$work/rebound"
check_false capacity slots.mkt 's/start > end || end > capacity/start > end || end > capacity + 1/' 'slots::fit#s9.postcondition.1' \
    0f76dccab428aef33d05e0c2f9460e9c5f7fe10025e5be35b5399e1bd51960a0 bb71873083fb2d8251ad818e5ccaace3c211ea12a5a7562f4c2f76059f5f776f

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:5f90d83b2560e889d0f694c35b77fe22fb1b9d9fb6a318fc62635781e41683d6/g' \
    -e '9s/sha256:feae3e708aac25011ac4f03cb0fe5a625caced31e1c16d4a02b3b4bdb9a1ef8a/sha256:7696cae14303e9c836e95d25d73e712e356796bef681c930c99c31a1bcf4c1f9/g' \
    "$work/full" > "$work/rebound"
check_false kind slots.mkt 's/Some(v) => v == value/Some(v) => v == value + 1/' 'slots::wrapped#s4.postcondition.1' \
    5f90d83b2560e889d0f694c35b77fe22fb1b9d9fb6a318fc62635781e41683d6 4f34d64633608ccba200727f0c2f127a2ab790e71dbeceacd468abb60ff9978d

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:a04f8112b0f64fb0bedc4962e536a664aa34a697f3ba24544ebfb20686964e36/g' \
    -e '39s/sha256:1b4f9d8789d473d9103c807a4c4c92198fbc8be228eb279c5044337da838dc56/sha256:5de97dd7f6bbb5c146566d1302b1ba98813f10aec1c23b2e02538b0221229622/g' \
    "$work/full" > "$work/rebound"
check_false guard slots.mkt 's/Some(v) => at <= 4/Some(v) => at <= 5/' 'slots::forward#s1.postcondition.1' \
    a04f8112b0f64fb0bedc4962e536a664aa34a697f3ba24544ebfb20686964e36 5f32540f51dff521127d2b70c0da2a1d88dd424b0600d2e064ef3ec3b52d43a1

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:96aa7a4deb4b1bedd56c61aa8f12244c578151226783041025773f043cb9638a/g' \
    -e '10s/sha256:eb3583ab1cdb3809eab2370fa5d9b6a5c4543691ad02f6c8c582ed22779409d2/sha256:4d602894ad9fded6326a5858e215cb67c6f49689781e0200ee200f860e0b8b31/g' \
    -e '11s/sha256:446105cc9dc31fcde43edb72caa461df1f005af894cebb84e43292b4a7b13f41/sha256:93e89cbc3f170de7de375f1bb09b34eef0a9b4d29ca33d96aa6c0a846c6b5fb3/g' \
    -e '12s/sha256:030e25ca0b5ff6ea4e6d19ec67acf52961b9ff5d02d458b627588d21b00ed7bb/sha256:adb55d7b21e781f1884f53d0b0e5ae9340cd34d77bf50e0626234630adbd9046/g' \
    -e '13s/sha256:59ecc9381f88806e61bf52f7093f2d83052048c763d2e2e1cbda7af174a60171/sha256:2af813229bb12ecfa1a7dec9f663aa8328e3eab7f81cea13c0ee519abaac4f5b/g' \
    -e '35s/sha256:7903d48ca56916567b8050bc2d4e7fccb908259fcc47ff671c58ce9b99c01b25/sha256:420f2821c2a9b465ff5a531ed96d40df57cbeeeccbd500d53774d861deb2ce6c/g' \
    "$work/full" > "$work/rebound"
check_false copy slots.mkt 's/v == at + 1 + data.len()/v == at + 2 + data.len()/' 'slots::write#s18.postcondition.1' \
    96aa7a4deb4b1bedd56c61aa8f12244c578151226783041025773f043cb9638a 61b5dbad1b99f7dfff6f78da0143efcda1b90cca9f52a45ffbc40151e9e72783

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:80cd36cc4f8e66abd87bb399c9cd4099ec304bb6baf69696268e91c013201ca4/g' \
    -e '12s/sha256:030e25ca0b5ff6ea4e6d19ec67acf52961b9ff5d02d458b627588d21b00ed7bb/sha256:2795937a9b9df773d58bf0b7032b684f433002b66f1915cca41ec190338cddc5/g' \
    -e '13s/sha256:59ecc9381f88806e61bf52f7093f2d83052048c763d2e2e1cbda7af174a60171/sha256:3b2e7adf5baa15e93e74f6d3e8e75224ee0e988997c6aa2c892923ed8435b007/g' \
    -e '36s/sha256:f5d0d2891928f372e8c8d67a2208cde4277449f659f81270f101cfa168c1180e/sha256:736e60bf1e66d4e73e7de520f6125cac58e82cd69c3f9ec764fbe07021319e77/g' \
    "$work/full" > "$work/rebound"
check_false frame slots.mkt 's/at <= v) \&\& frame(old(out), out, at as int/at <= v) \&\& frame(old(out), out, at + 2/' 'slots::write#s18.postcondition.2' \
    80cd36cc4f8e66abd87bb399c9cd4099ec304bb6baf69696268e91c013201ca4 3022e5fd6da359ad4a549b9c00b4ccc0528facd04256cdd5e0473cecd8d943ec

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:53a2de59baf771fd3492fee65aea9925fe3361fce8760d79f6b7fd7b522e7064/g' \
    -e '40s/sha256:081ebf216975ef270a6e4dc5633ee5326f615d7f773275bf59f9a29b8630032d/sha256:c5284bab0d2c44e99238901c6270cfe3fe104587ba776bc06ba40c5d2a2d3b6d/g' \
    "$work/full" > "$work/rebound"
check_false bound slots.mkt 's/at <= at) \&\& v <= out.len()/at <= at) \&\& v < at/' 'slots::forward#s1.postcondition.2' \
    53a2de59baf771fd3492fee65aea9925fe3361fce8760d79f6b7fd7b522e7064 b48c00f649316c5877edc17e66f046e87c471713052a6b52bfe7304be1a9819b

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:8dbca728a6801ba7db97611c05dfc1069726befae85030e2767b5144086db8ad/g' \
    -e '41s/sha256:03fd45d2ca30fa98eeed3dc4ec8e4efccc09b8a8ec484976d4c7a5f8574dbb6b/sha256:341412795c85991df6011ecbda71e92ea5bde2848135d820c18d5b4c83bbe3a5/g' \
    "$work/full" > "$work/rebound"
check_false next slots.mkt 's/value + 8/value - 8/' 'slots::next#s6.overflow.1' \
    8dbca728a6801ba7db97611c05dfc1069726befae85030e2767b5144086db8ad f9cbea72db48f02abbd368a4c06408503c8aabd590cf1bfcc2701897fb127748

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:9e634513d475fb87baf5f8f70dbe023d13c22f014714f66584748a9d93c07721/g' \
    -e '44s/sha256:3e89695fe6db72b1f20a1d851dd68951079a7e195c148ce04745ea0ba46f4bb1/sha256:16249aac2d30c46edc9fd77d3084bac81b35100cd2cc849b43cbba327288eae7/g' \
    "$work/full" > "$work/rebound"
check_false pair slots.mkt 's/value + upper/value - upper/' 'slots::total#s11.overflow.1' \
    9e634513d475fb87baf5f8f70dbe023d13c22f014714f66584748a9d93c07721 1dafa8a76deede825d2fadda22d0fe63a8d49347a8985cbd5cdd6dd180607bc9

sed \
    -e 's/sha256:448a78c867ec23795b176bf223a3e3b3a88604885ba8299881a7e61963672747/sha256:a39e81e842f364bed9fe2934ef2429d0963beb4dd00473637b2e80fceda9a55e/g' \
    -e '48s/sha256:b4c9186fc95fa86717b6fbf56d3a2ec9f2d337a658969d80fdb11c3645df7c4f/sha256:da469d15e68ce9427b3f7e5023766853888d1693a322b0695e2f38ef4093af57/g' \
    -e '49s/sha256:8e48fbd270dca8bca252e1c5aa9ee2e208673718a1f45c596642831d88cbab65/sha256:d434704fac3a1892062be4a323fe56c754c09bb3a9ed503a0ede8285c300fa61/g' \
    "$work/full" > "$work/rebound"
check_false offset slots.mkt 's/expected = at + 4/expected = at + 5/' 'slots::confirmed#s4.assert.1' \
    a39e81e842f364bed9fe2934ef2429d0963beb4dd00473637b2e80fceda9a55e 303ad8cce94b0f4d9eedc32522bf4334c1f4d2b2ce2621186f7d53791f43d79f

# Check the complete linked root. Its retained claims cannot authorize emission.
module=$kit/libraries/iroha_version
"$driver" lock "$module" > "$work/version.lock"
cmp "$kit/locks/iroha_version" "$work/version.lock"
refuse 3 "$model" "$module" "$pins/iroha_version-v23.pin" --build-checked
cmp "$pins/iroha_version-v23.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 16
echo 'Verified 53 claims, rejected ten false variants and confirmed 16 open iroha_version obligations.'
