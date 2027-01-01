#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# Covers range contracts, record preservation and loop safety checks.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/polyval"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-polyval-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:b8caa3a779243c952d5dae3a8a3cfbc14b0ee495eb547f4ce415c4fa812f5396\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/polyval.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}

# A prior qualification cannot silently acquire version 5 rules.
for prior in 1 2 3 4; do
    sed "s|statements/5|statements/$prior|" "$here/polyval.qualification" > "$tmp/old"
    reject "$tmp/input" "$tmp/old" "profile $prior"
done
sed 's/^count .*/count 0/' "$here/polyval.qualification" > "$tmp/truncated"
reject "$tmp/input" "$tmp/truncated" "wrong count"

sed 's/state\.low = low;/state.low = low; assert state.high == high \&\& state.low == low;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/5
input ef12133151d732454459a1218905c3045e6bdc8fa8d31be6fd99f77b5c50270a
statements e2980e8047ee742a87c9cbf62828f35fc460f28c2d5505f7af306dd009f5de85
count 53
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$here/polyval.qualification" "changed input"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/5\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$here/polyval.qualification" "$1 original pin"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse bound 's/requires offset <= 8/requires offset <= 9/' \
    f344b26e5a02871218b58a65ee4fcd193f8d1c25ceb55a8e21009bd3602b92c0 \
    0586060262d5676b261496ab857f1b4106d09388c262bc3cc8d9e4b7d757bdcf 52
refuse precondition 's/requires offset <= 8/requires offset <= 7/' \
    981f94e271c017e3d15e28397ddf103363dab063e01b03b8273cdfb7d78f627c \
    0c2cda936396241add0c29ab1ec44a350d1ee916bb601e03308e1384139a7e90 52
refuse empty 's/result == (start <= end/result == (start < end/' \
    3ef9909259ef7d1effc76486604a0b53356a41f8b777c9132ff7fe7bbe6ac4fa \
    beca9d68e43d4ecfb8442de9b7b9893dc95f7dee7612999aa4476aa59486d95b 52
refuse unconditional 's/!result ==> state == old(state)/result ==> state == old(state)/' \
    68952ee25ebba2313b679faed26eca7d0d2dbdc6d741d26d876348dba237d619 \
    fe4ec138c0baa53e2fa652c5e1f16e463ac42c8a26a6b0de4b8597c7a32405cd 52
refuse accepted 's/assert accepted;/assert !accepted;/' \
    d928d736760c5d1e0905f8e2d433d182836dca485400701e296524b3eead2933 \
    4eb8cb65c636b4d4584b3091234976f5af26eb4ef7df35c7aa38797719059d83 52
refuse stale 's/state\.low = low;/state.low = low; assert state.high == low;/' \
    092105aa27e68a8e1a6255653126415fa792588a846d076b7aae6301c17f1311 \
    65332a061ca4fca0b6aa384c33d1edc5d21928061b66c7e52a686240417f70d7 53
refuse termination 's/decreases end - pos/decreases pos/' \
    71a5d5fe167c19a44aab10b847b97625cef41c9dfe66f53d25f912a84323fc85 \
    f0cdd5587320b2bd50803c30c390789c4bfc3046c11cf4d1641c0480be9d9a0d 52
refuse nested 's/decreases count - i/decreases i/' \
    226d02d8a95a3d410e5ddbc44652ca5dbb0ad220f2ba99c7309fc8c037d64fb9 \
    4baa938a9c9a5ebe9f71bd0173ee9be13b88150fc4713a785d03c205975991a0 52
echo 'polyval safety statements and rebound rejection controls passed.'
