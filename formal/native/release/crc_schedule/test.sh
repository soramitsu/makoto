#!/bin/sh
# Fixed offsets below belong only to the archived signed ARM64 image.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
[ "$#" = 1 ] || { echo 'usage: test.sh SIGNED_IMAGE' >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-crc.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$tmp/image"
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }
image=$(digest image)
[ "$image" = 7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d ]
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
checker=./target/debug/crc_schedule
dd if=image of=helper bs=1 skip=42380 count=3936 2>/dev/null
dd if=image of=table bs=1 skip=48832 count=2048 2>/dev/null
echo '[42380,48832]' > addresses
"$checker" schedule helper "$here/blocks.json" "$here/../crc_read_schedule.lean.inc" > schedule.lean
for mode in suffix controls; do
    "$checker" "$mode" helper addresses "$here/../crc_read_suffix.lean.inc" table > "$mode.lean"
done
# Original independently generated Lean sources, including 15 operand and 4 table controls.
[ "$(digest schedule.lean)" = f02d1168f45900d2b1992f3a0c68e8300f7aeadd6ea2c6d15346b5f5f5f36118 ]
[ "$(digest suffix.lean)" = 09e6d6f7198e704258d994b19900de7e369fa9ff29e4086a5fc06ea3704fe4d7 ]
[ "$(digest controls.lean)" = 0d3c4fcba0793e49859c73da808eb13193b8e094445aecc8413f746d20cff3bc ]
bind_stage() { "$checker" bind helper "$1" "$here/contracts.json" image; }
reject() {
    jq "$1" facts > bad
    if bind_stage bad > partial 2> err || [ -s partial ]; then
        echo "accepted altered $phase receipt: $1" >&2
        exit 1
    fi
    grep -q 'different' err
}
helper=$(digest helper)
for phase in schedule lane_tail entry wide suffix; do
    jq -n --arg phase "$phase" --arg i "$image" --arg h "$helper" --arg f "$(digest schedule.lean)" \
       --arg l "$(digest suffix.lean)" --arg e "$(digest controls.lean)" --arg t "$(digest table)" '
        {phase:$phase,frame:{image_sha256:$i},frame_pin:$f,prior_pin:$l,entry_pin:$e,table_pin:$t,schedule_pin:$t,
         schedule:{image_sha256:$i,helper_sha256:$h},
         prior:{image_sha256:$i,helper_sha256:$h,frame_receipt_sha256:$f,schedule_receipt_sha256:$t},
         entry:{image_sha256:$i,helper_sha256:$h,frame_receipt_sha256:$f,lane_receipt_sha256:$l}}' > facts
    bind_stage facts > report
    jq -e --arg i "$image" --arg h "$helper" '.image_sha256==$i and .helper_sha256==$h' report >/dev/null
    reject '.frame.image_sha256=.entry_pin'
    if [ "$phase" != schedule ]; then
        reject '.prior.helper_sha256=.prior_pin'
        reject '.prior.frame_receipt_sha256=.prior_pin'
    fi
    if [ "$phase" = entry ]; then
        reject '.prior.schedule_receipt_sha256=.frame_pin'
        reject '.schedule.helper_sha256=.prior_pin'
    fi
    if [ "$phase" = suffix ]; then
        reject '.entry.lane_receipt_sha256=.frame_pin'
        reject '.entry.image_sha256=.table_pin'
    fi
done
echo 'CRC signed schedule, suffix and controls matched. Five receipt checks and seventeen rejections passed.'
