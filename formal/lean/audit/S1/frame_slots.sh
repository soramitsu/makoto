#!/usr/bin/env bash
# Compare the extracted Rust slot methods with checked Lean examples.
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 SOURCE RUST_HARNESS LEAN_TREE NEW_WORK" >&2; exit 2; }
source=$1/crates/makoto-interp/src
work=$4
mkdir "$work"
cp "$2" "$work/main.rs"
# The frame and rvalue source readers already checked these methods.
awk '/^pub\(crate\) enum Slot</ { print previous; printing=1 }
     /^impl Slot</ { printing=1 }
     printing { print }
     /^}/ { printing=0 }
     { previous=$0 }' "$source/value.rs" > "$work/slot.inc.rs"
{
    echo "impl<'p> Machine<'p> {"
    sed -n '/^    fn operand_slot(/,/^    }/p' "$source/exec.rs"
    echo '}'
} > "$work/operand.inc.rs"

LEAN_PATH="$3" lean -j1 --stdin > "$work/lean.txt" <<'LEAN'
import FrameSlotControls
#eval NativeProof.Frames.Storage.Controls.samples.forM fun row => IO.println row
LEAN
[[ $(wc -l < "$work/lean.txt") == 94 ]]
run() {
    rustc --edition=2024 -D warnings "$work/main.rs" -o "$work/$1"
    "$work/$1" > "$work/$1.txt"
}
run actual
cmp "$work/lean.txt" "$work/actual.txt"
# A clone of an owned array retains its payload but skips promotion to
# an Arc. Require a tag-sensitive comparison to notice the difference.
sed 's/Some(self.snapshot())/Some(self.clone())/' "$work/slot.inc.rs" > "$work/changed.rs"
mv "$work/slot.inc.rs" "$work/original.rs"
mv "$work/changed.rs" "$work/slot.inc.rs"
run changed
if cmp -s "$work/lean.txt" "$work/changed.txt"; then
    echo 'missed the shared-loan mutation' >&2
    exit 1
fi
echo 'Matched 94 Rust and Lean slot cases and detected a missing shared snapshot.'

LEAN_PATH="$3" lean -j1 --stdin > "$work/counts.txt" <<'LEAN'
import FrameHeapControls
#eval NativeProof.Frames.Storage.Memory.Samples.rows.forM fun row => IO.println row
LEAN
[[ $(wc -l < "$work/counts.txt") == 192 ]]
"$work/actual" owners > "$work/holders.txt"
cmp "$work/counts.txt" "$work/holders.txt"

# Copy into another Arc after promoting the source. The original 94
# value and tag observations still match, but holder counts must differ.
sed 's/Some(self.snapshot())/Some(match self.snapshot() { Self::Shared(v) => Self::Shared(Arc::new((*v).clone())), copy => copy })/' \
    "$work/original.rs" > "$work/slot.inc.rs"
run separate
cmp "$work/lean.txt" "$work/separate.txt"
"$work/separate" owners > "$work/clones.txt"
if cmp -s "$work/counts.txt" "$work/clones.txt"; then
    echo 'missed independently allocated Arc snapshots' >&2
    exit 1
fi
echo 'Matched 192 Arc ownership cases and detected independently allocated snapshots.'
