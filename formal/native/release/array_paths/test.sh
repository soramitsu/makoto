#!/bin/sh
# Replay the original body and one low-bit change at every word.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/array_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$1" "$temp/edit" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo "Unexpected acceptance of $1 $2" >&2
        exit 1
    fi
}

# Interleave unrelated names and constructors. The indices address the
# original Core table, while the bound fragments keep declaration order.
jq -nc '
  def fn($m; $n): {name:{module:$m,name:$n}};
  def payload($n): fn("payload";$n);
  {fns:[payload("put_le"),fn("unrelated";"read_array"),payload("read_array"),
        fn("encoder";"write_array"),payload("array_stride"),payload("get_le"),payload("write_array")],
   types:[{Struct:fn("encoder";"Writer")},{Enum:payload("Layout")},{Enum:payload("Other")},
          {Enum:payload("Option")}]}' > "$temp/core"
for family in reader writer encoder; do
    "$bin" "$family-core" "$temp/core" > "$temp/$family-core"
    jq -cj '.[3]' "$temp/$family-core" > "$temp/fragment"
    jq -e --arg hash "$(digest "$temp/fragment")" '.[2]==$hash' "$temp/$family-core" >/dev/null
    for edit in '.fns+=.fns' '.fns=[]'; do
        jq -c "$edit" "$temp/core" > "$temp/edit"
        reject "$family-core" "$edit"
    done
done
jq -es '
  def ids: [.[0],.[1],(.[3][0]|map(.name.name)),(.[3][1]|map((.Struct//.Enum).name.name))];
  (.[0] | ids)==[2,null,["read_array","array_stride","get_le"],["Layout","Option"]] and
  (.[1] | ids)==[6,null,["put_le","array_stride","write_array"],["Layout","Option"]] and
  (.[2] | ids)==[3,6,["put_le","read_array","write_array","array_stride","get_le","write_array"],
                         ["Writer","Layout","Option"]]' \
    "$temp/reader-core" "$temp/writer-core" "$temp/encoder-core" >/dev/null

xxd -r -p "$here/writer.hex" > "$temp/body"
test "$(digest "$temp/body")" = e7dbaf2268a25ea2f49a65c14fbb2f65f8030005852d85f7d2028a69d2862659
"$bin" rows "$temp/body" > "$temp/rows"
"$bin" stores "$temp/body" > "$temp/stores"
original=0d381e805648b994636bb60b2a1d0bfa2508e81b38e415e734306cc22eced8a7
test "$(digest "$temp/rows")" = "$original"
test "$(digest "$temp/stores")" = 4458254bd2372c89cd7f5e8804707ef2dc0914a5373a9040ed11f71ee52ec661

progress() {
    "$bin" progress "$1" "$2" "$here/../array_write_progress.lean.inc" \
        "$here/../array_write_progress_machine.lean.inc" "$here/completion.lean.inc"
}
progress "$temp/body" "$here/metadata.json" > "$temp/progress"
test "$(digest "$temp/progress")" = a5179bbcc067b36b978b2b7152d50e6f05e16129bef8246fb82585d020611b22
bound_writer() {
    "$bin" bound-writer "$temp/body" "$1" "$here/../array_write_progress.lean.inc" \
        "$here/../array_write_progress_machine.lean.inc" "$here/completion.lean.inc"
}
jq '.lanes=[[1,0,0,0,0,0,0,0,null],[1,null],[null]]' "$here/metadata.json" > "$temp/lanes"
bound_writer "$temp/lanes" > "$temp/bound"
cmp "$temp/progress" "$temp/bound"
jq '.lanes[0][1]=1' "$temp/lanes" > "$temp/edit"
if bound_writer "$temp/edit" > "$temp/out" 2> "$temp/error"; then exit 1; fi
test ! -s "$temp/out"
grep -qx 'unexpected header layout' "$temp/error"
sed 's/d1f5d3b/01f5d3b/' "$here/metadata.json" > "$temp/changed"
if progress "$temp/body" "$temp/changed" > "$temp/out" 2> "$temp/error"; then exit 1; fi
test ! -s "$temp/out"
grep -qx 'array writer, stride or header writer Core changed' "$temp/error"

# The Compact control uses X8 (capacity) in place of X15 (cursor).
sed '42s/^60692f38$/60692838/' "$here/writer.hex" | xxd -r -p > "$temp/edit"
reject compact one-past-end
grep -qx 'incorrect register or buffer offset' "$temp/error"
if progress "$temp/edit" "$here/metadata.json" > "$temp/out" 2> "$temp/error"; then exit 1; fi
test ! -s "$temp/out"
grep -qx 'array writer machine body changed' "$temp/error"
sed '$d' "$here/writer.hex" | xxd -r -p > "$temp/edit"
reject rows truncated
reject stores truncated

# Expected results from the original symbolic interpreter. The separate
# production image digest and the fixed instruction checks still apply.
i=0
while [ "$i" -lt 153 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$here/writer.hex" | xxd -r -p > "$temp/edit"
    case "$i" in
        0|2|3|5|6|7|8|9|10|12|13|14|15|16|17|18|19|20|21|23|25|26|27|28|29|30|31|32|33|\
        35|36|37|38|41|42|44|48|49|50|51|52|53|54|55|56|57|59|63|64|65|66|67|68|69|70|\
        75|76|78|79|80|81|82|85|86|90|92|93|94|138|139|140|141|142|143|144|146|150|151|152)
            reject rows "$i"
            expected='' ;;
        77) expected=3748d19b981f8b7c66eccaabcc755d732af874d1c4c3080f33dcd25f6893a3b0 ;;
        87) expected=b4cdd6edd7ab03f1b528d9f0c0c1e21f6b7e9caa4213dd8901bebe60768cc0ac ;;
        89) expected=acd75b72979842f06b4302c1173b9183bfaa5fd35c17491081aee31dd7e13d7b ;;
        *) expected=$original ;;
    esac
    if [ -n "$expected" ]; then
        "$bin" rows "$temp/edit" > "$temp/out"
        test "$(digest "$temp/out")" = "$expected"
    fi
    i=$((i+1))
done
echo 'Matched 20 paths, six store sites, the Compact control and 153 word edits'

reader() {
    "$bin" reader "$1" "$2" "$here/../array_read_progress.lean.inc" \
        "$here/../array_read_progress_machine.lean.inc" "$here/reader.lean.inc"
}
slots() {
    "$bin" slots "$temp/read" "$temp/body" "$1" "$here/../link_slot_memory_arrays.lean.inc"
}
xxd -r -p "$here/reader.hex" > "$temp/read"
test "$(digest "$temp/read")" = 4c1c555aa95264c5d04ed18945657ca0d47895f7c0c472a151e1ab279696b9a7
reader "$temp/read" "$here/reader.json" > "$temp/reader"
test "$(digest "$temp/reader")" = 98bcf4a455202377628d44d901602efab3c404cd553430353f799b2b07b4a8fc
slots "$here/slots.json" > "$temp/slots"
test "$(digest "$temp/slots")" = 723fade58f531a6ddb38d2f5870ee2ce40f366b03b62b6ca9883172fe8ed2be6

# The container lift supplies the ordinary offsets. The progress check
# also accounts for all six words in the two unreachable arithmetic arms.
for i in 49 50 51 70 71 72; do
    sed "$((i+1))s/.*/00000000/" "$here/reader.hex" | xxd -r -p > "$temp/edit"
    if reader "$temp/edit" "$here/reader.json" > "$temp/out" 2> "$temp/error"; then exit 1; fi
    test ! -s "$temp/out"
    grep -Fqx "unexpected instruction at +$(printf '0x%x' "$((i*4))")" "$temp/error"
done
for change in '.lanes[0] |= .[:-1]' '.seen |= .[:-1]' '.core_bound = ""'; do
    jq "$change" "$here/reader.json" > "$temp/changed"
    if reader "$temp/read" "$temp/changed" > "$temp/out" 2> "$temp/error"; then exit 1; fi
    test ! -s "$temp/out"
done
for side in reader writer; do
    for key in pc machine_sha256 image_sha256; do
        jq --arg side "$side" --arg key "$key" '.[$side].progress[$key] = (if $key == "pc" then 0 else "0"*64 end)' "$here/slots.json" > "$temp/changed"
        if slots "$temp/changed" > "$temp/out" 2> "$temp/error"; then exit 1; fi
        test ! -s "$temp/out"
    done
    if [ "$side" = reader ]; then sites=63; else sites='30 41 54 80 90 140'; fi
    for site in $sites; do
        jq ".$side.static -= [$site]" "$here/slots.json" > "$temp/changed"
        if slots "$temp/changed" > "$temp/out" 2> "$temp/error"; then exit 1; fi
        test ! -s "$temp/out"
        grep -qx 'store inventory disagrees with progress proof' "$temp/error"
    done
done
echo 'Matched reader and store inventory, rejected nine reader edits and 13 crossed store observations'

if [ "${ARRAY_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    jq -jr '.[0]' progress > ArrayWriteProgress.lean
    test "$(digest ArrayWriteProgress.lean)" = 7356c4b982fe5199e59d1f2ec13c3d97046646cc22b25729e16de0640726048d
    lean -j1 -DwarningAsError=true -o ArrayWriteProgress.olean ArrayWriteProgress.lean
    LEAN_PATH=. leanchecker ArrayWriteProgress
    cp "$here/../../Flow.lean" Flow.lean
    { echo 'import Flow'; cat "$here/../guards.lean.inc"; } > GuardModel.lean
    cp "$here/../link_register.lean.inc" LinkRegister.lean
    cp "$here/../link_slot_memory.lean.inc" LinkSlotMemory.lean
    cp "$here/../link_slot_memory_arguments.lean.inc" SlotArguments.lean
    jq -jr '.[0]' reader > ArrayReadProgress.lean
    jq -jr '.[0]' slots > ArrayStoreWindows.lean
    for name in Flow GuardModel LinkRegister LinkSlotMemory SlotArguments ArrayReadProgress ArrayStoreWindows; do
        LEAN_PATH=. lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
        LEAN_PATH=. leanchecker "$name"
    done
    {
        echo 'import ArrayWriteProgress'
        echo 'namespace Norito.Release.ArrayWriteProgress'
        jq -r '.[0]' stores
        echo 'end Norito.Release.ArrayWriteProgress'
    } > ArrayOffsets.lean
    LEAN_PATH=. lean -j1 -DwarningAsError=true -o ArrayOffsets.olean ArrayOffsets.lean
    LEAN_PATH=. leanchecker ArrayOffsets

    # Bind the actual replayed child and its receipt to the 50-word caller.
    jq --arg proof "$(digest ArrayWriteProgress.lean)" --arg obj "$(digest ArrayWriteProgress.olean)" \
        '.[1] + {proof_sha256:$proof,olean_sha256:$obj}' progress > child
    xxd -r -p "$here/encoder.hex" > wrapper
    test "$(digest wrapper)" = ff99339106bc65a68deecb02b589cd31b7f1a1ee2301e02414bfd8a35163ce67
    encoder() {
        "$bin" encoder "$1" "$here/encoder.json" "$2" child ArrayWriteProgress.lean "$3" \
            "$here/../encoder_array_progress.lean.inc" "$here/encoder.lean.inc"
    }
    encoder wrapper body ArrayWriteProgress.olean > result
    bound_encoder() {
        "$bin" bound-encoder wrapper "$1" body child ArrayWriteProgress.lean ArrayWriteProgress.olean \
            "$here/../encoder_array_progress.lean.inc" "$here/encoder.lean.inc"
    }
    jq '.core_bound="83ac69ce81e0be6f01663dbf629bf87024839cd4809749a2c49efe5760f60155"' \
        "$here/encoder.json" > bound.json
    bound_encoder bound.json > bound
    cmp result bound
    if bound_encoder "$here/encoder.json" > out 2> error; then exit 1; fi
    test ! -s out
    grep -qx 'array writer, stride or header writer Core changed' error
    # Hash the full report before jq can round the 70-bit instruction bound.
    test "$(digest result)" = 7d17d8dd3874c41bcbc1671d6221b3b24621bbaac06d6e1e6fad4fc88cde096b
    jq -jr '.[0]' result > EncoderArray.lean
    test "$(digest EncoderArray.lean)" = 2aa9a660da2e69e5b08d9b9124c34ecfcc34aa9ce23ae7483ad7410687fde4d0
    LEAN_PATH=. lean -j1 -DwarningAsError=true -o EncoderArray.olean EncoderArray.lean
    LEAN_PATH=. leanchecker EncoderArray
    sed '19s/^e3030091$/e3430091/' "$here/encoder.hex" | xxd -r -p > wrong
    if encoder wrong body ArrayWriteProgress.olean > out 2> error; then exit 1; fi
    test ! -s out
    grep -qx 'array input descriptor setup changed' error
    if encoder wrapper wrong ArrayWriteProgress.olean > out 2> error; then exit 1; fi
    test ! -s out
    grep -qx 'array payload proof does not match this linked target' error
    if encoder wrapper body ArrayOffsets.olean > out 2> error; then exit 1; fi
    test ! -s out
    grep -qx 'array payload proof does not match this linked target' error
    echo 'Replayed the encoder handoff and rejected a changed descriptor, payload and object'
fi
