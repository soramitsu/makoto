#!/bin/sh
# A small archive exercises the reader's bindings without a signed library or
# Lean installation. The local files below stand in for observed compiler I/O.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/open-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 1 ]; then
    case $1 in /*) check=$1 ;; *) check=$PWD/$1 ;; esac
else
    cp -R "$here/open_reader/src" "$here/open_reader/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    check=$tmp/target/debug/open_reader
fi
cd "$tmp"
reject() {
    if "$check" "$@" > partial 2> log || [ -s partial ]; then
        echo "accepted changed input to $1" >&2
        exit 1
    fi
}
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
mkdir proofs-crc work
echo '{"proof_directory":"proofs-crc","helper":"wrong"}' > full.json
cp full.json proofs-crc/full.json
test "$("$check" archive crc . full.json)" = proofs-crc
echo '{}' > proofs-crc/full.json
reject archive crc . full.json
echo '{}' > full.json
test "$("$check" archive crc . full.json)" = .
echo '{"proof_directory":"proofs-../../other"}' > frame.json
reject archive frame . frame.json
echo '{"proof_directory":"proofs-x","proof_directory":"."}' > frame.json
reject archive frame . frame.json

f=proofs-frame
o=$f/frame-reader
h=$f/header
n=$f/native-frame
p=proofs-result
mkdir -p "$o/observed" "$o/calls" "$n" "$h/bounds" "$h/header" "$f/inputs" \
    pin/audit/Norito pin/.lake/build/lib/lean/audit/Norito "$p/registers"
echo linked > image
echo original > "$f/inputs/image"
echo helper > work/helper
echo '{"uuid":"ok"}' > work/packaging
echo '{"identity":{"core":"c","ofuda":"o","definitions":"d","image_sha256":"'"$(hash image)"'"},
 "signed":{"count":1},"native":{"paths":35},"helper":40,"call":{"callee":40,"bl":2483033719},
 "stack_bytes":{"maximum":160},"mutation_controls":{},
 "headers":{"inspect_header":[10,[1]],"inspect_header_bounded":[20,[2]],"read_word":[30,[3]]}}' > work/observations
echo '{"helper":"Norito.Release.CrcFullRead.fromCall","every_return":"Norito.Release.CrcFullRead.refines",
 "image_sha256":"'"$(hash image)"'","packaging":{"reference_image_sha256":"'"$(hash "$f/inputs/image")"'","uuid":"ok"},
 "signed":{"count":1},"helper_sha256":"'"$(hash work/helper)"'","crc_table_sha256":"table"}' > full.json
base=$(hash "$f/inputs/image")
common='"core":"c","ofuda":"o","image_sha256":"'"$base"'"'
for name in FrameOpenObserved FrameOpenCalls HeaderObserved HeaderContracts OpenRegisters openPost; do
    printf '%s' "$name" > work/"$name"
done
cp work/FrameOpenObserved "$o/observed/FrameOpenObserved.lean"
cp work/FrameOpenCalls "$o/calls/FrameOpenCalls.lean"
sed 's/SIGNED_POST/openPost/g' "$here/frame_open_source.lean.inc" > "$o/FrameOpenSource.lean"
cp "$here/frame_open_link.lean.inc" "$o/FrameOpenLink.lean"
cp "$here/frame_open_memory.lean.inc" "$o/FrameOpenMemory.lean"
cp "$here/frame_open_crc.lean.inc" "$n/FrameOpenChecksum.lean"
cp work/HeaderObserved "$h/HeaderObserved.lean"
cp work/HeaderContracts "$h/HeaderContracts.lean"
sed 's/WRAPPER_PC/10/g;s/HEADER_PC/20/g' "$here/header_link.lean.inc" > "$h/HeaderLink.lean"
cp "$here/ControlBounds.lean.inc" "$h/bounds/ControlBounds.lean"
echo padding > pin/audit/Norito/FramePadding.lean
echo object > pin/.lake/build/lib/lean/audit/Norito/FramePadding.olean
printf 'first\nsecond\nthird\n' > work/declarations
cp work/declarations "$h/bounds/Transitive.lean"
cp "$here/streaming_header.lean.inc" "$h/header/StreamingHeader.lean"
cat >> "$h/header/StreamingHeader.lean" <<'HEADER'
def wrapper : Array Nat := #[1]
def header : Array Nat := #[2]
def readWordCode : Array Nat := #[3]
HEADER
find "$f" -name '*.lean' | while IFS= read -r file; do echo object > "${file%.lean}.olean"; done
for dir in "$o/observed" "$o/calls" "$h" "$p/registers"; do
    echo clauses > "$dir/problem.cnf"
    echo witness > "$dir/refutation.lrat"
done
cnf=$(hash "$h/problem.cnf")
lrat=$(hash "$h/refutation.lrat")
echo '{"image_sha256":"'"$base"'","transitive":{"source_sha256":"'"$(hash "$h/bounds/Transitive.lean")"'"}}' > "$h/bounds/bounds.json"
echo '{"image_sha256":"'"$base"'","source_sha256":"'"$(hash "$h/header/StreamingHeader.lean")"'"}' > "$h/header/streaming-header.json"
cat > "$n/frame-success-crc.json" <<JSON
{$common,"modules":{"FrameOpenChecksum":"$(hash "$n/FrameOpenChecksum.lean")"},
 "module_sha256":{"FrameOpenChecksum":"$(hash "$n/FrameOpenChecksum.olean")"}}
JSON
cat > "$h/header-source.json" <<JSON
{$common,"projection_sha256":"$(hash work/HeaderObserved)","source_native_join_sha256":"$(hash "$h/HeaderLink.lean")",
 "generated_postconditions_sha256":"$(hash work/HeaderContracts)","dimacs_sha256":"$cnf","lrat_sha256":"$lrat"}
JSON
cat > "$o/open-frame-source.json" <<JSON
{$common,"signed_headers_sha256":"$(hash "$h/header-source.json")","crc_caller_sha256":"$(hash "$n/frame-success-crc.json")",
 "theorem":"Norito.Release.FrameOpen.physical","open_post_sha256":"$(hash work/openPost)","native":{"paths":35},
 "modules":{"FrameOpenCalls":{"source":"$(hash work/FrameOpenCalls)","cnf":"$cnf","lrat":"$lrat"},
 "FrameOpenObserved":{"source":"$(hash work/FrameOpenObserved)","cnf":"$cnf","lrat":"$lrat"}}}
JSON
cat > "$f/frame-contracts.json" <<JSON
{$common,"definitions":"d","source":{"count":1},"entries":{"frame::open_frame":"Norito.Release.FrameOpen.physical"},
 "receipts":{"opened":"$(hash "$o/open-frame-source.json")","headers":"$(hash "$h/header-source.json")",
 "native_frame":"$(hash "$n/frame-success-crc.json")"}}
JSON
jq '.proof_directory="proofs-frame"' "$f/frame-contracts.json" > frame.json
test "$("$check" archive frame . frame.json)" = "$f"
set -- work "$f" "$here" pin image full.json
"$check" plan "$@" > work/plan
jq -e '(.files|length)==13 and (.assertions|length)==3' work/plan >/dev/null
cp work/observations saved
for change in '.call.bl=0' '.call.callee=1' '.identity.core="old"' '.native.paths=34' \
    '.signed.count=2' '.headers.read_word[1]=[4]' '.headers.inspect_header[0]=11'; do
    jq "$change" saved > work/observations
    reject plan "$@"
done
cp saved work/observations
for file in work/openPost work/declarations "$o/FrameOpenLink.lean" "$h/header-source.json" "$n/FrameOpenChecksum.olean" \
    "$o/calls/problem.cnf" "$h/refutation.lrat" work/helper; do
    cp "$file" saved
    echo altered >> "$file"
    reject plan "$@"
    cp saved "$file"
done
cp "$here/frame_open_physical.lean.inc" "$p/OpenPhysical.lean"
cp work/OpenRegisters "$p/registers/OpenRegisters.lean"
echo module > "$p/OpenPhysical.olean"
echo module > "$p/registers/OpenRegisters.olean"
object=$(hash "$p/OpenPhysical.olean")
registers=$(hash work/OpenRegisters)
cat > resolved <<JSON
{"sat":{"source":"$registers","cnf":"$cnf","lrat":"$lrat"},
 "bound":{"CrcFullRead":"a","FrameOpenMemory":"b","HeaderObserved":"c","FrameOpenCalls":"d","CrcWideResult":"e"},
 "modules":{"OpenPhysical":{"source_sha256":"$(hash "$p/OpenPhysical.lean")","object_sha256":"$object"},
            "OpenRegisters":{"source_sha256":"$registers","object_sha256":"$object"}}}
JSON
jq '.modules += .bound' resolved > work/resolved
set -- "$@" frame.json "$p"
"$check" report "$@" > report
jq -e '(.assertions|length)==4 and (.recompiled_reader|length)==13 and .native.paths==35 and
       (.verifier_sources|has("frame_checks/src/main.mkt") and has("header_writer.sh") and has("literal_tools.sh") and
        has("frame_checks/binding.sh") and has("entry_archive/rebuild.sh") and has("open_reader/replay.sh") and
        has("open_reader/observe.sh") and has("entry_archive/imports.sh"))' report >/dev/null
cp work/resolved saved
for change in 'del(.modules.FrameOpenCalls)' '.bound.CrcWideResult="stale"' '.sat.lrat="wrong"'; do
    jq "$change" saved > work/resolved
    reject report "$@"
done
cp saved work/resolved
echo changed > "$p/OpenPhysical.olean"
reject report "$@"
echo 'Checked frame and CRC archives, reader projections, SAT inputs and resolved proof objects'
