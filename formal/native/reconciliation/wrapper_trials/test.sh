#!/bin/sh
set -eu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/wrapper_trials
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# Reproduce reports from the original probe comparison. The reports have
# different key order, and both authenticate every packet member.
mkdir raw corrected
for dir in raw corrected; do
    for f in trees.json bindings.json spans.json TopWrappers.lean TopControl.lean \
             TopPaths.lean top_probe.h top_native.py controls.json; do
        : >"$dir/$f"
    done
done
cat >raw/native.txt <<'DATA'
begin 0 A64
attempt 221 0
event __EndCycle
end 0 0
begin 1 A64
attempt -1 0 3735928559 14 10
event PMUEvent 8
end 0 0
begin 2 A64
attempt 221 0
event __EndCycle
end 0 0
begin 3 A64
attempt 221 0
event __EndCycle
end 0 0
begin 4 A64
event TakePendingInterrupts 0 1 1 1 1 1 1
event UsingAArch32
event AArch64_TakePhysicalSErrorException 1
event __EndCycle
end 4100 0
begin 5 A64
attempt 221 0
event __EndCycle
end 0 0
begin 6 A64
attempt 221 0
event __EndCycle
end 0 0
begin 7 T16
event __DecodeT16 4096 4660
end 4100 -1
begin 8 A64
attempt 221 0
event __EndCycle
end 0 0
begin 9 A64
attempt 221 0
event __EndCycle
end 0 0
DATA
cat >raw/report.json <<'DATA'
{
  "model": "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748",
  "sources": {
    "a": "s",
    "b": [
      1,
      2
    ]
  },
  "instructions": 9,
  "controls": [
    1,
    3
  ],
  "predicates": [
    "t"
  ],
  "files": {
    "trees.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "bindings.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "spans.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopWrappers.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopControl.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopPaths.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "top_probe.h": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "top_native.py": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "controls.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "native.txt": "3e9f6977d7e1061f78bfac8b6195503e440f7de95313b6e7b31410a29a65f2e2"
  },
  "native": {
    "trace": "3e9f6977d7e1061f78bfac8b6195503e440f7de95313b6e7b31410a29a65f2e2"
  }
}
DATA
cat >corrected/native.txt <<'DATA'
begin 0 A64
attempt 221 0
event __EndCycle
end 0 0
begin 1 A64
attempt -1 0 3735928559 14 10
event PMUEvent 8
end 0 0
begin 2 A64
attempt 221 0
event __EndCycle
end 0 0
begin 3 A64
attempt 221 0
event __EndCycle
end 0 0
begin 4 A64
event TakePendingInterrupts 0 1 1 1 1 1 1
event UsingAArch32
event AArch64_TakePhysicalSErrorException 1
event __EndCycle
end 4100 0
begin 5 A64
attempt 221 0
event __EndCycle
end 0 0
begin 6 A64
attempt 221 0
event __EndCycle
end 0 0
begin 7 T16
event __DecodeT16 4096 4660
end 4098 -1
begin 8 A64
attempt 221 0
event __EndCycle
end 0 0
begin 9 A64
attempt 221 0
event __EndCycle
end 0 0
begin 10 A64
attempt -1 0 3735928559 14 10
event UsingAArch32
event AArch64_TakePhysicalSErrorException 1
event __EndCycle
end 4100 0
DATA
cat >corrected/report.json <<'DATA'
{
  "model": "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748",
  "sources": {
    "b": [
      1,
      2
    ],
    "a": "s"
  },
  "instructions": 9,
  "controls": [
    1,
    3
  ],
  "predicates": [
    "t"
  ],
  "files": {
    "trees.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "bindings.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "spans.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopWrappers.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopControl.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "TopPaths.lean": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "top_probe.h": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "top_native.py": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "controls.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "native.txt": "fd792b49ea9b90709d3c7a8ec1430bcbbd788a7f7afee95045fff28c80200c9c"
  },
  "native": {
    "trace": "fd792b49ea9b90709d3c7a8ec1430bcbbd788a7f7afee95045fff28c80200c9c"
  },
  "corrected": {
    "sha256": "dfca2f7acb0fdc5a834a1008ea01697594e09b8db6a576d56fbb6d264025e887"
  }
}
DATA
cat >original.json <<'DATA'
{
  "raw": "3e9f6977d7e1061f78bfac8b6195503e440f7de95313b6e7b31410a29a65f2e2",
  "corrected": "fd792b49ea9b90709d3c7a8ec1430bcbbd788a7f7afee95045fff28c80200c9c",
  "common_cases": 10,
  "unchanged_cases": 9,
  "trial_7_final_pc": [
    4100,
    4098
  ],
  "trial_10": "pending SError routed directly to physical handler",
  "rejected": [
    "wrong PC",
    "wrong payload",
    "extra post hook",
    "missing cycle",
    "different retry"
  ]
}
DATA
"$bin" raw corrected result
cmp original.json result
refuse raw corrected result
cmp original.json result
refuse corrected raw other
cp corrected/native.txt original
cp corrected/report.json before
echo mismatch >corrected/bindings.json
refuse raw corrected other
: >corrected/bindings.json
for edit in 's/end 4098/end 4100/' 's/Exception 1/Exception 0/' \
            's/UsingAArch32/SPEPostExecution/' '/event __EndCycle/d' \
            's/attempt 221/attempt 222/' 's/begin 9/begin 8/'; do
    sed "$edit" original >corrected/native.txt
    # Update both digest fields to reach the actual trace comparison.
    hash=$(shasum -a 256 corrected/native.txt | cut -d' ' -f1)
    sed "s/fd792b49ea9b90709d3c7a8ec1430bcbbd788a7f7afee95045fff28c80200c9c/$hash/g" before >corrected/report.json
    refuse raw corrected other
done
cp original corrected/native.txt
for edit in 's/"predicates"/"other"/' 's/"instructions": 9/"instructions": 8/' \
            's/dfca2f7a/00000000/' 's/trees.json/..\/out/'; do
    sed "$edit" before >corrected/report.json
    refuse raw corrected other
done
cp before corrected/report.json
for dir in raw corrected; do
    cp "$dir/report.json" "$dir/old"
    for name in top_control.py top_probes.mkt top_probes.toml top_probes.json \
        wrapper_repair.mkt wrapper_repair.toml wrapper_repair.json wrapper_repair.lean.in; do
        : >"$dir/$name"
    done
    jq '.files |= (.["top_native.py"] as $pin | del(.["top_native.py"]) |
        . + {"top_control.py":$pin, "top_probes.mkt":$pin, "top_probes.toml":$pin,
             "top_probes.json":$pin, "wrapper_repair.mkt":$pin, "wrapper_repair.toml":$pin,
             "wrapper_repair.json":$pin, "wrapper_repair.lean.in":$pin})' "$dir/old" >"$dir/report.json"
    if [ "$dir" = raw ]; then refuse raw corrected other; fi
done
"$bin" raw corrected new
cmp original.json new
cp corrected/report.json fresh
for name in top_control.py top_probes.mkt top_probes.toml top_probes.json \
        wrapper_repair.mkt wrapper_repair.toml wrapper_repair.json wrapper_repair.lean.in; do
    echo changed >"corrected/$name"
    hash=$(shasum -a 256 "corrected/$name" | cut -d' ' -f1)
    jq --arg file "$name" --arg hash "$hash" '.files[$file]=$hash' fresh >corrected/report.json
    refuse raw corrected other
    : >"corrected/$name"
    jq --arg file "$name" 'del(.files[$file])' fresh >corrected/report.json
    refuse raw corrected other
done
# The native driver binds its scripts and every reader source.
for dir in raw corrected; do
    for name in top_control.sh step_host.sh step_control/src/main.mkt step_control/src/lower.mkt \
        top_probes/src/main.mkt wrapper_repair/src/main.mkt; do
        mkdir -p "$dir/$(dirname "$name")"
        : >"$dir/$name"
    done
    jq '.files |= (.["top_native.py"] as $pin | del(.["top_native.py"]) |
        . + {"top_control.sh":$pin, "step_host.sh":$pin, "step_control/src/main.mkt":$pin,
             "step_control/src/lower.mkt":$pin, "top_probes/src/main.mkt":$pin,
             "wrapper_repair/src/main.mkt":$pin})' "$dir/old" >"$dir/report.json"
    if [ "$dir" = raw ]; then refuse raw corrected other; fi
done
"$bin" raw corrected native
cmp original.json native
cp corrected/report.json fresh
for name in top_control.sh step_host.sh step_control/src/main.mkt step_control/src/lower.mkt \
        top_probes/src/main.mkt wrapper_repair/src/main.mkt; do
    echo changed >"corrected/$name"
    hash=$(shasum -a 256 "corrected/$name" | cut -d' ' -f1)
    jq --arg file "$name" --arg hash "$hash" '.files[$file]=$hash' fresh >corrected/report.json
    refuse raw corrected other
    : >"corrected/$name"
    jq --arg file "$name" 'del(.files[$file])' fresh >corrected/report.json
    refuse raw corrected other
done
for name in top_control.py top_probes.mkt; do
    jq --arg file "$name" '.files[$file]=.files["top_control.sh"]' fresh >corrected/report.json
    refuse raw corrected other
done
test ! -e other
echo "Checked both packets, trace edits with updated digests, context and publication"
finished=yes
