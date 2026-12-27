#!/bin/sh
# Hash compact UTF-8 JSON (including its final newline) captured independently
# from the previous input builders. This covers exact source bytes, Lean shapes,
# ordered changed rows and every counterexample assignment.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-input-tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
inputs="$tmp/target/debug/s1_inputs"
fixtures="$here/fixtures"

reference() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$tmp/result")
    else
        hash=$(shasum -a 256 < "$tmp/result")
    fi
    if [ "${hash%% *}" != "$2" ]; then
        echo "$1 input batch changed" >&2
        exit 1
    fi
}

printf '[' > "$tmp/batch"
separator=
check() {
    "$inputs" "$fixtures/$1.json" > "$tmp/result"
    reference "$1" "$2"
    printf '%s' "$separator" >> "$tmp/batch"
    cat "$tmp/result" >> "$tmp/batch"
    separator=,
}
check Array bbfac16da90b8b241d0e65ab8e8a9093e3f9308640b9044dd1ff5c2bc705e474
check Cross a3ecf5ae2717c8a74bf29322cb3754608c9381f535570d8398961b3b27ecf282
check Multi 881042f0e06ed35197fc3217a2c0b0121d8f2eb062e3e91910e4ff4dead1a5fb
check Chain ff26e0e2288d1981614f72860fabf31ddc4f4f4293c6a383085fbbf3c3ff4f7a
check Forest b7bd1524b9005573da6faac18b66d5271831624b2efc95d5684b2213f12c8d0a
check Grid 5007e031f9d7dc3240a57e523d518e88005c9bfd6090da19938951ee3c80421a
check Nest 38ae870579fa0fff1e4df431fe8258752fa9e9c087553003c61aeee8f444ca90
check Weighted d1791f99eaa5e1e8a37ff017872d8331e8078da02c929457fc442cabc4e40430
check Interleave 3fe9b2f452aa01c7fba8e95e5351f914888383bc22c00961ea7d3103d435fd15
check Dispatch 84732a3587a7c55c1236c8a12f5f855f4563306938e961d18ba611280da5b50f
check Blend 3d07960d51d53f6aa5cab5cb0ebc795fe27572f78aba3a6fd4628a4e6cf456b4
check DualMix f63b6ff00451ecc8685d7d354d73ca02cb740e57a14869b6ccfaeb077cc11172
check SplitMix 6b3d4ae689d945922c66db63879a7bca5153e4096460fe9d279db1aea30680da
check FrameLoop b54f22123b7869a8e21181b8c89f1daba31eff7b3244618754bf997fe3457925
check SignedTree f2d08d7f907fb779df9d7546973cc5933190261fb8d82b6a776eee8faa46e3b8
check WideMix 4934ae9b5aadfb8d7fe784f57e4810b8fac6da41f86c3cceeb36d613f31dcfdf
check MultiFrame ff79f4f93b4526275ba37cb451b04a50e6e901aad52d4e2f28a7e495922f6731
check ScatterMix f1bfa4829aa025a992a7437aa27d640df2d25608bf33c144e6e9ca031fe3955a
check Woven fc29ee2d94cd398bdacea3a7b17f29a9583dac2acd6b4eef03629ece73fe3119
printf ']\n' >> "$tmp/batch"

# The original 101 module names, 409 baseline conclusions and 322 control
# conclusions, including ArrayStores and Chain's unnumbered root names.
"$here/../case_plan.sh" < "$tmp/batch" > "$tmp/result"
reference plans 14c236d9d6ec9eeb73d9c7c3cf393c077ac014ac899e6e27268f2b688b97bf7b

reject() {
    sed "$2" "$fixtures/$1.json" > "$tmp/changed"
    if cmp -s "$fixtures/$1.json" "$tmp/changed" || "$inputs" "$tmp/changed" > /dev/null 2> "$tmp/error"; then
        echo "missing rejection for $1 $2" >&2
        exit 1
    fi
    grep -q '^invalid S1 fixture description or inconsistent edit$' "$tmp/error"
}
reject Array 's/"order": "abx"/"order": "aax"/'
reject Array 's/"sizes": \[8\]/"sizes": [9]/'
reject Array 's/"read": "x"/"read": "z"/'
reject Array 's/"mid", "+"/"mid", "times"/'
reject Cross 's/"mode": "Drop"/"mode": "Move"/'
reject Multi 's/"q", null/"x", null/'
reject Chain 's/"Chain"/"Unknown"/'
reject Chain 's/"Branch"/"Bad name"/'
reject Chain 's/"Oversize"/"9invalid"/'
reject Chain 's/"core": "c57/"core": "g57/'
reject Chain 's/"pqr"/"xyz"/'
reject Chain 's/"qrp", 6, 6, 4/"qrp", 5, 6, 4/'
reject Chain 's/"rows": \[13, 14/"rows": [13, 13/'
reject Chain 's/"rows": \[13, 14/"rows": [13, 99/'
reject Chain 's/"values": {}/"missing": {}/'
reject Chain 's/main::fill#s10/unknown#s10/'
reject Forest 's/"posts": null/"posts": [[0]]/'
reject Grid 's/"guard": \[0, \["n", 1\], 128\]/"guard": [0, 0]/'
reject Grid 's/main::fill#s11.bounds.1/unknown#s11.bounds.1/'
reject Grid 's/, "main::fill#s11.bounds.1"//'
reject Weighted 's/"||"/"xor"/'
for family in Nest Interleave Dispatch Blend; do
    reject "$family" 's/"posts": \[\[[^]]*\]/"posts": [[0]/'
done
reject DualMix 's/"domains":/"missing":/'
reject SplitMix 's/"domains":/"missing":/'
reject FrameLoop 's/"root": 0/"root": 1/'
reject MultiFrame 's/"right": 11/"right": -1/'
reject SignedTree 's/"mul", 4, 0/"mul", 80, 0/'
reject WideMix 's/"ends":/"missing":/'
reject ScatterMix 's/"loans":/"missing":/'
reject Woven 's/"threshold":/"missing":/'
echo "All 19 S1 batches and plans matched. The generator rejected all malformed edits."
