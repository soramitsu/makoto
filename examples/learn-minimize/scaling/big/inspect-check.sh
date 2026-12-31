#!/bin/sh
# Check saved searches independently of the optimizer and its recorder.
set -eu
[ "$#" -eq 1 ] && [ -x "$1" ] || { echo "usage: $0 INSPECT_EXECUTABLE" >&2; exit 2; }
exe=$1
case $exe in /*) ;; *) exe=$PWD/$exe ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inspect.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
saved="$tmp/saved search.json"

check() {
    name=$1
    shift
    cat > "$tmp/expected"
    cp "$saved" "$tmp/before"
    if ! "$exe" learn --inspect "$saved" "$@" </dev/null > "$tmp/actual" ||
       ! cmp "$tmp/expected" "$tmp/actual" || ! cmp "$tmp/before" "$saved"; then
        echo "Inspection failed for $name $*" >&2
        exit 1
    fi
}

# Neighbouring 257-bit coordinates differ only in their low bit. The first
# minimum wins a tie, and the lower measurement outside the box is ignored.
n=115792089237316195423570985008687907853269984665640564039457584007913129639936
m=115792089237316195423570985008687907853269984665640564039457584007913129639937
cat > "$saved" <<EOF
{
 "schema":"makoto.learn.observations.v1", "item":"co\u0073t::\u00e9\"x\"",
 "teacher_model":"sha256:1234", "input_types":["BigInt","BigInt"],
 "output_type":"BigInt", "guide":"a\u005cb::g",
 "domain":{"kind":"box","min":[null,"-$m"],"max":["$n",null]},
 "observations":[
   {"value":"-$n","input":["$n","-$m"]},
   {"value":"-$m","input":["$n","-$n"]},
   {"input":["0","0"],"value":"-$m"}
 ],
 "outside_domain":[{"value":"-999999999999999999999999999999999999999999999999999999999999999999999999999999","input":["$m","0"]}]
}
EOF
check box <<EOF
cost::é"x"(BigInt, BigInt) -> BigInt
     1  [$n, -$m] -> -$n
*    2  [$n, -$n] -> -$m
     3  [0, 0] -> -$m
outside [$m, 0] -> -999999999999999999999999999999999999999999999999999999999999999999999999999999
Best measured output -$m at [$n, -$n], evaluation 2 of 3.
EOF
check box --json <<EOF
{"kind":"learn","report":{"best":{"evaluation":1,"input":["$n","-$n"],"value":"-$m"},"domain":{"kind":"box","max":["$n",null],"min":[null,"-$m"]},"evaluations":3,"guide":"a\\\\b::g","input_types":["BigInt","BigInt"],"item":"cost::é\"x\"","observations":[{"input":["$n","-$m"],"value":"-$n"},{"input":["$n","-$n"],"value":"-$m"},{"input":["0","0"],"value":"-$m"}],"output_type":"BigInt","outside_domain":[{"input":["$m","0"],"value":"-999999999999999999999999999999999999999999999999999999999999999999999999999999"}],"schema":"makoto.learn.observations.v1","teacher_model":"sha256:1234"},"schema":"makoto.kamotsu.message.v0"}
EOF

# Pool observations are identified by index, even when features coincide.
cat > "$saved" <<'EOF'
{"schema":"makoto.learn.observations.v1","item":"cost::loss","teacher_model":"sha256:1",
 "input_types":["i32"],"output_type":"u64","guide":null,
 "domain":{"kind":"numeric","rows":3,"digest":"sha256:2"},
 "observations":[{"value":"5","index":2,"input":["-7"]},{"value":"6","index":0,"input":["-7"]}],
 "outside_domain":[]}
EOF
check numeric <<'EOF'
cost::loss(i32) -> u64
*    1  input row 2 [-7] -> 5
     2  input row 0 [-7] -> 6
Best measured output 5 at input row 2 [-7], evaluation 1 of 2.
EOF
check numeric --json <<'EOF'
{"kind":"learn","report":{"best":{"evaluation":0,"index":2,"input":["-7"],"value":"5"},"domain":{"digest":"sha256:2","kind":"numeric","rows":3},"evaluations":2,"guide":null,"input_types":["i32"],"item":"cost::loss","observations":[{"index":2,"input":["-7"],"value":"5"},{"index":0,"input":["-7"],"value":"6"}],"output_type":"u64","outside_domain":[],"schema":"makoto.learn.observations.v1","teacher_model":"sha256:1"},"schema":"makoto.kamotsu.message.v0"}
EOF

cat > "$saved" <<'EOF'
{"item":"samples::energy","input_types":["&[u8]"],"output_type":"u64",
 "teacher_model":"sha256:3","schema":"makoto.learn.observations.v1","guide":null,
 "domain":{"kind":"sequence","rows":2,"features":["length"],"feature_min":[1],"digest":"sha256:4"},
 "outside_domain":[],"observations":[{"value":"2","index":1}]}
EOF
check sequence <<'EOF'
samples::energy(&[u8]) -> u64
*    1  input row 1 -> 2
Best measured output 2 at input row 1, evaluation 1 of 1.
EOF
check sequence --json <<'EOF'
{"kind":"learn","report":{"best":{"evaluation":0,"index":1,"value":"2"},"domain":{"digest":"sha256:4","feature_min":[1],"features":["length"],"kind":"sequence","rows":2},"evaluations":1,"guide":null,"input_types":["&[u8]"],"item":"samples::energy","observations":[{"index":1,"value":"2"}],"output_type":"u64","outside_domain":[],"schema":"makoto.learn.observations.v1","teacher_model":"sha256:3"},"schema":"makoto.kamotsu.message.v0"}
EOF

header='"schema":"makoto.learn.observations.v1","item":"f::g","teacher_model":"m","input_types":["BigInt"],"output_type":"BigInt"'
box='{"kind":"box","min":["0"],"max":["9"]}'
pool='{"kind":"numeric","rows":2,"digest":"d"}'
empty="{$header,\"domain\":$box,\"observations\":[],\"outside_domain\":[]}"
printf '%s\n' "$empty" > "$saved"
check empty <<'EOF'
f::g(BigInt) -> BigInt
No measurements in the domain.
EOF
check empty --json <<'EOF'
{"kind":"learn","report":{"best":null,"domain":{"kind":"box","max":["9"],"min":["0"]},"evaluations":0,"guide":null,"input_types":["BigInt"],"item":"f::g","observations":[],"output_type":"BigInt","outside_domain":[],"schema":"makoto.learn.observations.v1","teacher_model":"m"},"schema":"makoto.kamotsu.message.v0"}
EOF

# Validate the entire document before printing even its first row.
refuse() {
    name=$1
    shift
    case $name in
        missing-argument|extra-argument) expected=2 prefix='usage: learn --inspect ' ;;
        *) expected=1 prefix='error[K0603]: ' ;;
    esac
    status=0
    "$exe" learn --inspect "$@" </dev/null > "$tmp/actual" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$expected" ] || [ -s "$tmp/actual" ] ||
       [ "$(wc -l < "$tmp/error")" -ne 1 ] || ! grep -Fq "$prefix" "$tmp/error"; then
        echo "Expected refusal with a diagnostic and empty stdout for $name" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}
bad() {
    printf '%s\n' "$2" > "$saved"
    refuse "$1" "$saved"
}
rows() {
    bad "$1" "{$header,\"domain\":$2,\"observations\":[$3],\"outside_domain\":[${4-}]}"
}
refuse missing-file "$tmp/absent"
refuse missing-argument
refuse extra-argument "$saved" another
for doc in '' '[]' '{}' '{"schema":' "$empty{}"; do bad malformed "$doc"; done
bad schema "$(printf '%s' "$empty" | sed 's/observations.v1/observations.v2/')"
bad unknown-field "{\"extra\":false,$header,\"domain\":$box,\"observations\":[],\"outside_domain\":[]}"
bad guide "{\"guide\":42,$header,\"domain\":$box,\"observations\":[],\"outside_domain\":[]}"
bad input-types "$(printf '%s' "$empty" | sed 's/\["BigInt"\]/[false]/')"
bad missing-outside "{$header,\"domain\":$box,\"observations\":[]}"
for domain in '{"kind":"box","min":[],"max":[]}' '{"kind":"box","min":[null],"max":[]}' \
    '{"kind":"box","min":["3"],"max":["2"]}' '{"kind":"box","min":[1],"max":[null]}' \
    '{"kind":"numeric","rows":1}' '{"kind":"numeric","rows":-1,"digest":"d"}'; do
    rows domain "$domain" ''
done
first='{"input":["0"],"value":"1"}'
rows duplicate-box "$box" "$first,"'{"input":["0"],"value":"2"}'
rows duplicate-outside "$box" "$first" '{"input":["10"],"value":"2"},{"input":["10"],"value":"3"}'
rows wrong-side "$box" "$first,"'{"input":["-1"],"value":"2"}'
rows inside "$box" "$first" '{"input":["9"],"value":"2"}'
rows arity "$box" '{"input":["1","2"],"value":"2"}'
rows indexed-box "$box" '{"input":["1"],"index":0,"value":"2"}'
rows unknown-row-field "$box" '{"input":["1"],"value":"2","other":0}'
rows missing-input "$box" '{"value":"0"}'
rows missing-value "$box" '{"input":["0"]}'
for number in '0' 'null' '""' '"00"' '"-0"' '"+1"' '"1_0"' '"1.0"' '"1e1"' '" 1"'; do
    rows "value $number" "$box" "$first,{\"input\":[\"1\"],\"value\":$number}"
    rows "coordinate $number" "$box" "$first,{\"input\":[$number],\"value\":\"1\"}"
done
rows duplicate-index "$pool" '{"index":1,"input":["0"],"value":"1"},{"index":1,"input":["1"],"value":"2"}'
rows missing-index "$pool" "$first"
rows outside-pool "$pool" '' '{"index":0,"value":"1"}'
for i in 2 -1 '"0"' 0.5 18446744073709551616; do
    rows "index $i" "$pool" "{\"index\":$i,\"value\":\"0\"}"
done
# Escaped keys and digits must be compared by decoded value.
rows decoded-coordinate "$box" "$first,"'{"input":["\u0030"],"value":"1"}'
rows decoded-member "$box" '{"input":["4"],"\u0069nput":["3"],"value":"8"}'
rows metadata '{"kind":"sequence","rows":2,"digest":"d","features":["\ud800"]}' ''
rows wrong-decimal "$box" "$first,"'{"input":["3"],"value":"+2"}'
status=0
"$exe" --message-format json learn --inspect "$saved" > "$tmp/diagnostic" || status=$?
[ "$status" -eq 1 ]
grep -q '^{"code":"K0603","kind":"diagnostic".*observations row 1: the value needs a plain decimal string' "$tmp/diagnostic"
[ "$(wc -l < "$tmp/diagnostic")" -eq 1 ]

# An enormous sparse pool needs space for the measured rows only.
cat > "$saved" <<'EOF'
{"schema":"makoto.learn.observations.v1","\u0069tem":"item\u001b\u000a\u202e","teacher_model":"m",
 "input_types":["BigUint"],"output_type":"BigInt","domain":{"kind":"numeric","rows":18446744073709551615,"digest":"d"},
 "observations":[{"index":18446744073709551614,"value":"4"}],"outside_domain":[]}
EOF
check sparse <<'EOF'
item\u001b\n\u202e(BigUint) -> BigInt
*    1  input row 18446744073709551614 -> 4
Best measured output 4 at input row 18446744073709551614, evaluation 1 of 1.
EOF
"$exe" --message-format json learn --inspect "$saved" > "$tmp/canonical"
"$exe" learn --inspect "$saved" --json | cmp "$tmp/canonical" -
grep -q '"best":{"evaluation":0,"index":18446744073709551614,"value":"4"}' "$tmp/canonical"

# Match the Kamotsu harness and keep the saved path relative to the caller.
# Neither an absent package nor an invalid manifest can affect inspection.
(
    cd "$tmp"
    mkdir package
    printf 'invalid manifest\n' > package/Kamotsu.toml
    file='saved search.json'
    success() {
        want=$1
        shift
        "$exe" "$@" </dev/null > actual 2> error
        [ ! -s error ] && cmp "$want" actual && cmp before "$file" || {
            echo "Unexpected output for $*" >&2
            cat error >&2
            exit 1
        }
    }
    success canonical --message-format json --package package learn --inspect "$file"
    success canonical --classroom learn --package absent --inspect --message-format json "$file"
    success expected learn --inspect --package absent "$file" --classroom --message-format human
    success canonical --message-format human learn --inspect "$file" --message-format json
    success expected --message-format json learn --message-format human --inspect "$file"
    success canonical --package --classroom learn --classroom --inspect "$file" --json
    success canonical learn --inspect --json "$file" --package package --package absent
    [ ! -e absent ]
    cp "$file" learn
    success expected learn --inspect learn

    usage() {
        status=0
        "$exe" "$@" </dev/null > actual 2> error || status=$?
        if [ "$status" -ne 2 ] || [ -s actual ] || [ "$(wc -l < error)" -ne 1 ] ||
           ! grep -q '^usage: learn --inspect ' error; then
            echo "Expected usage for $*" >&2
            cat error >&2
            exit 1
        fi
    }
    usage --classroom learn --inspect "$file" --classroom
    usage learn --inspect "$file" --package
    usage learn --inspect --package "$file"
    usage learn --inspect "$file" --message-format
    usage learn --message-format xml --inspect "$file"
    usage --message-format json --package package learn --inspect
    usage --package learn --inspect "$file"
    usage --json learn --inspect "$file" --json
    usage --message-format human learn --inspect "$file" --json
    usage --json learn --inspect "$file" --message-format json
    usage learn "$file" --inspect
    usage learn --inspect --classroom
    usage --package package learn --inspect "$file" --classroom another
)
echo 'Saved search inspection, exact output and refusal checks passed.'
