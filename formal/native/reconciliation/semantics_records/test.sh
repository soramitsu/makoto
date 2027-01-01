#!/bin/sh
# Match the controls, C and IR layout, and independently assembled logs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/semantics.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_records
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan=$here/cases.json
proof=$here/../SemanticsReached.lean
template=$here/../semantics_abi.c
abi=$here/../SemanticsABI.lean
refuse() {
    if "$reader" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance for $*" >&2
        exit 1
    fi
    grep -q 'invalid semantics record' err
}
"$reader" plan "$plan" | jq -e '(.flow.controls|length)==20 and (.abi.controls|length)==7 and (.mutations|length)==5' >/dev/null
sed 's/allowed/other/' "$plan" > changed
refuse plan changed
echo '{"stats":{"functions":1,"external":1,"blocks":1,"events":3,"resets":1,"maxUnwind":0}}' > report
"$reader" flow report > got
echo '2 1 1 3 1 0' > expected
cmp expected got
sed 's/maxUnwind/unused/' report > wrong
refuse flow wrong
sed 's/"external":1/"external":18446744073709551615/' report > wrong
refuse flow wrong

# Reconstruct eight field-zero stores, each through the matching SSA value.
cat > ir <<'EOF'
target triple = "arm64-apple-macosx27.2.0"
target datalayout = "e-"
@have_exception = global i8 0, align 1
%struct.zexception = type { i32, %union.anon.39 }
%union.anon.39 = type { %struct.anon.42 }
%struct.anon.42 = type { ptr }
EOF
echo 'enum kind_zexception {' > enum
tag=0
for kind in ConstrainedUnpredictable ExceptionTaken ImplementationDefined ReservedEncoding SError See Undefined Unpredictable; do
    echo "Kind_zError_$kind," >> enum
    cat >> ir <<EOF
define internal void @zError_$kind() {
  %4 = getelementptr inbounds nuw %struct.zexception, ptr %1, i32 0, i32 0
  store i32 $tag, ptr %4, align 8
}
EOF
    tag=$((tag+1))
done
printf '};\nstatic void zError_Unpredictable(void) {\n}\n' >> enum
"$reader" driver enum ir "$abi" "$template" > got
sed '/^\/\*GENERATED\*\//{
r enum
d
}' "$template" > expected
cmp expected got
for change in 's/macosx27/macosx26/' 's/align 8/align 4/' 's/ptr %4/ptr %3/' 's/i32 4/i32 5/' 's/anon.39/anon.38/'; do
    sed "$change" ir > wrong
    refuse driver enum wrong "$abi" "$template"
done
sed 's/Kind_zError_See/Kind_zError_SError/' enum > wrong
refuse driver wrong ir "$abi" "$template"

# The original five mutations, including the precise theorem boundaries.
edit() {
    "$reader" edit "$plan" "$1" "$proof" > got
    test "$(shasum -a 256 got | cut -d' ' -f1)" = "$2"
    read -r first last < got
    printf 'Changed.lean:%s:1: error\n' "$last" > log
    test "$("$reader" reject "$first" "$last" log)" = ok
    printf 'Changed.lean:%s:1: error\nChanged.lean:%s:1: error\n' "$((first-1))" "$last" > log
    refuse reject "$first" "$last" log
    printf 'Different.lean:%s:1: error\n' "$first" > log
    refuse reject "$first" "$last" log
}
edit 0 b15c520ecaa5a15566139c5dc80ab9e28370dd8fc69ff66a3ea66b7ad9351a0c
edit 1 c88237cf29b39edad16c30f3b836528e5c169c89c1f225d6555ba6aa078bb43a
edit 2 8ad64b4a4753dc55af4ad4564cc3eae5217809a88a7046fe24be9e7bd102d92d
edit 3 7766c462c92b088fed488f9b1b7aa14c6fe866566583a53cf700f2590c3c2641
edit 4 843e9fff9e0ccb581f8091be8553438692b248443d830508433a8de476b71ff2
cat "$proof" "$proof" > duplicate
refuse edit "$plan" 2 duplicate
refuse edit "$plan" 5 "$proof"

echo '{"A":"abc"}' > sources
echo '{"A":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"}' > pins
echo '{}' > empty
test "$("$reader" parents sources pins sources sources)" = ok
refuse parents sources empty sources empty
refuse parents sources pins empty sources

jq -n '{expected:(reduce range(289) as $i ({}; .[$i|tostring]="base")),
        previous:{"1":"replay"},link:{L:"link"},pending:{P:"pending"},
        abi:{SemanticsABI:"tags"},identity:"ABI",audited:12}' > data
jq '.expected+.previous+.link+.pending+.abi' data > logs
"$reader" abi-logs logs data | jq -e '.=={SemanticsABI:"tags"}' >/dev/null
jq '.L="drift"' logs > wrong
refuse abi-logs wrong data
echo '{"logs":{"SemanticsABI":"tags"},"audited":8}' > meta
"$reader" abi "$plan" meta "$abi" enum > report
jq -e --arg h "$(shasum -a 256 enum | cut -d' ' -f1)" \
    '.modules==292 and (.negative|length)==7 and .files["trial.c"]==$h' report >/dev/null
jq '.modules=5' meta > wrong
refuse abi "$plan" wrong "$abi" enum
jq '.+{SemanticsReached:"audit"}' logs > all
"$reader" reached "$plan" all data "$proof" > joint
jq -e --slurpfile logs all '.logs==$logs[0] and .modules==293 and .audited==12' joint >/dev/null
for patch in '.pending.L="link"' '.previous["1"]="other"' '.audited=11' '.abi={}' ; do
    jq "$patch" data > wrong
    refuse reached "$plan" all wrong "$proof"
done
refuse reached "$plan" logs data "$proof"
for mode in bodies flags threaded; do
    jq ".$mode.current" "$plan" > current
    jq ".$mode.issued" "$plan" > issued
    for driver in $(jq -r 'keys[]' current); do
        actual=$(shasum -a 256 "$here/../$driver" | cut -d' ' -f1)
        test "$actual" = "$(jq -r --arg k "$driver" '.[$k]' current)"
    done
    for bundle in current issued; do
        "$reader" "$mode" "$plan" current "$bundle" | jq -e --slurpfile doc "$bundle" '.==$doc[0]' >/dev/null
        jq '.extra="unapproved"' "$bundle" > wrong
        refuse "$mode" "$plan" wrong "$bundle"
        refuse "$mode" "$plan" current wrong
    done
done
echo 'Matched flow metrics, eight tags, five changed theorems and 293 replay records.'
