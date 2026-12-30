#!/bin/sh
# Exercise the actual export and replay boundary with tiny Core programs.
# No archived code is executed, and no Lean object is trusted.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
repo=$(CDPATH='' cd -- "$win/../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    pkg=$tmp/windows/$1
    mkdir -p "$pkg"
    if [ "$1" = core_sources ]; then
        mkdir "$tmp/core_tree"
        cp -R "$win/../core_tree/src" "$win/../core_tree/Kamotsu.toml" "$tmp/core_tree/"
    fi
    cp -R "$win/$1/src" "$win/$1/Kamotsu.toml" "$pkg/"
    "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
    echo "$pkg/target/debug/$1"
}
case $# in
    0) bin=$(build core_links) ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
MAKOTO_CORE_LINKS=$bin
MAKOTO_PROJECTION=${MAKOTO_PROJECTION:-$(build projection)}
MAKOTO_CORE_SOURCES=${MAKOTO_CORE_SOURCES:-$(build core_sources)}
MAKOTO_WRITE_SOURCES=${MAKOTO_WRITE_SOURCES:-$(build write_sources)}
export MAKOTO_CORE_LINKS MAKOTO_PROJECTION MAKOTO_CORE_SOURCES MAKOTO_WRITE_SOURCES
reader=${MAKOTO_READER_PLANS:-$(build reader_plans)}
sources=$MAKOTO_CORE_SOURCES
links=$here/links.sh
cd "$tmp"
refuse() {
    pattern=$1
    shift
    status=0
    "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || ! grep -Fq "$pattern" error; then
        echo "expected refusal for $*" >&2
        cat error >&2
        exit 1
    fi
}

# Record the actual subprocess boundary, including the compiler's cwd,
# stdin and environment. A changed export must leave no partial archive.
cat >compiler <<'END'
#!/bin/sh
set -eu
test "$#" -eq 2
test "$1" = emit-core
test "$2" = "$PWD"
test "$PATH" = ''
test "$KAMOTSU_EVIDENCE_CACHE" = off
if read -r unwanted; then exit 1; fi
printf '%s\n' "${2##*/}" >>"$WORK/calls"
/bin/cat "$WORK/emitted"
END
chmod +x compiler
WORK=$PWD
export WORK
names='octet pair workspace mask codec ledger fill search divrem transfer'
printf '%s\n' "$names" | tr ' ' '\n' >wanted
cp "$win/projection/example.json" emitted
printf '%s' "$(cat emitted)" >raw
digest=$({ printf 'makoto.core.v1\000'; cat raw; } | shasum -a 256 | cut -d' ' -f1)
jq -cn --arg names "$names" --arg hash "sha256:$digest" \
    'reduce ($names|split(" ")[]) as $n ({}; .[$n]={core:$hash})' >entries
mkdir archive other
echo forbidden | sh "$links" export "$PWD/compiler" archive entries
cmp wanted calls
for name in $names; do cmp raw "archive/core/$name.json"; done
printf '{}\n' >emitted
refuse differs sh "$links" export "$PWD/compiler" other entries
test ! -e other/core

sh "$links" assemble archive entries regenerated
cp -R regenerated/diagnostics regenerated/writes archive/
test "$(grep -cF '.ret (.lit 7)' archive/diagnostics/CorePrograms.lean)" = 3
test "$(grep -cF '.ret (.num 7)' archive/writes/WriterPrograms.lean)" = 7
printf null >peer
sh "$links" check archive entries peer >approved
hex=$(od -An -v -tx1 raw | tr -d ' \n')
jq -e --arg h "$hex" --slurpfile e entries \
    'keys == ($e[0]|keys) and all(.[]; . == $h)' approved >/dev/null
sh "$links" check archive entries approved >again
cmp approved again
for name in $names; do
    jq -c --arg n "$name" '.[$n]+="20"' approved >changed
    refuse "$name Core bytes" "$bin" validate archive regenerated changed
    stem=$("$bin" title "$name")
    case $name in octet|pair|workspace) folder=diagnostics ;; *) folder=writes ;; esac
    for suffix in contract_checked release validated certified; do
        printf '#print axioms %s_%s\n' "$name" "$suffix"
    done >wanted
    grep '^#print axioms ' "archive/$folder/${stem}Release.lean" >printed
    cmp wanted printed
done
cp archive/writes/LedgerSource.lean prior
cp archive/writes/FillSource.lean archive/writes/LedgerSource.lean
refuse 'theorem for ledger' "$bin" validate archive regenerated peer
mv prior archive/writes/LedgerSource.lean

# The packed bytes, terms, proof and specification literal are all bound.
printf '[]' >empty
for name in ledger pair; do
    if [ "$name" = ledger ]; then
        file=archive/writes/LedgerRelease.lean pkg=$repo/examples/ledger
    else
        file=archive/diagnostics/PairRelease.lean pkg=$win/fixtures/pair
    fi
    cp "$file" prior
    "$bin" request "$name" "$pkg" >record
    jq -c '.mode="spec"' record >spec
    "$sources" spec >before
    jq -c '.files[]|=.[1:2]' spec >invalid
    refuse 'invalid Core proof input' "$sources" invalid
    jq -c '.files[][1]+="0a"' spec >spec2
    "$sources" spec2 >after
    for part in packed tree claim proof decoding kernel sealed contract certified bytes graph validated; do
        "$bin" edit prior "$part" >"$file"
        refuse "theorem for $name" "$bin" validate archive regenerated peer
    done
    for altered in after empty; do
        "$bin" edit prior files before "$altered" >"$file"
        refuse "theorem for $name" "$bin" validate archive regenerated peer
    done
    mv prior "$file"
done
mkdir -p codec/src
cp "$repo"/examples/codec/src/*.spec.mkt codec/src/
printf ' ' >>codec/src/wire.spec.mkt
"$bin" request codec codec >record
jq -e '[.files[][0]] == ["src/codec.spec.mkt","src/wire.spec.mkt"]' record >/dev/null
file=archive/writes/CodecRelease.lean
mv "$file" prior
"$sources" record raw "$win/core_sources/Contract.lean.in" "$win/core_sources/Release.lean.in" >"$file"
refuse 'theorem for codec' "$bin" validate archive regenerated peer
mv prior "$file"
ln -s wire.spec.mkt codec/src/link.spec.mkt
refuse 'invalid Windows Core' "$bin" request codec codec
for name in codec pair; do
    mkdir -p "$name-raw/src"
    printf '// implementation\n' >"$name-raw/src/main.mkt"
    spec="$name-raw/src/main.spec.mkt"
    refuse 'invalid Windows Core' "$bin" request "$name" "$name-raw"
    printf '// boundary\r\n' >"$spec"
    "$bin" request "$name" "$name-raw" >record
    jq -e '.files==[["src/main.spec.mkt","2f2f20626f756e646172790d0a"]]' record >/dev/null
    rm "$spec"
    mkdir "$spec"
    refuse 'invalid Windows Core' "$bin" request "$name" "$name-raw"
done
file=archive/diagnostics/CorePrograms.lean
mv "$file" prior
sed 's/\.lit 7/.lit 8/' prior >"$file"
refuse 'Lean source terms' "$bin" validate archive regenerated peer
mv prior "$file"
printf '!' >>archive/core/pair.json
refuse 'digest for pair' sh "$links" check archive entries peer
rm archive/core/pair.json
refuse inventory sh "$links" check archive entries peer

# Exercise all five typed and textual contract controls independently.
jq -cn 'def eq: {kind:{Binary:["eq",null,.]}};
        {fns:([range(5)|null]+[{ensures:[null,{prop:({kind:{Int:"77"}}|eq|eq)}]}])}' >octet
echo '{"fns":[null,null,null,null,null,{"requires":[1,2]}]}' >pair
echo '{"spec_fns":[{"body":{"kind":{"Machine":["BitXor",9]}}}]}' >mask
echo '{"fns":[null,null,null,null,null,null,null,null,null,{"ensures":[1,2,3]}]}' >transfer
"$bin" request octet "$win/fixtures/octet" >record
jq -c '{mode:"mutations",writers:false,files}' record >controls
"$sources" controls octet pair >codes
jq -e 'map(.[1])==["read files","projectCore","projectCore"] and
    (.[0][2]|contains("read files = spell (interfaces .octet)")) and
    (.[1][2]|contains(".str \"78\"")) and (.[2][2]|contains("(\"requires\", .arr [])"))' codes >/dev/null
sed 's/\[1,2\]/[]/' pair >bad
refuse 'invalid Core proof input' "$sources" controls octet bad
echo '{"mode":"mutations","writers":true}' >controls
"$sources" controls mask transfer >codes
jq -e 'map(.[1])==["projectCore","projectCore"] and
    (.[0][2]|contains(".str \"BitOr\", .nat 9")) and
    (.[1][2]|contains("(\"ensures\", .arr [.nat 1, .nat 2])"))' codes >/dev/null
refuse 'invalid Core proof input' "$sources" controls pair transfer

# Parse emitted Lean terms, independently of reader_plans. Include the
# two tape boundaries, adjacent singletons and the all-singleton case.
for prefix in '[]' '[1,2]'; do
    for points in '[]' '[0,1,7,8,24,254,255]' '[125]' '[range(256)]'; do
        jq -cn "{prefix:$prefix,markers:$points}" >query
        jq -c '.prefix as $p | {bound:(($p|length)+2),paths:(
          [range(0;($p|length)+1) as $i | $p[:$i]]+[.markers[] as $m|$p+[$m]])}' query >request
        "$reader" plan request >generated
        test "$("$bin" batches generated query)" = true
        if [ "$points" = '[125]' ] && [ "$prefix" = '[]' ]; then
            for edit in '.proof|=sub("125\\) node0";"123) node0")' \
                '.proof|=sub("theorem node0";"theorem other")' \
                '.parts.batch32|=sub("0 8 :=";"0 9 :=")' \
                '.parts.batch32|=sub("0 8 :=";"1 8 :=")' '.proof|=sub("batch32 batch33";"batch33 batch32")'; do
                jq -c "$edit" generated >bad
                refuse 'invalid Windows Core' "$bin" batches bad query
            done
        fi
    done
done
# The current command host must still demand explicit producer identity.
status=0
"${PYTHON:-python3}" -B "$win/refine.py" reader x86_64 --inputs export --makotoc makotoc --bound 2 \
    >partial 2>error || status=$?
test "$status" = 2
grep -Fq -- '--unsigned alone' error
echo 'Checked ten Core exports, 19 Lean modules, five contract controls and eight complete reader branches.'
