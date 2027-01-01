#!/bin/sh
# Check that the comparison of vectors.sh refuses changed inputs.
#   vectors-test.sh EXPORT
# EXPORT is an export of iroha_config_base. BIN names the toolchain directory.
# SANITIZE=1 builds the comparison with AddressSanitizer and
# UndefinedBehaviorSanitizer, and CHECKED=1 with its contracts checked.
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: vectors-test.sh EXPORT" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
export=$(CDPATH='' cd "$1" && pwd -P)
BIN=$(CDPATH='' cd "${BIN:-$root/target/toolchain}" && pwd -P)
export BIN
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vectors-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
count=0
fail() { echo "vectors-test.sh: $1" >&2; [ ! -f "$tmp/err" ] || tail -c 1000 "$tmp/err" >&2; exit 1; }
# want STATUS TEXT NAME COMMAND...  The text is in the output of a success
# and in the explanation of a refusal.
want() {
    wanted=$1
    text=$2
    name=$3
    shift 3
    code=0
    "$@" > "$tmp/out" 2> "$tmp/err" || code=$?
    [ "$code" = "$wanted" ] || fail "$name: status $code"
    if [ "$wanted" = 0 ]; then grep -qF "$text" "$tmp/out" || fail "$name: another result"
    else
        [ ! -s "$tmp/out" ] || fail "$name: a refusal with a result"
        grep -qF "$text" "$tmp/err" || fail "$name: another refusal"
    fi
    count=$((count + 1))
}

# A copy of the scripts whose inputs can change
study=$tmp/libraries/studies/configuration
mkdir -p "$study"
ln -s "$root/toolchain" "$tmp/toolchain"
ln -s "$root/std" "$tmp/std"
cp "$here/../prover.sh" "$here/../program.sh" "$here/../erase.awk" "$tmp/libraries/studies/"
for file in vectors.sh vectors.mkt vectors.txt vector_cases.mkt vector_documents.tsv revisions.json; do cp "$here/$file" "$study/"; done
run() { want "$1" "$2" "$3" sh "$study/vectors.sh" --sources "$4"; }
# changed FILE SED-COMMAND  Change the file and require another text.
changed() {
    sed "$2" "$1" > "$tmp/changed"
    ! cmp -s "$1" "$tmp/changed" || fail "no change: $2"
    cp "$tmp/changed" "$1"
}

good='1403 recorded answers, 157 profile checks and 456 path boundary checks passed.'

# ---- Exports. This stands in for the interpreter that runs the exporter.
cat > "$tmp/exporter" <<'EXPORTER'
#!/bin/sh
[ "$#" = 5 ] && [ "$3 $4" = '--export-services iroha_config_base' ] || exit 2
[ ! -f "$0.fail" ] || exit 1
cp -R "$0.packages/." "$5"
cat "$0.digests"
EXPORTER
chmod +x "$tmp/exporter"
ln -s "$export" "$tmp/exporter.packages"
cat > "$tmp/exporter.digests" <<'DIGESTS'
iroha_config_base 27bd792bb3862155a13991cc4fa821498c3f3c5bda559b4b0d0d52c7cf0f6f13 exported
norito 029a3a919dd2a6b7ca911e5b3e2695742f7dba223c61a8c458ca5010df91d89e exported
sha2 dc03b016e05ed51515555049a137bd9a22ce68586b74d5f6528be0acc4a7d1ed exported
simdutf8 bd0e926002665446525971cd77b51e6b48516f17c885914d0efc6bf6a82f5a1f exported
toml 85e31f2054952cf7227435a5ab79c90fbce0722410b9f33fac95aedf4a1fdd24 exported
DIGESTS
exported() { want "$1" "$2" "$3" env PYTHON="$tmp/exporter" sh "$study/vectors.sh" --answers "$tmp/answers"; }
exported 0 "$good" 'the exported reader'
mv "$tmp/answers" "$tmp/kept"
cp "$tmp/exporter.digests" "$tmp/digests"
changed "$tmp/exporter.digests" '/^toml/s/85/86/'
exported 1 'other packages than in revisions.json' 'another package digest'
sed '/^sha2/d' "$tmp/digests" > "$tmp/exporter.digests"
exported 1 'other packages than in revisions.json' 'a missing package'
cp "$tmp/digests" "$tmp/exporter.digests"
: > "$tmp/exporter.fail"
exported 1 'the exporter stopped with status 1' 'an exporter that fails'
mv "$tmp/kept" "$tmp/answers"

# ---- Commands and missing inputs
want 2 usage 'an unknown option' sh "$study/vectors.sh" --source "$export"
want 2 usage 'an option without a value' sh "$study/vectors.sh" --sources
want 2 usage 'a word too many' sh "$study/vectors.sh" --sources "$export" more
want 1 'no directory' 'a missing export' sh "$study/vectors.sh" --sources "$tmp/nothing"
want 1 'no program' 'a missing prover' sh "$study/vectors.sh" --sources "$export" --kamotsu "$tmp/nothing"
want 1 'no program' 'a directory as the prover' sh "$study/vectors.sh" --sources "$export" --kamotsu "$tmp"
want 1 'exists' 'an old file of answers' sh "$study/vectors.sh" --sources "$export" --answers "$tmp/answers"
want 1 'no toolchain' 'a missing toolchain' env BIN="$tmp/nothing" sh "$study/vectors.sh" --sources "$export"
mkdir "$tmp/empty"
run 1 'no packages' 'an empty export' "$tmp/empty"

# ---- Changed inputs of the script
changed "$study/vectors.txt" '7s/^ok/refused/'
run 1 'changed recorded answers' 'a changed recorded answer' "$export"
sed '$d' "$here/vectors.txt" > "$study/vectors.txt"
run 1 'changed recorded answers' 'a missing recorded answer' "$export"
cp "$here/vectors.txt" "$study/vectors.txt"
changed "$study/vector_documents.tsv" 's/value = 1_000	/value = 1_001	/'
run 1 'changed queries' 'a changed document' "$export"
cp "$here/vector_documents.tsv" "$study/vector_documents.tsv"
changed "$study/vector_cases.mkt" 's/505usize\.\.514/505usize..513/'
run 1 'unexpected number of queries' 'queries left out' "$export"
cp "$here/vector_cases.mkt" "$study/vector_cases.mkt"

# ---- Changed libraries
(cd "$export" && tar -cf - --exclude target --exclude Kamotsu.lock .) > "$tmp/export.tar"
library() { rm -rf "$tmp/library"; mkdir "$tmp/library"; tar -xf "$tmp/export.tar" -C "$tmp/library"; }
library
echo '# more' >> "$tmp/library/toml/conformance/compare.py"
run 1 'changed TOML corpus' 'another corpus in the library' "$tmp/library"
unlink "$tmp/library/toml/conformance/compare.py"
run 1 'no TOML corpus' 'a library without its corpus' "$tmp/library"
library
unlink "$tmp/library/toml/src/toml_reader.mkt"
code=0
sh "$study/vectors.sh" --sources "$tmp/library" > "$tmp/out" 2> "$tmp/err" || code=$?
if [ "$code" = 0 ] || [ -s "$tmp/out" ]; then fail 'a library without its reader'; fi
count=$((count + 1))
library
changed "$tmp/library/toml/src/toml_reader.mkt" 's/^        if n == 512 {/        if n == 500 {/'
run 1 'the reader answered' 'a reader with another limit' "$tmp/library"

# ---- The comparison itself
compiler=makoto-seed
[ "${CHECKED:-0}" = 0 ] || compiler=makoto-checked
sh "$root/toolchain/build-tool.sh" "$BIN/$compiler" "$here/vector_cases.mkt" "$tmp/cases" \
    --std "bytes byte_index byte_buffer file_buffer fs path file_args"
cp "$here/vectors.txt" "$tmp/recorded"
cp "$here/vector_documents.tsv" "$tmp/documents"
"$tmp/cases" queries "$tmp/documents" > "$tmp/queries"
compare() { want "$1" "$2" "$3" "$tmp/cases" compare "$tmp/documents" "$tmp/recorded" "$tmp/given"; }
cp "$tmp/answers" "$tmp/given"
compare 0 "$good" 'the same answers again'

# change LINE RECORDED GIVEN TEXT NAME  Replace the answer to one query by
# another reader and by this one, or keep it with -. The digest of the queries
# fixes their lines.
change() {
    awk -v at="$1" -v text="$2" 'NR == at && text != "-" { $0 = text } { print }' "$here/vectors.txt" > "$tmp/recorded"
    awk -v at="$1" -v text="$3" 'NR == at && text != "-" { $0 = text } { print }' "$tmp/answers" > "$tmp/given"
    if cmp -s "$tmp/recorded" "$here/vectors.txt" && cmp -s "$tmp/given" "$tmp/answers"; then fail "no change: $5"; fi
    compare 1 "$4" "$5"
}
change 1 - refused 'the reader answered refused' 'an accepted document that the reader refuses'
change 3 - 'ok([()()])' 'the reader answered ok' 'another value'
change 10 ok ok 'expected refused in the corpus' 'a malformed document that both accept'
change 45 refused refused 'expected accepted in the corpus' 'a document that both refuse'
change 96 - ok 'the reader answered ok' 'a document outside the profile'
change 96 refused - 'expected accepted in the corpus' 'TOML outside the profile that the recorded reader refuses'
change 102 - refused 'scalar-and-inline, x in x=1' 'an inline value'
change 1206 - refused 'section-limit' 'a name within the limit'
change 1245 - ok 'section-limit' 'a name beyond the limit'
change 1305 - ok 'unrepresentable' 'a name that the reader cannot hold'
change 1357 - ok 'array-depth' 'an array beyond the depth'
change 1365 - ok 'document-nodes' 'a document with too many fields'
change 1369 refused refused 'deep inline, x in x=[{k0.k1.a=1}]' 'a deep key that both refuse'
change 1376 'ok([()])' 'ok([()])' 'expected ok([()()]) in the corpus' 'a missing element'
change 1561 refused refused 'path boundary' 'a short path that both refuse'
change 1593 - 'ok([()])' 'path boundary' 'a path beyond the limit'
change 1593 refused - 'path boundary' 'a limit of the recorded reader'
change 2016 - ok 'path boundary' 'the last answer'

cp "$here/vectors.txt" "$tmp/recorded"
sed '$d' "$tmp/answers" > "$tmp/given"; compare 1 'expected 2016 answers' 'a missing answer'
{ cat "$tmp/answers"; echo ok; } > "$tmp/given"; compare 1 'expected 2016 answers' 'an extra answer'
{ sed '$d' "$tmp/answers"; printf refused; } > "$tmp/given"; compare 1 'expected 2016 answers' 'a cut line'
: > "$tmp/given"; compare 1 'expected 2016 answers' 'no answer'
awk 'NR == 2 { held = $0; next } { print } NR == 3 { print held }' "$tmp/answers" > "$tmp/given"
compare 1 'the reader answered' 'two answers in another order'
cp "$tmp/answers" "$tmp/given"
sed '$d' "$here/vectors.txt" > "$tmp/recorded"; compare 1 'expected 2016 recorded' 'a missing recorded answer'
cp "$here/vectors.txt" "$tmp/recorded"

# ---- The table of documents
queries() { want "$1" "$2" "$3" "$tmp/cases" queries "$tmp/documents"; }
# table SED-COMMAND TEXT NAME
table() {
    sed "$1" "$here/vector_documents.tsv" > "$tmp/documents"
    ! cmp -s "$here/vector_documents.tsv" "$tmp/documents" || fail "no change: $3"
    queries 1 "$2" "$3"
}
table '/^empty basic/s/	value	/	/' 'unreadable table' 'a missing field'
table '/^empty basic/s/$/	more/' 'unreadable table' 'an extra field'
table '/^empty basic/s/accepted/refused/' 'unreadable table' 'an unknown outcome'
table '/^empty basic/s/value =/value \\q =/' 'unreadable table' 'an unknown escape'
table '/^empty basic/s/value =/value \\x0 =/' 'unreadable table' 'a cut escape'
table '/^empty basic/d' 'unexpected number' 'a missing document'
table '/^empty basic/{p;}' 'unexpected number' 'an extra document'
table "/^empty basic/s/\"\"/''/" 'repeated query' 'the same document twice'
printf 'a	b	c	accepted' > "$tmp/documents"; queries 1 'unreadable table' 'a line without an end'
unlink "$tmp/documents"; queries 1 'cannot read' 'a missing table'
cp "$here/vector_documents.tsv" "$tmp/documents"
want 2 usage 'no command' "$tmp/cases"
want 2 usage 'an unknown command' "$tmp/cases" query "$tmp/documents"
want 2 usage 'queries without a table' "$tmp/cases" queries
want 2 usage 'queries with two tables' "$tmp/cases" queries "$tmp/documents" "$tmp/documents"
want 2 usage 'a comparison without answers' "$tmp/cases" compare "$tmp/documents" "$tmp/recorded"
want 2 usage 'a comparison with more files' "$tmp/cases" compare "$tmp/documents" "$tmp/recorded" "$tmp/given" "$tmp/given"
want 1 'cannot read' 'missing answers' "$tmp/cases" compare "$tmp/documents" "$tmp/recorded" "$tmp/nothing"
echo "$count cases of the vector comparison passed."
