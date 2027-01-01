#!/bin/sh
# Run utf8_progress.sh on a small linked image and compare every generated
# Lean module and report with the recorded driver output. The image holds
# the seven release routines at their linked addresses. Its other entries
# are padding. The Core keeps the declarations those routines are bound to.
#
# By default Lean is replaced by a recorder, because the proofs take several
# minutes. This checks the driver and the generated text, not the theorems.
# UTF8_BOUNDS_CHECK_LEAN=1 replays all of them with the pinned toolchain.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
finished=
trap 'rm -rf "$temp"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
temp=$(CDPATH='' cd -- "$temp" && pwd -P)
gzip -dc "$here/fixture/image.gz" >"$temp/image"
gzip -dc "$here/fixture/core.json.gz" >"$temp/core"
mkdir "$temp/bin"
cat >"$temp/bin/lean" <<'TOOL'
#!/bin/sh
out='' source='' solver=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -o) out=$2; shift ;;
        -R) shift ;;
        -Dsat.solver=*) solver=yes ;;
        -*) ;;
        *) source=$1 ;;
    esac
    shift
done
name=$(basename "$source" .lean)
echo "$name" >>"$FIXTURE_LOG"
if [ "$name" = "${FIXTURE_FAIL:-}" ]; then echo "$name was refused"; exit 1; fi
if [ "$name" = "${FIXTURE_SORRY:-}" ]; then echo 'depends on axioms: [sorryAx]'; fi
if [ -n "$solver" ]; then
    printf 'p cnf 1 2\n1 0\n-1 0\n' >"$MAKOTO_CORE_LRAT_DIR/problem.cnf"
    printf '3 0 1 2 0\n' >"$MAKOTO_CORE_LRAT_DIR/refutation.lrat"
fi
if [ -n "$out" ]; then mkdir -p "$(dirname "$out")"; cp "$source" "$out"; fi
TOOL
cat >"$temp/bin/leanchecker" <<'TOOL'
#!/bin/sh
echo "checked $1" >>"$FIXTURE_LOG"
if [ "$1" = "${FIXTURE_UNCHECKED:-}" ]; then echo "$1 has a kernel error" >&2; exit 1; fi
TOOL
cat >"$temp/bin/lake" <<'TOOL'
#!/bin/sh
if [ "$1" = env ]; then shift; exec "$@"; fi
TOOL
chmod +x "$temp"/bin/*
FIXTURE_LOG=$temp/log
export FIXTURE_LOG
if [ "${UTF8_BOUNDS_CHECK_LEAN:-0}" != 1 ]; then PATH=$temp/bin:$PATH; export PATH; fi

run() {
    mode=$1
    folder=$2
    shift 2
    sh "$here/../utf8_progress.sh" --mode "$mode" --image "$temp/image" --core "$temp/core" \
        --out "$temp/$folder" "$@"
}
run complete public >"$temp/complete.out"
run words private --utf8 "$temp/public" >"$temp/words.out"
run imports text >"$temp/imports.out"
(cd "$temp" && find public private text -type f \( -name '*.lean' -o -name '*.json' \) | LC_ALL=C sort |
    while IFS= read -r file; do shasum -a 256 "$file"; done) >"$temp/found"
cmp "$here/fixture/outputs.sha256" "$temp/found"
# The parts can also be replayed alone.
for part in vector scalar; do
    run "$part" "$part" >"$temp/$part.out"
    for file in "$temp/public/$part"/*.lean "$temp/public/$part"/*.json; do
        cmp "$file" "$temp/$part/${file##*/}"
    done
done
grep -qxF '88*(end-start)+404' "$temp/complete.out"
grep -qxF 'Checked 2455 states with at most 297 nonempty-tail instructions' "$temp/scalar.out"
grep -qxF '100 UTF control points' "$temp/vector.out"
grep -qxF 'Checked 7 memory and 5 internal transfer sites' "$temp/imports.out"

# A refusal has its status and publishes no report.
refuse() {
    status=$1
    mode=$2
    shift 2
    rm -rf "$temp/refused"
    actual=0
    run "$mode" refused "$@" >"$temp/refusal" 2>&1 || actual=$?
    if [ "$actual" != "$status" ]; then
        cat "$temp/refusal" >&2
        echo "expected status $status from $mode $*, found $actual" >&2
        exit 1
    fi
    if [ -d "$temp/refused" ] && [ -n "$(find "$temp/refused" -name '*.json')" ]; then
        echo "$mode published a report it had refused" >&2
        exit 1
    fi
}
refuse 2 words
refuse 2 vector --utf8 "$temp/public"
refuse 2 other
cp "$temp/image" "$temp/original"
# Change one bit of a fetched instruction, lookup table or import record.
# The earlier Python driver refused the same edits.
flip() {
    byte=$(dd if="$temp/original" bs=1 skip="$1" count=1 2>/dev/null | od -An -tu1 | tr -d ' ')
    if [ $((byte & $2)) = 0 ]; then byte=$((byte+$2)); else byte=$((byte-$2)); fi
    cp "$temp/original" "$temp/image"
    # shellcheck disable=SC2059
    printf "\\$(printf '%03o' "$byte")" |
        dd of="$temp/image" bs=1 seek="$1" conv=notrunc 2>/dev/null
}
for edit in 9481:16 9673:32 9850:16 32076:32 46820:2 66616:4; do
    flip "${edit%:*}" "${edit#*:}"
    refuse 1 vector
done
cp "$temp/original" "$temp/image"
cp -R "$temp/public" "$temp/stale"
jq '.image_sha256="0"' "$temp/public/utf8-complete.json" >"$temp/stale/utf8-complete.json"
refuse 1 words --utf8 "$temp/stale"
cp "$temp/public/utf8-complete.json" "$temp/stale/"
printf ' ' >>"$temp/stale/vector/Utf8Progress.lean"
refuse 1 words --utf8 "$temp/stale"
if [ "${UTF8_BOUNDS_CHECK_LEAN:-0}" != 1 ]; then
    # POSIX mode keeps an assignment before a function call.
    (export FIXTURE_FAIL=Utf8Progress; refuse 1 vector)
    (export FIXTURE_UNCHECKED=Utf8ScalarProgress; refuse 1 scalar)
    (export FIXTURE_SORRY=WordsImage; refuse 1 words --utf8 "$temp/public")
    # A worker without a report leaves the module and its replay empty.
    printf '#!/bin/sh\n' >"$temp/bin/silent"
    printf '#!/bin/sh\necho\n' >"$temp/bin/blank"
    chmod +x "$temp/bin/silent" "$temp/bin/blank"
    (export MAKOTO_TEXT_COPY="$temp/bin/silent"; refuse 1 imports)
    (export MAKOTO_TEXT_OBJECT="$temp/bin/blank"; refuse 1 imports)
    # The same holds for the program that writes the report.
    (export MAKOTO_CHECKED_REPLAY="$temp/bin/silent"; refuse 1 vector)
fi
count=$(wc -l <"$temp/found" | tr -d ' ')
echo "Matched $count recorded modules and reports. Refused the changed images, stale receipts and failed proofs."
finished=yes
