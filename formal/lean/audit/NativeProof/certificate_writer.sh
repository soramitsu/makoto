#!/usr/bin/env bash
# Lift the certificate writer and the decoder of toolchain/nativeproof with
# their helpers to CertificateWriterSource.lean and CertificateReaderSource.lean.
# CertificateWriter.lean proves that the writer prints the canonical bytes of
# every typed certificate, and CertificateReader.lean that every record the
# decoder accepts is the record of a typed certificate. With --mutations
# changed copies must be refused or lose their proof.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write] [--mutations] [--lean-path DIR]"; }
invalid() { usage >&2; exit 2; }
write=0
mutations=0
modules=$root/formal/lean/.lake/build/lib/lean
while (( $# )); do
    case "$1" in
        --write) write=1; shift ;;
        --mutations) mutations=1; shift ;;
        --lean-path) [[ $# -ge 2 && -d $2 ]] || invalid
            modules=$(cd "$2" && pwd -P); shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/certificate-writer.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/production/tools.sh"
if [[ -z ${CERTIFICATE_WRITER:-} ]]; then
    mkdir "$work/program"
    cp -R "$here/certificate_writer"/{Kamotsu.toml,src} "$work/program/"
    "${KAMOTSU:-kamotsu}" --package "$work/program" build >&2
    CERTIFICATE_WRITER=$work/program/target/debug/certificate_writer
fi
case $CERTIFICATE_WRITER in /*) ;; *) CERTIFICATE_WRITER=$PWD/$CERTIFICATE_WRITER ;; esac

mkdir "$work/sources"
cp "$root"/toolchain/obligations/{ob_term,ob_goals}.mkt "$root"/toolchain/certify/{cert_value,cert_digest}.mkt \
    "$root/toolchain/nativeproof/np_cert.mkt" "$work/sources/"
# lift DIR TARGET: both models of the sources in DIR.
lift() {
    local half
    for half in writer reader; do
        "$CERTIFICATE_WRITER" "$half" "$1"/{ob_term,ob_goals,cert_value,cert_digest,np_cert}.mkt > "$2/$half" || return 1
    done
    mv "$2/writer" "$2/CertificateWriterSource.lean"
    mv "$2/reader" "$2/CertificateReaderSource.lean"
}
mkdir "$work/control"
lift "$work/sources" "$work/control"
for name in CertificateWriterSource CertificateReaderSource; do
    if (( write )); then cp "$work/control/$name.lean" "$here/$name.lean"
    else cmp "$here/$name.lean" "$work/control/$name.lean"; fi
done
echo "The models of the certificate writer and decoder are the lifted source."

# The decoder theorem takes from cert_json::parse that the strings of a
# document in valid UTF-8 are valid UTF-8, and that no key is repeated. Here
# np_cert::decode alone must refuse the texts that break this. In a text @ is
# a digest. Three changed copies must give another answer for exactly the
# named texts.
# answers PROGRAM: NAME ANSWER for every text.
answers() {
    local name text answer
    while IFS=$'\t' read -r name _ text; do
        answer=$("$1" "$work/texts/$name") || return 1
        echo "$name $answer"
    done < "$here/certificate_writer/texts.tsv"
}
digest=\"sha256:$(printf '%064d' 7)\"
mkdir "$work/texts"
while IFS=$'\t' read -r name _ text; do
    printf '%b' "${text//@/$digest}" > "$work/texts/$name"
done < "$here/certificate_writer/texts.tsv"
production_observer certificate_reading CERTIFICATE_READING
answers "$CERTIFICATE_READING" > "$work/answers"
[[ $(wc -l < "$work/answers") -eq 15 ]] || { echo "did not read 15 texts" >&2; exit 1; }
awk -F '\t' '{ print $1, $2 }' "$here/certificate_writer/texts.tsv" | diff - "$work/answers"
count=0
while IFS=$'\t' read -r name file before after texts <&3; do
    module=${file##*/}
    mkdir "$work/parse_$name"
    production_change "$root/toolchain/$file" "$before" "$after" > "$work/parse_$name/$module"
    reading=
    production_observer certificate_reading reading "${module%.mkt}=$work/parse_$name/${module%.mkt}"
    answers "$reading" > "$work/changed"
    { diff "$work/answers" "$work/changed" || [[ $? = 1 ]]; } | sed -n 's/^> \([a-z_]*\) .*/\1/p' > "$work/found"
    printf '%s\n' $texts | diff - "$work/found" || { echo "The changed parser gives other answers: $name" >&2; exit 1; }
    count=$((count + 1))
done 3< "$here/certificate_writer/parsing.tsv"
[[ $count = 3 ]] || { echo "ran $count of 3 changed parsers" >&2; exit 1; }
echo "The decoder gave the expected answer for 15 texts, and 3 changed copies differed on the named ones."
(( mutations )) || exit 0

# check DIR MODULE...: the modules in this order, where DIR has the lifted
# ones. Lean takes a source only from below its working directory and looks
# all modules up in one root, so the other modules are linked there.
check() {
    local dir=$1 output=$1/root/audit/NativeProof name file
    shift
    for name in "$@"; do
        file=$here/$name.lean
        [[ $name != *Source ]] || file=$dir/$name.lean
        cp "$file" "$output/$name.lean" || return 1
        (cd "$dir/root" && LEAN_PATH=$dir/root:$modules "$lean" -DwarningAsError=true \
            -o "$output/$name.olean" "audit/NativeProof/$name.lean") > "$dir/log" 2>&1 || { echo "$name" > "$dir/failed"; return 1; }
    done
}
lean=$(cd "$root/formal/lean" && lake env which lean)
writer=(CertificateWriterSource WriterText WriterNumber WriterNames)
mkdir -p "$work/control/root/audit/NativeProof"
for file in "$modules"/audit/NativeProof/*.olean*; do
    case ${file##*/} in
        CertificateWriterSource.*|WriterText.*|WriterNumber.*|WriterNames.*|CertificateWriter.*|CertificateReaderSource.*|CertificateReader.*) ;;
        *) ln -s "$file" "$work/control/root/audit/NativeProof/" ;;
    esac
done
check "$work/control" "${writer[@]}" CertificateWriter CertificateReaderSource CertificateReader || { cat "$work/control/log" >&2; exit 1; }

# refuted COPY THEOREM: the models of the copy are valid, and a proof above
# them fails. The modules below an unchanged model are those of the control.
refuted() {
    local copy=$1 output=$1/root/audit/NativeProof name list
    mkdir -p "$1/root/audit"
    cp -R "$work/control/root/audit/NativeProof" "$output"
    list=(CertificateReaderSource CertificateReader)
    if [[ $2 == writer ]]; then list=("${writer[@]}" CertificateWriter)
    else cmp "$work/control/CertificateWriterSource.lean" "$copy/CertificateWriterSource.lean" || return 1; fi
    for name in "${list[@]}"; do rm "$output/$name.olean"; done
    if check "$copy" "${list[@]}"; then return 1; fi
    read -r name < "$copy/failed"
    [[ $name != *Source ]] && grep -q "$name.lean:.*error:" "$copy/log"
}

# Rows with the same name belong to one copy.
changed() {
    local copy=$work/$1
    case $2 in
        refused)
            if lift "$copy" "$copy" 2> /dev/null; then
                echo "The lift accepted the changed source: $1" >&2
                exit 1
            fi ;;
        writer|reader)
            lift "$copy" "$copy"
            refuted "$copy" "$2" || {
                echo "The change was not refuted: $1" >&2
                if [[ -f $copy/log ]]; then cat "$copy/log" >&2; fi
                exit 1
            } ;;
        *) echo "unknown outcome $2" >&2; exit 1 ;;
    esac
    echo "  $1: $2"
    count=$((count + 1))
    rm -r "$copy"
}
count=0
name=
while IFS=$'\t' read -r row outcome module before after <&3; do
    if [[ $row != "$name" ]]; then
        if [[ -n $name ]]; then changed "$name" "$expected"; fi
        name=$row expected=$outcome
        cp -R "$work/sources" "$work/$name"
    fi
    production_change "$work/$name/$module.mkt" "$before" "$after" > "$work/next"
    mv "$work/next" "$work/$name/$module.mkt"
done 3< "$here/certificate_writer/changes.tsv"
changed "$name" "$expected"
[[ $count = 31 ]] || { echo "ran $count of 31 changed copies" >&2; exit 1; }
echo "All $count changed copies were refused or lost the proof."
