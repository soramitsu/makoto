#!/usr/bin/env bash
# Lift the certificate writer and the decoder of toolchain/nativeproof with
# their helpers to CertificateWriterSource.lean. CertificateWriter.lean proves
# that the writer prints the canonical bytes of every typed certificate, and
# CertificateReader.lean that every record the decoder accepts is the record
# of a typed certificate. With --mutations changed copies must be refused or
# lose their proof.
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
lift() {
    "$CERTIFICATE_WRITER" lift "$1"/{ob_term,ob_goals,cert_value,cert_digest,np_cert}.mkt
}
lift "$work/sources" > "$work/lifted"
if (( write )); then cp "$work/lifted" "$here/CertificateWriterSource.lean"
else cmp "$here/CertificateWriterSource.lean" "$work/lifted"; fi
echo "The model of the certificate writer and decoder is the lifted source."
(( mutations )) || exit 0

# prove DIR THEOREM...: the modules above the lifted source
# DIR/CertificateWriterSource.lean up to the named theorems. A module is looked
# up in one root, so the others are linked there.
prove() {
    local output=$1/root/audit/NativeProof name file dir=$1
    shift
    mkdir -p "$output"
    for file in "$modules"/audit/NativeProof/*.olean*; do
        case ${file##*/} in
            CertificateWriterSource.*|WriterText.*|WriterNumber.*|WriterNames.*|CertificateWriter.*|CertificateReader.*) ;;
            *) ln -s "$file" "$output/" ;;
        esac
    done
    for name in CertificateWriterSource WriterText WriterNumber WriterNames "$@"; do
        file=$here/$name.lean
        [[ $name != CertificateWriterSource ]] || file=$dir/$name.lean
        (cd "$root/formal/lean" && lake env env "LEAN_PATH=$dir/root:$modules" \
            lean -DwarningAsError=true -o "$output/$name.olean" "$file") > "$dir/log" 2>&1 || return 1
    done
}
mkdir "$work/control"
cp "$work/lifted" "$work/control/CertificateWriterSource.lean"
prove "$work/control" CertificateWriter CertificateReader || { cat "$work/control/log" >&2; exit 1; }

# Rows with the same name belong to one copy.
changed() {
    local copy=$work/$1 theorem
    case $2 in
        refused)
            if lift "$copy" > "$copy/CertificateWriterSource.lean" 2> /dev/null; then
                echo "The lift accepted the changed writer: $1" >&2
                exit 1
            fi ;;
        writer|reader)
            lift "$copy" > "$copy/CertificateWriterSource.lean"
            if cmp -s "$work/lifted" "$copy/CertificateWriterSource.lean"; then
                echo "The change $1 is missing in the model" >&2
                exit 1
            fi
            if [[ $2 == writer ]]; then theorem=CertificateWriter; else theorem=CertificateReader; fi
            if prove "$copy" "$theorem"; then
                echo "The proof passed for the changed writer: $1" >&2
                exit 1
            fi
            grep -q "^audit/NativeProof.*error:\|^$here.*error:" "$copy/log" || { cat "$copy/log" >&2; exit 1; } ;;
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
[[ $count = 17 ]] || { echo "ran $count of 17 changed copies" >&2; exit 1; }
echo "All $count changed writers were refused or lost the proof."
