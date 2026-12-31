#!/bin/sh
# Authenticate packet inputs before exposing any of them to independent
# replay. Only repository scripts run during the saved evidence check.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../.." && pwd -P)
s1=$root/formal/lean/audit/S1
usage() {
    echo 'usage: regenerated_archive.sh --packet DIR [--recordings ZIP] [--reextract]'
}
case ${1:-} in -h|--help) usage; exit 0 ;; esac
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/regenerated_host.sh"
. "$here/handler_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ -n "${SAIL_ARCHIVE:-}" ]; then
    folder=$(CDPATH='' cd -- "$(dirname "$SAIL_ARCHIVE")" && pwd -P)
    ln -s "$folder/${SAIL_ARCHIVE##*/}" "$work/readers/sail_archive"
fi
proof_reader sail_archive
archive_reader=$reader
if ! "$archive_reader" options "$@" >"$work/options"; then usage >&2; exit 2; fi
[ -s "$work/options" ] || proof_die 'no answer from sail_archive'
packet=$(jq -er '.packet' "$work/options")
# Read the switches here. A failed command in a condition looks like "no".
recordings=$(jq 'has("recordings")' "$work/options")
reextract=$(jq '.reextract == true' "$work/options")
packet=$(CDPATH='' cd -- "$packet" && pwd -P)
branch_answer "$work/reply" "$archive_reader" files "$packet" "$root"
cat "$work/reply"
branch_answer "$work/base.zip" "$archive_reader" inputs "$packet"
unset UNZIP UNZIPOPT ZIPINFO ZIPINFOOPT
mkdir "$work/unpacked"
unzip -q "$work/base.zip" -d "$work/unpacked"
bundle=$work/unpacked/qualification-field-20261220
test -d "$bundle"
e=$packet/s1
(
    cd "$root"
    sh "$s1/corevc_scalar.sh" identity --bundle "$bundle" --check-report "$e/scalar/identity.json"
    sh "$s1/corevc_entry.sh" --bundle "$bundle" --check-report "$e/entry/entry.json"
    bash "$s1/corevc_mixed.sh" --bundle "$e/mixed" --check-report "$e/mixed/report.json"
    bash "$s1/corevc_structured.sh" --bundle "$e/structured/bundle" --check-report "$e/structured/structured.json"
    bash "$s1/nested_loan/borrow_chain.sh" --audit archive --bundle "$e/ownership"
    bash "$s1/nested_loan/borrow_certificate.sh" --bundle "$e/ownership"
    bash "$s1/nested_loan/borrow_certificate_link.sh" --bundle "$e/ownership"
)
branch_answer "$work/generation" "$archive_reader" generation "$packet/toolchain"
branch_answer "$work/reply" "$archive_reader" helpers "$packet/arm64/replay/observations.json" "$packet/arm64/helper-new.json"
projection_archive "$packet" "$bundle" "$work/generation"
branch_answer "$work/reply" "$archive_reader" recordings "$packet" "$here"
cat "$work/reply"
if [ "$recordings" = true ]; then
    zip=$(jq -er '.recordings' "$work/options")
    cp -- "$zip" "$work/recordings.zip"
    branch_answer "$work/member" "$archive_reader" companion "$packet" "$work/recordings.zip"
    member=$(cat "$work/member")
    LC_ALL=C unzip -Z -t "$work/recordings.zip" >"$work/listing"
    unzip -p "$work/recordings.zip" "$member" >"$work/manifest"
    branch_answer "$work/reply" "$archive_reader" listing "$packet" "$work/listing" "$work/manifest"
    cat "$work/reply"
fi
if [ "$reextract" = true ]; then
    projection_reextract "$packet" "$bundle"
fi
printf '%s\n' 'Saved bindings checked. No compiler, prover or emulator executed.'
finished=yes
