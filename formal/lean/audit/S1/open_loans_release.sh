#!/usr/bin/env bash
set -euo pipefail
usage() {
    echo 'Usage: bash open_loans_release.sh [--family loans|boxes|combined] --kamotsu FILE'
    echo '       (--observer FILE --out NEW_DIRECTORY | --releases DIRECTORY)'
}
bad() { usage >&2; exit 2; }
family=loans compiler='' observer='' out='' releases=''
while (( $# )); do
    case $1 in --help|-h) usage; exit 0 ;; esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --family) family=$2 ;;
        --kamotsu) compiler=$2 ;;
        --observer) observer=$2 ;;
        --out) out=$2 ;;
        --releases) releases=$2 ;;
        *) bad ;;
    esac
    shift 2
done
case $family in loans|boxes|combined) ;; *) bad ;; esac
[[ $compiler && ( ( $out && $observer && ! $releases ) ||
   ( $releases && ! $out && ! $observer && $family != loans ) ) ]] || bad
location=$(cd "$(dirname "$0")" && pwd -P)
# shellcheck source=open_cases/host.sh
source "$location/open_cases/host.sh"
freeze "$compiler" "$observer"
if [[ $out ]]; then
    produce "$family" "$out"
else
    negative "$family" "$releases"
fi
