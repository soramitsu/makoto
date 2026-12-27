# Shared by the audited source generators. Use a private working directory
# even when the executable is inherited from the enclosing audit stage.
write=0
mutations=0
inventory=
while [[ $# -gt 0 ]]; do
    case "$1" in
        --write) write=1 ;;
        --mutations) mutations=1 ;;
        --inventory=?*)
            [[ ${accept_inventory:-0} = 1 ]] || { echo "Unexpected inventory" >&2; exit 2; }
            inventory=${1#*=}
            ;;
        --inventory)
            [[ ${accept_inventory:-0} = 1 && $# -ge 2 && -n $2 ]] ||
                { echo "Unexpected or missing inventory argument" >&2; exit 2; }
            inventory=$2
            shift
            ;;
        -h|--help) echo "Usage: ${0##*/} [--write] [--mutations]${extra_usage:-}"; exit 0 ;;
        *) echo "Unknown option $1" >&2; exit 2 ;;
    esac
    shift
done
. "$here/runner/build.sh"
if [[ -n $inventory ]]; then
    cat < "$inventory" > "$tmp/inventory"
fi
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
cd "$tmp"
check_source() {
    local target="$here/$1.lean"
    if [[ $write = 1 ]]; then
        cp generated "$target"
    elif ! cmp -s generated "$target"; then
        echo "Generated $1.lean differs from the reviewed source" >&2
        exit 1
    fi
}
