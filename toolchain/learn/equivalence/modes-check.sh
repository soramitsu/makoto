#!/bin/sh
# Replay the recorded package comparisons. The file inventory alone
# cannot detect an empty output directory left behind by a failed proof.
set -eu
[ "$#" = 1 ] || { echo 'usage: modes-check.sh KAMOTSU' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
driver=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
[ -x "$driver" ] || exit 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-modes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
export LEARN_DRIVER="$driver" LEARN_REFUSALS="$tmp/refusals"
export HOME="$tmp/home" TMPDIR="$tmp/work" ELAN_HOME="$tmp/no-elan"
mkdir "$HOME" "$TMPDIR"
cat >"$tmp/compare" <<'END'
#!/bin/sh
set -eu
status=0
"$LEARN_DRIVER" "$@" || status=$?
if [ "$status" != 0 ]; then
    while [ "$#" -gt 1 ]; do
        if [ "$1" = --out ]; then
            if [ -e "$2" ] || [ -L "$2" ]; then
                echo "refused comparison left $2" >&2
                exit 125
            fi
            echo refused >> "$LEARN_REFUSALS"
        fi
        shift
    done
fi
exit "$status"
END
chmod 700 "$tmp/compare"
sh "$here/../compare_command/command_check.sh" "$tmp/compare" modes
# One stricter syntactic claim, nine observation cases and ten invalid
# partial comparisons each request publication at a fresh destination.
[ "$(wc -l < "$LEARN_REFUSALS")" -ge 20 ]
