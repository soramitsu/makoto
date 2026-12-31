#!/bin/sh
# Run a command in a running Lima guest, for the variable RUN of check.sh.
#   sh guest.sh INSTANCE COMMAND ARGUMENT...
# The streams and the status are those of the command. A signal gives the
# status that a shell reports, and the message of that shell is left out.
# This is `limactl shell` without its start, which takes most of the time.
set -eu
instance=$1
shift
line=
for word do
    case $word in *\'*) word=$(printf '%s\n' "$word" | sed "s/'/'\\\\''/g") ;; esac
    line="$line '$word'"
done
exec ssh -F "${LIMA_HOME:-$HOME/.lima}/$instance/ssh.config" "lima-$instance" \
    "cd / && { $line 2>&3 3>&-; } 3>&2 2> /dev/null; exit \$?"
