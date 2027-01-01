#!/bin/sh
# Link any objects for Linux without the checks of link.sh, for tests.
#   sh join.sh SYSROOT OUTPUT OBJECT...
#   sh join.sh SYSROOT compile OPTION...
#   sh join.sh SYSROOT assemble SOURCE.s OUTPUT.o
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/common.sh"
sysroot "$1"
shift
case $1 in
    compile | assemble) "$@" ;;
    *) join "$@" ;;
esac
