#!/bin/sh
set -eu
test "$LC_ALL" = C
test "$SAIL_PLUGIN_DIR" = "$SAIL_DIR/plugins"
test "$HOME" = "$SAIL_DIR/home"
test "$TMPDIR" = "$SAIL_DIR/tmp"
test "$PATH" = "$SAIL_DIR/tools:/bin:/usr/bin"
case "$1" in
  -version) echo 'Sail 0.19.0 (fixture)';exit ;;
  -dir) echo "$SAIL_DIR";exit ;;
esac
test ! -e z3_problems && test ! -e c/armv9.c
test -f "$SAIL_DIR/lib/concurrency_interface/translation.sail"
test -f "$SAIL_PLUGIN_DIR/sail_plugin_ocaml.cmxs"
test "$1" = -dprofile
echo "compiler $*"
echo 'diagnostic' >&2
echo '#include "sail.h"' >c/armv9.c
echo "/* step_model( Branchtypetaken $* */" >>c/armv9.c
