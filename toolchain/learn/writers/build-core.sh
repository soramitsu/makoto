#!/bin/sh
# Build a Learn tool that reads canonical Core and runs checked functions.
# Pass the build-tool.sh arguments through the explicit module list.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tool=$(CDPATH='' cd "$here/../.." && pwd -P)
exec sh "$tool/build-tool.sh" "$@" \
    "$here/checked_core" "$here/labels" "$here/row_layout" "$here/observe" \
    "$tool"/core/wire "$tool"/core/declarations "$tool"/core/execution "$tool"/core/specs \
    "$tool"/image/image "$tool"/image/core_ids "$tool"/image/core_types \
    "$tool"/validate/val_asm "$tool"/validate/val_print "$tool"/validate/val_diag \
    "$tool"/validate/val_types "$tool"/validate/val_spec "$tool"/validate/val_flow \
    "$tool"/validate/val_profile "$tool"/validate/val_body "$tool"/validate/val_records \
    "$tool"/validate/val_graph "$tool"/validate/val_items "$tool"/interp/int_admit \
    "$tool"/interp/int_big "$tool"/interp/int_heap "$tool"/interp/int_types \
    "$tool"/interp/int_code "$tool"/interp/int_eval "$tool"/interp/int_body "$tool"/interp/int_sched \
    "$tool"/interp/int_world "$tool"/interp/int_state "$tool"/interp/int_builtin "$tool"/interp/int_exec \
    "$tool"/interp/int_run
