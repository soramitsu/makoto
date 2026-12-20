"""Build a separate instrumented Sail adapter from the pinned sources.

The child has no access to proposed checkpoints through its input. Keep
the original observer and the new step stream independent. The caller
must still check both outputs before reporting success.
"""
from pathlib import Path

if __package__:
    from . import retail_monitor, vector_continuous as continuous
else:
    import retail_monitor
    import vector_continuous as continuous

check = continuous.check
HERE = Path(__file__).resolve().parent


def replace(data, key, replacement):
    check(data.count(key) == 1, "unexpected observer source: "+key)
    return data.replace(key, replacement)


def instrument(work):
    for name, pin in retail_monitor.ADAPTER.items():
        check(continuous.digest((work/name).read_bytes()) == pin, "changed observer "+name)
    (work/"step_stream.h").write_bytes((HERE/"step_stream.h").read_bytes())
    adapter = work/"vector_continuous.h"
    text = adapter.read_text()
    text = replace(text, '#include <string.h>',
                   '#include <string.h>\n#include "sail_heap.h"\n#include "step_stream.h"')
    check(text.count("*z_Z.data[r].bits") == 3, "unexpected observer vector accesses")
    text = text.replace("*z_Z.data[r].bits", "step_vector(r)")
    text = replace(text, "    boot();", "    sail_heap_install();\n    boot();")
    text = replace(text, "    initialize();",
                   "    initialize();\n    sail_heap_open();\n    step_open();")
    text = replace(text, "        zstep_model(UNIT);",
                   "        step_start();\n        zstep_model(UNIT);\n"
                   "        sail_heap_step();\n        step_save();")
    text = replace(text, "    model_fini();",
                   "    step_close();\n    sail_heap_close();\n    model_fini();")
    adapter.write_text(text)
    runtime = work/"rts.c"
    text = runtime.read_text()
    text = replace(text, "void write_mem(uint64_t address, uint64_t byte)",
                   "extern uint64_t step_byte(uint64_t, uint64_t, bool);\n"
                   "void write_mem(uint64_t address, uint64_t byte)")
    text = replace(text, "  trace_access(address, true);",
                   "  trace_access(address, true);\n  step_byte(address, byte, true);")
    text = replace(text, "return (uint64_t) current->mem[offset];",
                   "return step_byte(address, current->mem[offset], false);")
    text = replace(text, "return 0x00;\n}\n\nunit write_tag_bool",
                   "return step_byte(address, 0, false);\n}\n\nunit write_tag_bool")
    runtime.write_text(text)


def prepare(work, snapshot, runtime):
    if __package__:
        from . import sail_heap
    else:
        import sail_heap
    continuous.prepare(work, snapshot, runtime)
    instrument(work)
    sail_heap.prepare(work)


def build(work, gmp):
    if __package__:
        from . import sail_heap
    else:
        import sail_heap
    return sail_heap.build(work, gmp)
