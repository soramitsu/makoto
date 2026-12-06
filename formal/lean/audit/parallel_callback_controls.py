"""Execute the emitted callback, guard and dispatcher and observe their writes."""

import ctypes
import re
import subprocess

import parallel_dispatch
from parallel_control_witnesses import write_witnesses
from parallel_guards import callback_prefix, changed, extract
from parallel_pipeline_controls import CALLBACK_EDITS, GUARD_EDIT, WORKER_EDIT


WORD = ctypes.c_uint64
MASK = 2**64 - 1
SPAN = 24
SEED = 0x243F6A8885A308D3
MULTIPLIER = 0x9E3779B97F4A7C15


def initial(tag, i):
    return ((i + 1) * MULTIPLIER + SEED * tag) & MASK


def mix(word, key, shift):
    word ^= key
    for _ in range(4):
        a = ((word ^ (word >> shift)) * 0xBF58476D1CE4E5B9) & MASK
        b = ((a ^ (a >> 27)) * 0x94D049BB133111EB) & MASK
        word = b ^ (b >> 31)
    return word


def compile_callbacks(folder, ordinary, arity, runtime_shift):
    name, wrapper = extract(ordinary, arity, runtime_shift)
    start = ordinary.index(callback_prefix(name, arity))
    original = ordinary[start:ordinary.index("\n}", start) + 2]
    callbacks = {"original": original}
    callback_names = [name + "_chunk"]
    sources = ["#include <stdint.h>\n#include <stddef.h>\nstatic int mk_interleave64;", original]
    for label, (old, new) in CALLBACK_EDITS.items():
        callbacks[label] = changed(original, old, new)
        sources.append(changed(callbacks[label], callback_names[0], label))
        callback_names.append(label)

    dispatcher = parallel_dispatch.SOURCE.read_text()
    if ordinary.count(dispatcher) != 1:
        raise ValueError("expected the complete production dispatcher in the emitted translation unit")
    changed_range = changed(dispatcher, *WORKER_EDIT)
    changed_guard = changed(wrapper, *GUARD_EDIT)
    sources.extend([
        dispatcher, changed_range.replace("mk_parallel_", "mutant_parallel_").replace("mk_range_fn", "mutant_range_fn"),
        wrapper, changed(changed_guard, "int " + name + "(", "int wrong_guard("),
        changed(changed(wrapper, "int " + name + "(", "int wrong_range("), "mk_parallel_apply(", "mutant_parallel_apply("),
        """
void execute(unsigned variant, int interleave, void *out, const void *in,
             size_t first, size_t count, const uint64_t *args) {
    static void (*const callbacks[])(void *, const void *, size_t, size_t, const uint64_t *) = {
        """ + ", ".join(callback_names) + """
    };
    mk_interleave64 = interleave;
    callbacks[variant](out, in, first, count, args);
}

int apply_map(unsigned variant, void *out, const void *in, size_t count, const uint64_t *args) {
    workers_seen = 0;
    mk_interleave64 = 1;
    int accepted = variant == 0 ? """ + name + """(out, in, count, args)
        : variant == 1 ? wrong_guard(out, in, count, args) : wrong_range(out, in, count, args);
    return accepted ? (int)workers_seen : -1;
}
"""])
    source = folder / "range_callbacks.c"
    library = folder / "range_callbacks.so"
    source.write_text("\n".join(sources))
    include = folder / "dispatch"
    include.mkdir(exist_ok=True)
    (include / "dispatch.h").write_text("#ifndef PROBE_DISPATCH_H\n#define PROBE_DISPATCH_H\n"
                                         + parallel_dispatch.DISPATCH_STUB + "\n#endif\n")
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
                    "-D__APPLE__=1", "-I", str(folder), str(source), "-o", str(library)], check=True)
    lib = ctypes.CDLL(str(library.resolve()))
    lib.execute.argtypes = [ctypes.c_uint, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                            ctypes.c_size_t, ctypes.c_size_t, ctypes.POINTER(WORD)]
    lib.execute.restype = None
    lib.apply_map.argtypes = [ctypes.c_uint, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(WORD)]
    lib.apply_map.restype = ctypes.c_int
    return lib, callbacks, wrapper, changed_guard, changed_range


def check_callback_ranges(folder, ordinary, arity, runtime_shift):
    lib, callbacks, wrapper, changed_guard, changed_range = compile_callbacks(folder, ordinary, arity, runtime_shift)
    mutants = {label: n for n, label in enumerate(callbacks)}
    initial_words = [[initial(tag, i) for i in range(SPAN)] for tag in range(3)]

    def arguments(src, key, shift):
        inputs = src if arity == 1 else (ctypes.POINTER(WORD) * 2)(src, key)
        captures = ([SEED] if arity == 1 else []) + ([shift] if runtime_shift else [])
        return inputs, (WORD * len(captures))(*captures) if captures else None

    def differences(variant, interleave, first, count, alias, shift):
        buffers = [(WORD * SPAN)(*values) for values in initial_words]
        src = 0 if alias == 1 else 1
        key = 0 if alias == 2 else 2
        inputs, args = arguments(buffers[src], buffers[key], shift)
        lib.execute(variant, interleave, buffers[0], inputs, first, count, args)
        expected = initial_words[0].copy()
        for i in range(first, first + count):
            expected[i] = mix(initial_words[src][i], SEED if arity == 1 else initial_words[key][i], shift)
        if any(list(buffers[i]) != initial_words[i] for i in (1, 2)):
            raise ValueError("callback wrote outside the destination allocation")
        return {i: (expected[i], buffers[0][i]) for i in range(SPAN) if buffers[0][i] != expected[i]}

    cases = 0
    spans = [(first, n) for first in (0, 3) for n in (0, 1, 7, 8, 9, 15, 16, 17)]
    spans.append((SPAN, 0))
    for interleave in (0, 1):
        for first, count in spans:
            for alias in range(arity + 1):
                for shift in ((0, 32, 63) if runtime_shift else (30,)):
                    case = (interleave, first, count, alias, shift)
                    wrong = differences(0, *case)
                    if wrong:
                        raise ValueError(f"production range {case} changed words {sorted(wrong)}")
                    cases += 1

    shift = 32 if runtime_shift else 30
    observations = {}
    for interleave in (0, 1):
        tail = differences(mutants["short_tail"], interleave, 3, 9, 0, shift)
        if set(tail) != {11}:
            raise ValueError("short-tail control did not leave just the final word unwritten")
        base = differences(mutants["wrong_base"], interleave, 3, 9, 0, shift)
        if 0 not in base:
            raise ValueError("destination-base control did not overwrite the prefix sentinel")
        stride = differences(mutants["short_stride"], interleave, 3, 8, 1, shift)
        if set(stride) != ({10} if interleave else set()):
            raise ValueError("stride control did not isolate the repeated in-place word")
        if interleave:
            observations.update(short_tail=tail[11], wrong_base=base[0], short_stride=stride[10])

    # out starts one word after the first input. With eight lanes, the
    # altered guard admits a snapshot read where sequential iteration 1
    # would read the value just stored by iteration 0.
    for variant in (0, 1):
        storage = (WORD * (SPAN * 3))(*sum(initial_words, []))
        dest = ctypes.byref(storage, ctypes.sizeof(WORD))
        key = ctypes.cast(ctypes.byref(storage, 2 * SPAN * ctypes.sizeof(WORD)), ctypes.POINTER(WORD))
        inputs, args = arguments(storage, key, shift)
        source = list(storage)
        for i in range(8):
            source[1+i] = mix(source[i], SEED if arity == 1 else key[i], shift)
        code = lib.apply_map(variant, dest, inputs, 8, args)
        if variant == 0:
            if code != -1 or list(storage) != sum(initial_words, []):
                raise ValueError("production guard failed to refuse displaced overlap")
        elif code != 0 or storage[2] == source[2]:
            raise ValueError("changed guard did not admit a differing snapshot write")
        else:
            observations["wrong_guard"] = (source[2], storage[2])

    grain = int(re.search(r"mk_parallel_apply\(out, in, count, ([1-9]\d*),", wrapper)[1])
    count = 4 * grain + 1
    buffers = [(WORD * count)(*(initial(tag, i) for i in range(count))) for tag in range(3)]
    inputs, args = arguments(buffers[1], buffers[2], shift)
    expected = [mix(buffers[1][i], SEED if arity == 1 else buffers[2][i], shift) for i in range(count)]
    for variant in (0, 2):
        dest = (WORD * count)(*buffers[0])
        if lib.apply_map(variant, dest, inputs, count, args) != 4:
            raise ValueError("worker control did not exercise four reverse-ordered callbacks")
        differences_at = {i for i in range(count) if dest[i] != expected[i]}
        if differences_at != (set() if variant == 0 else {grain-1, grain}):
            raise ValueError("worker range control did not isolate the omitted remainder words")
        if variant == 2:
            observations["wrong_range"] = (expected[grain], dest[grain])

    write_witnesses(folder, callbacks, wrapper, changed_guard, changed_range, arity, runtime_shift,
                    grain, SPAN, SEED, MULTIPLIER, observations)
    variant = "runtime" if runtime_shift else "fixed"
    print(f"{variant} shift, {arity} input stream(s): {cases} emitted callback ranges and the "
          f"{count}-word reverse dispatch matched the scalar result. Tail, stride, base, guard "
          "and worker mutations changed the expected words.", flush=True)
