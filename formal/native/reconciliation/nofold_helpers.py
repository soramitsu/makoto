"""Extra primitives for the exact no-fold control. Disabled on all other inputs."""
from contextlib import contextmanager
from functools import lru_cache
from contextvars import ContextVar
import json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

MODEL = "8663cfdfca7511dd98a635fe9d22a352c9ecd1a119ab4d77892419a225f39f5f"
_SCOPE = ContextVar("unfolded_arm_emulator",default=False)


def enabled():
    return _SCOPE.get()


def native(mode, *inputs):
    if __package__:
        from . import trajectory
    else:
        import trajectory
    return trajectory.run_checker("reconciliation/reader_checks", [mode], inputs)


@lru_cache(maxsize=1)
def references():
    return tuple(s.encode() for s in json.loads(native("references")))


def helpers(zeros, fp16, impl, header):
    if __package__:
        from . import regenerated_tokens as c
    else:
        import regenerated_tokens as c
    expected_zeros, expected_fp16, _, _ = references()
    c.correspond(expected_zeros, zeros)
    c.correspond(expected_fp16, fp16)
    native("runtime", impl, header)


@contextmanager
def control(packet,model):
    if __package__:
        from . import regenerate_sail as gen, regenerated_tokens as census
    else:
        import regenerate_sail as gen
        import regenerated_tokens as census
    census.check(sha256(model).hexdigest()==MODEL,"different control emission")
    index=census.index(model)
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        helpers(model[index["zZeros"]],model[index["zHaveFP16Ext"]],
                (lib/"sail.c").read_bytes(),(lib/"sail.h").read_bytes())
    token=_SCOPE.set(True)
    try:
        yield
    finally:
        _SCOPE.reset(token)


def observe():
    """Exercise the decoder and context manager through the shared reader instance."""
    import os
    if __package__:
        from . import decode_bodies as decoder, execute_bodies as executor
        from . import regenerate_sail as gen, regenerated_tokens as census
    else:
        import decode_bodies as decoder
        import execute_bodies as executor
        import regenerate_sail as gen
        import regenerated_tokens as census

    def result(test, *args):
        try:
            return [True, test(*args)]
        except ValueError:
            return [False]

    probes, calls, edits = json.loads(native("primitive-plan"))

    def primitive(values):
        return decoder.compare_paths(*values)[1][2][0]

    def changed(parts):
        outcomes = [result(helpers, *parts)]
        for i, before, after in edits:
            edited = list(parts)
            edited[i] = parts[i].replace(before.encode(), after.encode())
            census.check(edited[i] != parts[i], "missing helper edit")
            outcomes.append(result(helpers, *edited))
        return outcomes

    def wrong_model():
        with control(None, b"unit main(void) {return UNIT;}"):
            return enabled()

    default = [enabled(), *(result(primitive, row) for row in probes[:2]),
               result(wrong_model), result(helpers, b"", b"", b"", b"")]
    synthetic = changed(references())
    live = None
    model = os.environ.get("MAKOTO_NOFOLD_C")
    packet = os.environ.get("MAKOTO_PRIOR")
    if model and packet:
        root = Path(packet)
        code = gen.pin.read(Path(model), 512 << 20, MODEL)
        index = census.index(code)
        with TemporaryDirectory() as tmp:
            lib = Path(tmp)/"library"
            gen.stage_library(root/"inputs/releases/sail-0.19.tbz", lib)
            results = changed((code[index["zZeros"]], code[index["zHaveFP16Ext"]],
                               (lib/"sail.c").read_bytes(), (lib/"sail.h").read_bytes()))
        with control(root, code):
            states = [enabled()]
            rows = [result(primitive, p) for p in probes]
            execution = object.__new__(executor.Execution)
            execution.c = True
            env = {}
            execution.assign = lambda k, value: env.update({k: value})
            answers = [result(execution.call, "undefined_int", tuple(map(tuple, args)))
                       for args in calls]
        states.append(enabled())
        try:
            with control(root, code):
                states.append(enabled())
                raise RuntimeError("scope control")
        except RuntimeError:
            states.append(True)
        states.append(enabled())
        live = [results, rows, [answers, env], states]
    print(native("primitives", decoder.canonical([default, synthetic, live])).decode(), end="")
