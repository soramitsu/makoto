"""Read and build the pinned Sail model for the remaining Python drivers.

vector_sail.sh runs the linked trials.
"""
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, qualify_collected, vector_entry
    from .isa_crosscheck_spec import check
else:
    import arm
    import qualify_collected
    import vector_entry
    from isa_crosscheck_spec import check

from core_binding import read_regular as read

HERE = Path(__file__).resolve().parent
SNAPSHOT = "44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e"
MODEL = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
RUNTIME = "8217b279ef55b3c32e792b9683a75f2ce0cfad29"
LIB = {
    "elf.c": "686c15735203838b732729431df80f6a8cdec253be88611c7a7728ef006a55c4",
    "elf.h": "d133974d920ce644dcb6e780672ea656faaa664f640f58e77fe7a45c089bba55",
    "rts.c": "ecdfcbfcf674f5c85af4b16e08beb9764af8e1304876e9c958def296ed7bd73c",
    "rts.h": "66f46afd28eb07b2d66596e728e3309e6c1cc561237ce017db3218d225f5c3f8",
    "sail.c": "546a00028b7218bc2ce257f9d90472b7176f6463c72649e4b7295044704a8f17",
    "sail.h": "db38a93d5ddf9517fe03e8c2772288cf51ff856988b2f64f9326a667cf7e0615",
    "sail_failure.c": "bc74d349fa1d29fa218b52202b18fb71ae61127d656d507bd811fa6c2c42bc2e",
    "sail_failure.h": "1169c3b9826ecb8c46f5d8eec2ce7c13a75dfe56d4ce3c5d764e98a8c27d84d8",
}
X = [f"x{i}" for i in range(31)]
Q = [f"q{i}" for i in range(32)]
SCALAR = X+["sp", "nzcv"]


def header(src):
    """Keep this adapter usable by the isolated runtime replay."""
    from core_binding import run_checker
    return run_checker("reconciliation/sail_snapshot", ["header"], [src]).decode()


def _stage(mode, source, target, error=None):
    from core_binding import checker_path
    tool = checker_path("reconciliation/sail_snapshot")
    process = subprocess.run([tool, mode, source, target], capture_output=True)
    check(process.returncode == 0, error or process.stderr.decode().strip() or "bad Sail input")


def _unpack(snapshot, work):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        _stage("snapshot", snapshot, folder, "wrong Arm emulator snapshot")
        with (folder/"model").open("xb") as stream:
            subprocess.run(["gzip", "-dc", folder/"armv9.c.gz"], stdout=stream, check=True)
        _stage("model", folder/"model", work, "wrong Arm model")


def model(snapshot):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        _unpack(snapshot, folder)
        return (folder/"armv9.c").read_bytes()


def boundaries(src):
    from core_binding import run_checker
    rows = run_checker("reconciliation/hidden_sources", ["index"], [src])
    return {name.encode(): (start, end) for name, start, end in json.loads(rows)}


def prepare(snapshot, runtime, work):
    _unpack(snapshot, work)
    _stage("runtime", runtime, work)
    (work/"vector_sail.c").write_bytes(read(HERE/"vector_sail.c", 1 << 20, "invalid Sail adapter"))


def build(work, gmp, *, trace=False, continuous=False):
    flags = ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG"]
    subprocess.run(flags+["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
    prog = work/"sail-steps"
    if trace or continuous:
        flags.append("-DMAKOTO_SAIL_TRACE")
    if continuous:
        flags.append("-DMAKOTO_SAIL_CONTINUOUS")
    subprocess.run(flags+["-O2", "-o", str(prog), "vector_sail.c", "armv9.o",
                          *(k for k in LIB if k.endswith(".c")), "-L", str(gmp.resolve()/"lib"),
                          "-lgmp", "-lz"], cwd=work, check=True)
    return prog


def pack(*nums):
    return struct.pack(f"<{len(nums)}Q", *nums)


def regions(image, kind):
    data = read(image, 0x100000, "grouped image")
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"measure"
        path.write_bytes(data)
        linked = arm.Image(path)
        raw = arm.linked(path)
    base, _ = linked.symbol(arm.SYMBOL)
    target, scalar = linked.symbol("_mk_fn7")
    check((base, sha256(raw).hexdigest()) == vector_entry.PINS[kind]
          and arm.grouped_frame(linked, raw) == 1088, "different grouped code")
    return sha256(data).hexdigest(), dict(batch=(base, raw), scalar=(target, scalar))


def inputs(evidence, kind):
    """The second timed build must have the same extracted functions."""
    versions = []
    for index, suffix in enumerate(("", "-rebuild")):
        path = evidence/("niuepay-vector"+suffix)/kind/"measure"
        data = read(path, 1 << 20, "invalid measured link")
        with TemporaryDirectory() as tmp:
            frozen = Path(tmp)/"measure"
            frozen.write_bytes(data)
            digest, bodies = regions(frozen, kind)
        check(digest == qualify_collected.IMAGES[index][kind], "wrong Sail trial link")
        versions.append((digest, bodies, data))
    check(versions[0][1] == versions[1][1], "different batch or fallback on rebuild")
    if kind == "chain":
        # Compare every extra caller word and PC, including the failure edges.
        def calls(raw):
            plan = arm.run_checker("reconciliation/vector_checks", ["caller-plan"], [raw])
            return {k: [(pc, raw[pc:pc+4]) for pc in pcs]
                    for k, pcs in json.loads(plan)["regions"].items()}

        check(calls(versions[0][2]) == calls(versions[1][2]), "different caller on rebuild")
    return [x[0] for x in versions], versions[0][1], versions[0][2]
