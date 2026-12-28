"""Marshal in-memory proof observations for the Makoto Core checker."""

import atexit
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from threading import Lock


_build = Lock()


@lru_cache(maxsize=None)
def _checker(package, *, binary=None):
    # Proof workers may need hundreds of bindings. Build once per process,
    # from local checker sources only, outside both checkout and evidence.
    root = Path(__file__).resolve().parent
    source = (root / package).resolve()
    if root not in source.parents:
        raise ValueError("expected a checker under formal/native")
    name = source.name if binary is None else binary
    if not name or name != Path(name).name or name in (".", ".."):
        raise ValueError("expected a package executable name")
    work = tempfile.TemporaryDirectory(prefix=source.name + "-")
    atexit.register(work.cleanup)
    stage = Path(work.name)
    if source == root / "windows/core_sources":
        # Mirror the relative dependency inside the disposable work tree.
        # Only checkout sources participate. Evidence cannot supply a path.
        library = stage / "core_tree"
        shutil.copytree(root / "core_tree/src", library / "src")
        shutil.copy2(root / "core_tree/Kamotsu.toml", library)
        stage = stage / "windows/core_sources"
        stage.mkdir(parents=True)
    elif source in (root / "release/slot_claims", root / "release/frame_paths"):
        library = stage / "term_bindings"
        shutil.copytree(root / "release/term_bindings/src", library / "src")
        shutil.copy2(root / "release/term_bindings/Kamotsu.toml", library)
        stage = stage / source.name
        stage.mkdir()
    shutil.copy2(source / "Kamotsu.toml", stage)
    shutil.copytree(source / "src", stage / "src")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", stage, "build"],
                   check=True, stdout=subprocess.DEVNULL)
    return stage / "target" / "debug" / (name + (".exe" if os.name == "nt" else ""))


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


@lru_cache(maxsize=1)
def _streaming_checker():
    work = tempfile.TemporaryDirectory(prefix="norito-rup-")
    atexit.register(work.cleanup)
    binary = Path(work.name) / "rup"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    Path(__file__).with_name("rup.cpp"), "-o", binary], check=True)
    return binary


def replay(cnf, proof):
    """Check the exact DIMACS and LRAT files independently of Lean's reflection."""
    # Large refutations can exceed a gigabyte. Preserve the streaming
    # implementation for these inputs and for unusually large formulas.
    stream = Path(proof).stat().st_size >= 1024 * 1024 or Path(cnf).stat().st_size > 128 * 1024 * 1024
    with _build:
        checker = _streaming_checker() if stream else _checker("rup_check")
    checked = subprocess.run([checker, cnf, proof], capture_output=True, text=True)
    if checked.returncode:
        raise ValueError(checked.stderr.strip() or "native RUP checker failed")


def run_checker(package, args, inputs, *, trailing=(), binary=None):
    with _build:
        checker = _checker(package) if binary is None else _checker(package, binary=binary)
    with tempfile.TemporaryDirectory(prefix="core-inputs-") as temp:
        paths = []
        for i, data in enumerate(inputs):
            path = Path(temp) / str(i)
            path.write_bytes(data)
            paths.append(path)
        result = subprocess.run([checker, *args, *paths, *trailing], capture_output=True)
        if result.returncode or not result.stdout:
            raise ValueError(result.stderr.decode().strip() or "invalid Core inputs")
        return result.stdout


def core_check(mode, *values):
    return run_checker("core_tables", [mode], (v if mode == "source" else encoded(v) for v in values))


def compare_core(reference, candidate):
    return json.loads(core_check("compare", reference, candidate))


def qualified_calls(core, value, *, source_locations=True):
    return json.loads(core_check("qualify" if source_locations else "qualify-no-spans", core, value))


def binding_digest(core, fragment, *, source_locations=True):
    return core_check("digest" if source_locations else "digest-no-spans", core, fragment).decode()


HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def audit_module(folder, name):
    folder = Path(folder).resolve()
    (folder / "audit/Norito").mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(folder))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", folder / f"audit/Norito/{name}.olean",
                    f"audit/Norito/{name}.lean"], cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", f"audit.Norito.{name}"], cwd=FORMAL, env=env, check=True)


def padding(folder):
    audit_module(folder, "FramePadding")


def verify_frame(folder, module, theorem, source, *, namespace_audit=False):
    """Run Lean and both replay checks on the Makoto-generated frame obligation."""
    mode = "scoped" if namespace_audit else "theorem"
    dependency, text = run_checker("frame_obligations", [mode], [
        encoded(dict(module=module, theorem=theorem)), source.encode(), (HERE / "core_axioms.lean.inc").read_bytes(),
    ]).split(b"\n", 1)
    folder = Path(folder).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if dependency == b"distance":
        audit_module(folder, "SliceDistance")
    elif dependency != b"plain":
        raise ValueError("unexpected frame proof dependency")
    path = folder / (module + ".lean")
    path.write_bytes(text)
    cadical = subprocess.check_output(["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(folder), MAKOTO_CORE_LRAT_DIR=str(folder), MAKOTO_CORE_CADICAL=cadical)
    subprocess.run(["lean", f"-Dsat.solver={HERE / 'core_lrat.sh'}", "-DwarningAsError=true", "-R", folder,
                    "-o", path.with_suffix(".olean"), path], cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", module], cwd=FORMAL, env=env, check=True)
    replay(folder / "problem.cnf", folder / "refutation.lrat")


def _module_check(mode, data):
    return run_checker("release/module_identity", [mode], [encoded(data)])


def closure(seeds, paths, *, artifact_roots):
    """Follow Makoto's requests for Lean import resolutions and exact source/object pairs."""
    from flow import PIN
    from norito import sha
    lib = (PIN/'.lake/build/lib/lean').resolve()
    builtin = Path(subprocess.check_output(['lean','--print-prefix'], cwd=PIN, text=True).strip())/'lib/lean'
    paths = [p.resolve() for p in paths]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
    task = dict(library=lib.as_posix(), project=PIN.resolve().as_posix(), builtins=builtin.resolve().as_posix(),
                roots=sorted({p.as_posix() for p in paths} | {p.resolve().as_posix() for p in artifact_roots}),
                seeds=[p.resolve().as_posix() for p in seeds], observations=[])

    def deps(src):
        text = subprocess.check_output(['lean','--deps',str(src)], cwd=PIN, env=env, text=True)
        result = []
        for dep in text.splitlines():
            path = Path(dep)
            if not path.is_absolute() or path.suffix != '.olean':
                raise ValueError('unexpected Lean import resolution: '+dep)
            result.append(path.resolve().as_posix())
        return result

    with tempfile.TemporaryDirectory(prefix='norito-imports-') as tmp:
        probe = Path(tmp)/'Imports.lean'
        probe.write_bytes(_module_check('probe',task))
        task['imports'] = deps(probe)
    while True:
        action = json.loads(_module_check('advance',task))
        if 'archive' in action:
            return action['archive']
        obj, src, name = action['read']
        if not Path(obj).is_file():
            raise ValueError('unbound compiled import '+obj)
        if not Path(src).is_file():
            raise ValueError('missing checked Lean text for '+name)
        task['observations'].append([obj,sha(Path(src).read_bytes()),sha(Path(obj).read_bytes()),deps(src)])


def assert_objects(expected, actual):
    _module_check('compare',[expected, actual])


@lru_cache(maxsize=None)
def recompile_support(name, source_hash, object_hash):
    """Compile each project support module from its recorded source with Lake's setup."""
    from flow import PIN
    from norito import sha
    rel = Path(*name.split('.'))
    src = (PIN/rel).with_suffix('.lean')
    if not src.is_file():
        return
    if sha(src.read_bytes()) != source_hash:
        raise ValueError('wrong project source for '+name)
    setup = (PIN/'.lake/build/ir'/rel).with_suffix('.setup.json')
    flags = ['--setup',str(setup)] if setup.is_file() else []
    with tempfile.TemporaryDirectory(prefix='norito-support-module-') as tmp:
        obj = Path(tmp)/(name+'.olean')
        env = dict(os.environ, LEAN_PATH=str(PIN/'.lake/build/lib/lean'))
        subprocess.run(['lean','-j1','-R',str(PIN),*flags,'-o',str(obj),str(src)], cwd=PIN, env=env, check=True)
        if sha(obj.read_bytes()) != object_hash:
            raise ValueError('compiled support disagrees with its Lean source: '+name)


def objects(directory, paths):
    """Check every proof object and the transitive Lean dependencies."""
    found = closure(sorted(directory.rglob('*.olean')), paths, artifact_roots=paths)
    for name, identity in found.items():
        recompile_support(name, identity['source_sha256'], identity['object_sha256'])
    return found


def check_archive(report, directory, paths):
    actual = objects(directory, paths)
    assert_objects(report.get('compiled_modules'), actual)
    return actual


def stale_archive_control(directory, paths):
    """Place a different real object beside the original checked source."""
    candidates = sorted(directory.glob('*.olean'))
    if len(candidates) < 2:
        raise ValueError('not enough archived proof modules for control')
    first, second = candidates[:2]
    baseline = closure([first], paths, artifact_roots=paths)
    with tempfile.TemporaryDirectory(prefix='norito-stale-module-') as temp:
        changed = Path(temp)
        source = first.with_suffix('.lean')
        shutil.copyfile(source, changed/source.name)
        shutil.copyfile(second, changed/first.name)
        overlay = [changed,*paths]
        observed = closure([changed/first.name], overlay, artifact_roots=overlay)
        try:
            assert_objects(baseline, observed)
        except ValueError:
            _module_check('stale', [baseline,observed,first.stem])
            return first.stem
    raise ValueError('accepted a substituted compiled proof module')


def module_identity_sources():
    """Return archive checker inputs for gates that record their verification sources."""
    package = HERE/'release/module_identity'
    return [package/'Kamotsu.toml', *sorted((package/'src').glob('*.mkt'))]


def binding_controls():
    """Observe the actual adapters and staged build for the native test driver."""
    from unittest.mock import patch

    task = (HERE / "binding_controls/cases.json").read_bytes()
    plan = json.loads(run_checker("binding_controls", ["plan"], [task]))
    with patch.object(subprocess, "run", wraps=subprocess.run) as build:
        exe = _checker.__wrapped__("windows/core_sources")
    stage = exe.parents[2]
    library = stage.parents[1] / "core_tree"
    staging = [stage.parent.name, stage.name,
               build.call_args.args[0][1:] == ["--package", stage, "build"],
               (stage / "../../core_tree").samefile(library), library != HERE / "core_tree"]
    copies = [(folder / name).read_bytes()
              for name in ("Kamotsu.toml", "src/core_tree.mkt", "src/core_tree.spec.mkt")
              for folder in (HERE / "core_tree", library)]
    refused = []
    for package, binary in plan["packages"]:
        try:
            _checker(package, binary=binary)
        except ValueError:
            refused.append(True)
        else:
            refused.append(False)
    results = []
    for mode, core, fragment in plan["cases"]:
        try:
            result = (compare_core(core, fragment) if mode == "compare" else
                      binding_digest(core, fragment, source_locations=mode == "digest"))
        except ValueError as error:
            results.append(["error", str(error)])
        else:
            results.append(["ok", result])
    observations = encoded(dict(staging=staging, refused=refused, results=results))
    print(run_checker("binding_controls", ["verify"], [task, observations, *copies]).decode(), end="")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--controls", action="store_true", required=True)
    parser.parse_args()
    binding_controls()
