#!/usr/bin/env python3
"""Rebuild the grouped study with local Clang and Rust, without running it.

Check both archived links against the same fresh link. Bind the original
emitted C, optimization, Rust drivers, object code, named sections, loader
fixups and actual call site. UUIDs and code directories may be different.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import qualify_collected as studies, path_evidence
else:
    import qualify_collected as studies
    import path_evidence

require, blocked, verify = studies.require, studies.blocked, studies.verify


def rebuild(evidence, kind):
    require(kind in ("chain", "slices"), "unknown link")
    archive = evidence/"niuepay-vector"/kind
    source = blocked.kernel(evidence)
    expected = blocked.matched.inputs(kind, blocked.BUILD)
    with TemporaryDirectory(prefix="grouped-rebuild-") as scratch:
        folder = Path(scratch)/kind
        folder.mkdir()
        for name, digest in expected.items():
            if name == "kernel.o":
                continue
            data = source if name == "kernel.c" else path_evidence.read_regular(
                archive/name, 0x80000, "invalid driver")
            require(sha256(data).hexdigest() == digest, "wrong input "+name)
            (folder/name).write_bytes(data)
        compiler, linker = verify.compile_commands(True)
        subprocess.run(compiler, check=True, cwd=folder)
        require(sha256((folder/"kernel.o").read_bytes()).hexdigest() == expected["kernel.o"],
                "changed Mach object")
        subprocess.run(linker, check=True, cwd=folder)
        rebuilt = blocked.matched.image(folder, blocked.BUILD)
        reports = []
        for index, suffix in enumerate(("", "-rebuild")):
            image = evidence/("niuepay-vector"+suffix)/kind/"measure"
            result = verify.compare_images(image, folder/"measure")
            require(result["image_sha256"] == studies.IMAGES[index][kind] and
                    result["rebuild_sha256"] == rebuilt and
                    result["function_sha256"] == blocked.BUILD.batch[kind], "unbound rebuild")
            reports.append(result)
    return dict(images=reports, compiler=compiler, linker=linker, inputs=expected)


def audit(evidence):
    versions = {exe: subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
                for exe in ("clang", "rustc")}
    return dict(versions=versions, chain=rebuild(evidence, "chain"), slices=rebuild(evidence, "slices"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    print(json.dumps(audit(parser.parse_args().evidence), indent=2))
