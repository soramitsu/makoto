"""Check source proof refusal on disposable copies of the emitted mixing-map package."""

import shutil
import subprocess

from parallel_dispatch import changed


def check_source_controls(folder, tool, runtime_shift, env):
    controls = [("last-shift", "out[i] = b3 ^ (b3 >> 31)", "out[i] = b3 ^ (b3 >> 30)",
                 "open obligation `main::mix#s1.invariant_preserved.2`")]
    if runtime_shift:
        controls.append(("shift-bound", "    requires shift < 64\n    requires out.len()",
                         "    requires out.len()", "(shift): shift count of"))
    for label, before, after, obligation in controls:
        # Keep the package used by the observer and positive proofs intact.
        package = folder / "source-controls" / label
        shutil.copytree(folder / "pkg", package)
        source = package / "src/main.mkt"
        source.write_text(changed(source.read_text(), before, after))
        for mode, flags in (("ordinary", []), ("release", ["--release"])):
            result = subprocess.run([tool, "emit-c", *flags], cwd=package, text=True,
                                    env=env, capture_output=True)
            (package / f"{mode}.log").write_text(result.stderr)
            if (result.returncode != 1 or result.stdout or "error[K0201]" not in result.stderr
                    or obligation not in result.stderr or "error[K0208]: compilation refused" not in result.stderr):
                raise RuntimeError(f"{package} {mode}: expected an open {label} obligation and no C\n{result.stderr}")
        print(f"{folder.parent.name} {folder.name}, {label}: ordinary and release emission refused "
              f"with {obligation} and no C", flush=True)
