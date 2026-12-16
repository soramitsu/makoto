"""Negative controls for the NiuePay archive inventory and linked image comparison.

Only disposable copies are edited. Neither the driver nor the images run here.
"""

import argparse
import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import verify
else:
    import verify


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if reason not in str(exc):
            raise
        return
    raise ValueError(f"archive control did not reject {reason}")


def write_manifest(path, info):
    path.write_bytes((json.dumps(info, sort_keys=True, indent=2) + "\n").encode())


def inventory_controls(root, tools, info):
    path = root / "manifest.json"
    original = path.read_bytes()
    count = 0

    def invalid(reason, omit=None, **changes):
        nonlocal count
        changed = {**info, **changes}
        if omit is not None:
            del changed[omit]
        write_manifest(path, changed)
        reject(reason, verify.inputs, root, tools)
        count += 1
        path.write_bytes(original)

    def reindex(reason):
        files = verify.inventory(root)
        del files["manifest.json"]
        invalid(reason, files=files)

    path.write_bytes(original[:-2])
    reject("Expecting", verify.inputs, root, tools)
    path.write_bytes(original + b"\n")
    reject("noncanonical", verify.inputs, root, tools)
    path.write_bytes(original)
    count += 2
    invalid("manifest", additional=True)
    invalid("manifest", omit="platform")
    invalid("tool pair", tools={**info["tools"], "kamotsu": "0" * 64})
    invalid("compiler flags", commands=[info["commands"][0] + ["-O0"], *info["commands"][1:]])
    invalid("archive", files={k: v for k, v in info["files"].items() if k != "kernel.o"})

    for name in verify.DRIVERS:
        driver = root / name
        data = driver.read_bytes()
        driver.write_bytes(data + b"\n")
        reindex("driver changed")
        driver.write_bytes(data)

    stray = root / "additional.rs"
    stray.write_bytes(b"")
    reject("archive", verify.inputs, root, tools)
    count += 1
    reindex("package layout")
    stray.unlink()
    stray.symlink_to("main.rs")
    reject("symlink", verify.inputs, root, tools)
    count += 1
    stray.unlink()

    obj = root / "kernel.o"
    saved = obj.read_bytes()
    obj.unlink()
    reindex("package layout")
    obj.write_bytes(saved)

    evidence = next(root / k for k in info["files"] if ".evidence/" in k)
    nested = evidence.parent / "nested"
    nested.mkdir()
    for moved in (evidence.with_name("z" * 64), nested / evidence.name):
        evidence.rename(moved)
        reindex("package layout")
        moved.rename(evidence)
    nested.rmdir()
    return count


def image_controls(root, original, tools, info):
    image = root / "measure"
    baseline = verify.compare_images(image, original)
    if not baseline["whole_file_identical"]:
        raise ValueError("image copy differs")
    layout = verify.arm.Image(image)
    manifest = root / "manifest.json"

    def offset(key):
        return layout.text.offset + int(baseline[key], 16) - layout.text.addr

    def symbol_offset(name):
        # Change the name in the linker's string table outside the sections.
        start = max(s.offset + s.size for s in layout.sections if s.backed)
        # The Rust symbol's compiler-specific prefix varies. Its suffix is
        # what identifies the wrapper, so edit the last character of the name.
        return layout.data.index(name.encode() + b"\0", start) + len(name) - 1

    wrapper = next(n for n in layout._symbols if n.endswith("_4main6corpus3ffi12record_batch"))
    controls = [
        (0, "expected a linked arm64"),
        (offset("entry"), "changed section __text"),
        (layout._section("__TEXT", "__const").offset, "changed section __const"),
        (symbol_offset(verify.arm.SYMBOL), "missing or ambiguous symbol"),
        (symbol_offset(wrapper), "missing Rust batch wrapper"),
        (offset("wrapper_call"), "changed section __text"),
    ]
    for pos, reason in controls:
        altered = bytearray(layout.data)
        altered[pos] ^= 1
        image.write_bytes(altered)
        # A consistent manifest alone cannot establish the machine code.
        files = {**info["files"], "measure": verify.digest(altered)}
        write_manifest(manifest, {**info, "files": files})
        verify.inputs(root, tools)
        reject(reason, verify.compare_images, image, original)
        # Check the call constraint even when both text sections agree.
        if pos == offset("wrapper_call"):
            reject("direct wrapper call", verify.compare_images, image, image)
    return len(controls) + 1


def check(root: Path, tools: Path):
    info = verify.inputs(root, tools)
    with TemporaryDirectory(prefix="batch-archive-") as tmp:
        copy = Path(tmp) / "archive"
        shutil.copytree(root, copy, symlinks=True, copy_function=shutil.copyfile)
        verify.inputs(copy, tools)
        inventory = inventory_controls(copy, tools, info)
        verify.inputs(copy, tools)
        images = image_controls(copy, root / "measure", tools, info)
    return {"archive_mutations": inventory, "image_mutations": images}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--tools", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.tools), sort_keys=True))
