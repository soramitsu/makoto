"""Recheck actual AArch64 branch-word mutations against the image's unchanged rank witness."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from call_graph_goals import HERE, Image, generate, linkage, require, words


def check(image_path):
    image = Image(image_path)
    original = generate(image)
    imports, probes = linkage(image)
    cases = []
    for start in image.starts:
        body = words(image._function_bytes(start))
        for index, original_word in enumerate(body):
            pc = start + 4 * index
            if original_word >> 26 != 0x25 or index == 0 or index + 1 == len(body):
                continue
            def direct(dst):
                return 0x94000000 | ((dst - pc) // 4 % 2**26)
            for label, replacement in (
                ("recursiveCall", direct(start)),
                ("calleeInterior", direct(start+4)),
                ("unknownStub", direct(min(imports)+4)),
                ("indirectJump", 0xd61f0200),
                ("unboundProbe", 0xd63f0200),
            ):
                cases.append((label, start, len(body), pc, original_word, replacement))
            break
        if cases:
            break
    require(cases, "no linked call mutation sites")
    probe = min(probes)
    start = max(p for p in image.starts if p <= probe)
    body = words(image._function_bytes(start))
    # Redirect a conditional branch to the BLR in the middle of the import
    # load sequence. Its hardware target register is not authenticated there.
    for i, w in enumerate(body):
        if w & 0xff000010 == 0x54000000:
            pc = start + 4*i
            cases.append(("intoProbe", start, len(body), pc, w,
                          (w & ~(0x7ffff<<5)) | (((probe-pc)//4 % 2**19)<<5)))
            break
    require(len(cases)==6,"missing branch into probe mutation")
    source = ["import Std", original["definitions"]]
    for label, start, count, pc, ok, bad in cases:
        prefix = f"m_call.sf_word m_call.sf_rank m_call.sf_import m_call.sf_protected m_call.sf_probe {start} {start+4*count} {pc}"
        source.append(f"theorem {label} : {prefix} {ok} = true ∧ {prefix} {bad} = false := by decide +kernel")
    # Change the imported slot while preserving legal ADRP/LDR opcodes.
    from flow import bound_pointer
    words3=words(image.read(probe-8,12))
    adrp,ldr=words3[:2]
    slot=bound_pointer(probe-8,adrp,ldr)
    source.append(f"theorem invalidSlot : m_call.sf_link {probe-8} {adrp} {ldr} {slot} = true ∧ "
                  f"m_call.sf_link {probe-8} {adrp} {ldr^(1<<10)} {slot} = false := by decide +kernel")
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        lean=folder/"CallGraphMutations.lean"
        lean.write_text("\n\n".join(source)+"\n")
        env=dict(os.environ,LEAN_PATH=str(folder))
        subprocess.run(["lean","-DwarningAsError=true","-R",folder,"-o",lean.with_suffix(".olean"),lean],
                       env=env,cwd=HERE.parents[1]/"lean",check=True)
        subprocess.run(["leanchecker","CallGraphMutations"],env=env,cwd=HERE.parents[1]/"lean",check=True)
    return [x[0] for x in cases] + ["invalidSlot"]


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",type=Path)
    print("Rejected " + ", ".join(check(parser.parse_args().image)))
