"""Device-specific inspection for the Makoto Metal tuner.

Use a pipeline archive generated on the target by archive.mm. Keep opaque
metadata opaque. A text fingerprint identifies code, not pipeline limits.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import autotune as a
else:
    import autotune as a


def runner(out):
    out.mkdir(parents=True, exist_ok=True)
    exe = out/"metal-archive"
    subprocess.run(["clang++", "-std=c++17", "-fobjc-arc", "-O2",
                    Path(__file__).with_name("archive.mm"), "-framework", "Metal",
                    "-framework", "Foundation", "-o", exe], check=True)
    return exe


def _extract(path, segment, name):
    text = subprocess.check_output(["otool", "-l", path], text=True)
    pattern = (r"^\s*sectname " + re.escape(name) + r"\s+segname " + re.escape(segment)
               + r"\s+addr (\S+)\s+size (\S+)\s+offset (\d+)")
    found = re.findall(pattern, text, re.M)
    if len(found)!=1:
        raise ValueError("need one Metal section " + name)
    addr, size, offset = (int(s,0) for s in found[0])
    if not size or offset < 1 or size > path.stat().st_size-offset:
        raise ValueError("invalid Metal section extent")
    with path.open("rb") as stream:
        stream.seek(offset)
        data = stream.read(size)
    if len(data)!=size:
        raise ValueError("incomplete Metal section")
    return addr, data


def inspect(exe, library, entry, pipeline, *, analyze=None):
    """Return a target-bound fingerprint. Optional analysis sees only the kernel body."""
    library = Path(library).resolve(strict=True)
    digest = a.digest(library)
    with tempfile.TemporaryDirectory() as t:
        folder = Path(t)
        archive, gpu, obj = (folder/n for n in ("single.bin","native.slice","compute.o"))
        info = json.loads(subprocess.check_output([exe, library, entry, archive]))
        if info.pop("entry") != entry or any(pipeline[k]!=v for k,v in info.items()):
            raise ValueError("archive and measured pipeline differ")
        archs = subprocess.check_output([*a.XR, "metal-lipo", "-archs", archive], text=True)
        targets = [s for s in archs.split() if re.fullmatch("applegpu_[a-z0-9_]+",s)]
        if len(targets) != 1:
            raise ValueError("need one native Apple GPU target")
        arch, = targets
        subprocess.run([*a.XR,"metal-lipo","-thin",arch,archive,"-output",gpu],check=True)
        obj.write_bytes(_extract(gpu,"__TEXT","__compute")[1])
        addr, code = _extract(obj,"__TEXT","__text")
        symbols = subprocess.check_output([*a.XR, "metal-nm", obj], text=True)
        found = re.findall(r"^([0-9a-fA-F]+)\s+T\s+_agc\.main$",symbols,re.M)
        if len(found)!=1 or not 0 <= (start:=int(found[0],16)-addr)<len(code):
            raise ValueError("unknown kernel layout")
        if a.digest(library)!=digest:
            raise ValueError("input changed during archive inspection")
        result = dict(library=digest, entry=entry, arch=arch, pipeline=info, main_offset=start,
                      text_bytes=len(code), text=hashlib.sha256(code).hexdigest(),
                      main=hashlib.sha256(code[start:]).hexdigest())
        if analyze is not None:
            result["analysis"] = analyze(code[start:],arch)
        return result
