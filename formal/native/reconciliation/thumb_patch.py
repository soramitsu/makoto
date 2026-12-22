"""Keep the wrapper fix and restore the three remaining dynamic Thumb width uses."""
import difflib
from hashlib import sha256
import re

from decode_syntax import require
from top_correction import DERIVED

PC = "zNextInstrAddr"
A64 = "zAArch64_ExceptionClass"
A32 = "zAArch32_ExceptionClass"
EDITS = {
    PC: ("      CONVERT_OF(sail_int, mach_int)(&zghz3262525, INT64_C(4));",
         """      if (z__ThisInstrEnc == z__T16) {
        CONVERT_OF(sail_int, mach_int)(&zghz3262525, INT64_C(2));
      } else {
        CONVERT_OF(sail_int, mach_int)(&zghz3262525, INT64_C(4));
      }"""),
    A64: ("zgaz33275 = (INT64_C(32) == INT64_C(32));",
          "zgaz33275 = (z__ThisInstrEnc != z__T16);"),
    A32: ("zgaz35476 = (INT64_C(32) == INT64_C(32));",
          "zgaz35476 = (z__ThisInstrEnc != z__T16);"),
}


def digest(data):
    return sha256(data).hexdigest()


def body(code, name):
    head = b"\nvoid " + name.encode("ascii") + b"("
    found = []
    start = code.find(head)
    while start >= 0:
        stop = code.index(b"\n", start+1)
        if code[stop:stop+3] == b"\n{\n":
            found.append(start+1)
        start = code.find(head, start+1)
    require(len(found)==1, "unexpected C definition count "+name)
    start, = found
    return start, code[start:code.index(b"\n}\n", start)+3].decode("ascii")


def repair(model):
    require(digest(model)==DERIVED, "expected the two-edit wrapper derivative")
    chunks = []
    spans = {}
    for name,(old,new) in EDITS.items():
        start, before = body(model, name)
        require(before.count(old)==1 and new not in before, "bad width anchor "+name)
        after = before.replace(old,new)
        require(after.replace(new,old)==before, "failed round trip "+name)
        spans[name] = {"original":digest(before.encode()),"edited":digest(after.encode())}
        chunks.append((start,before,after))
    pieces = []
    patch = ["--- a/armv9.c\n","+++ b/armv9.c\n"]
    end = offset = 0
    for start,before,after in sorted(chunks):
        require(end<=start, "overlapping width edits")
        pieces += [memoryview(model)[end:start],after.encode()]
        end = start+len(before)
        line = model.count(b"\n",0,start)
        diff = "".join(list(difflib.unified_diff(before.splitlines(True),
                                                  after.splitlines(True)))[2:])
        patch.append(re.sub(r"^@@ -(\d+),(\d+) \+(\d+),(\d+) @@",
                            lambda m:f"@@ -{line+int(m[1])},{m[2]} +{line+offset+int(m[3])},{m[4]} @@",
                            diff,flags=re.M))
        offset += after.count("\n")-before.count("\n")
    pieces.append(memoryview(model)[end:])
    return b"".join(pieces),"".join(patch),spans

