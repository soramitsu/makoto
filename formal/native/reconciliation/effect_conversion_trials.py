"""Probe the pinned LP64 conversion functions at all signed interval endpoints."""
import argparse
import json
from pathlib import Path

import effect_a32_runtime as runtime
import effect_ranges as ranges
from open_operands import check, dims, read
from operand_proofs import digest, serialized

REPORT = "2f991bef7bbd0cdb18f9ac256444053d7c47d4ddd1a2adb3273018b7bc953c51"
CONVERT = b"""mach_int CONVERT_OF(mach_int, sail_int)(const sail_int op)
{
  return mpz_get_si(op);
}

void CONVERT_OF(sail_int, mach_int)(sail_int *rop, const mach_int op)
{
  mpz_set_si(*rop, op);
}"""
DRIVER = br"""#include "sail.h"
#include <limits.h>
#include <inttypes.h>
#include <stdio.h>

_Static_assert(LONG_MIN == INT64_MIN && LONG_MAX == INT64_MAX, "signed long range");
_Static_assert(sizeof(mach_int) == 8 && CHAR_BIT == 8, "machine word");
int main(void) {
  sail_int source, result;
  mpz_inits(source, result, NULL);
  char buf[100];
  while (fgets(buf, sizeof(buf), stdin)) {
    if (mpz_set_str(source, buf, 10)) return 2;
    int64_t n = CONVERT_OF(mach_int, sail_int)(source);
    CONVERT_OF(sail_int, mach_int)(&result, n);
    int equal = mpz_cmp(source, result) == 0;
    if (equal != (mpz_fits_slong_p(source) != 0)) return 3;
    if (equal) printf("ok %" PRId64 "\n", n);
    else puts("outside");
  }
  mpz_clears(source, result, NULL);
  return ferror(stdin) || ferror(stdout);
}
"""


def trials(patterns):
    def bounds(row):
        op,a,b = row
        return ranges.leaf(a,b) if op=="leaf" else ranges.combine(op,bounds(a),bounds(b))

    ends = {x for r in map(bounds,patterns) for x in (r.lo,r.hi)}
    def fits(n):
        return -(1<<63)<=n<(1<<63)
    check(all(map(fits,ends)),"endpoint outside signed range")
    selected = ends | {s*(1<<k) for k in range(65) for s in (-1,1)}
    inputs = sorted({n+i for n in selected for i in (-1,0,1)})
    raw = "".join(f"{n}\n" for n in inputs).encode()
    answers = "".join(f"ok {n}\n" if fits(n) else "outside\n" for n in inputs).encode()
    return raw,answers,len(ends),sum(map(fits,inputs)),sum(not fits(x) for x in inputs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","ranges","object","gmp"):
        p.add_argument("--"+k,type=Path,required=k in ("packet","ranges"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive",type=Path)
    group.add_argument("--out",type=Path)
    a = p.parse_args()
    _,rows = dims.pinned(a.ranges,ranges.REPORT)
    library,_ = runtime.runtime(a.packet)
    check(library["sail.c"].count(CONVERT)==1 and
          b"typedef int64_t mach_int;" in library["sail.h"] and
          b"typedef mpz_t sail_int;" in library["sail.h"],"conversion bodies")
    raw,answers,endpoints,normal,outside = trials(json.loads(rows["patterns.json"]))
    if a.out:
        check(a.object and a.gmp,"supply --object and --gmp")
        got,exe = runtime.run(library,a.object,a.gmp.resolve(),a.clang.resolve(),DRIVER,raw,False)
        check(got==answers,"native conversion mismatch")
    else:
        exe = json.loads(read(a.archive/"report.json",1<<16,REPORT))["exe"]
    files = {"trial.c":DRIVER,"inputs.txt":raw,"results.txt":answers}
    info = dict(parent=ranges.REPORT,library=runtime.BASE,arm=runtime.native.OBJECT,exe=exe,
                endpoints=endpoints,normal=normal,outside=outside,
                files={k:digest(v) for k,v in files.items()})
    files["report.json"] = serialized(info)
    identity = digest(files["report.json"])
    print("LP64",identity,endpoints,"endpoints",normal,"round trips",outside,"outside")
    check(identity==REPORT,"different conversion report")
    if a.out:
        a.out.mkdir(exist_ok=False)
        for name,content in files.items():
            (a.out/name).write_bytes(content)
    else:
        check({p.name for p in a.archive.iterdir()}==files.keys(),"different members")
        for name,content in files.items():
            check(read(a.archive/name,1<<20)==content,"different "+name)


if __name__=="__main__":
    main()
