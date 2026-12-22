"""Cross-check extracted C dispatch using Sail's integer runtime and recording handlers."""
from collections import Counter
from hashlib import sha256
import subprocess

if __package__:
    from . import regenerate_sail
    from .dispatch_source import ENTRIES, check
else:
    import regenerate_sail
    from dispatch_source import ENTRIES, check


def digest(data):
    return sha256(data).hexdigest()


def harness(model, regions, tables):
    """Keep tuple, global, lifetime, exception and dispatch definitions byte-for-byte."""
    body = [b'#include "sail.h"\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>',
            model[model.index(b"// union exception\n"):model.index(b"// union arm_acc_type\n")],
            b"sail_int zSEE;\nstatic int selected, inject;\n"]
    for rows in tables.values():
        for r in rows:
            args = ", ".join("uint64_t a"+str(i) for i in range(len(r.fields))) or "unit u"
            send = "".join(f'printf(" %" PRIu64, a{i});' for i in range(len(r.fields)))
            body.append(f'''static unit {r.target}({args}) {{
  if (selected || have_exception || mpz_cmp_ui(zSEE, {r.tag})) abort();
  selected = {r.tag};
  printf("%d", selected);
  {send}
  if (inject) {{
    zError_ReservedEncoding(current_exception, UNIT);
    have_exception = true;
  }}
  return UNIT;
}}'''.encode())
    body.extend(regions.values())
    body.append(br'''
int main(void) {
  struct zexception pending;
  sail_string site;
  current_exception = &pending;
  throw_location = &site;
  CREATE(zexception)(current_exception);
  CREATE(sail_string)(throw_location);
  CREATE(sail_int)(&zSEE);
  sail_int pc;
  CREATE(sail_int)(&pc);
  mpz_set_str(pc, "-147573952589676412929", 10);
''')
    active = [g for g, rows in tables.items() if rows]
    body.extend(f"  startup_z__Decode{g}();".encode() for g in active)
    body.append(br'''
  int entry;
  uint64_t w;
  char see[128];
  while (scanf("%d %" SCNu64 " %127s %d", &entry, &w, see, &inject) == 4) {
    if (mpz_set_str(zSEE, see, 10)) abort();
    have_exception = false;
    selected = 0;
    switch (entry) {
''')
    body.extend(f"      case {i}: if (z__Decode{isa}(pc, w) != UNIT) abort(); break;".encode()
                for i, isa in enumerate(ENTRIES))
    body.append(br'''
      default: abort();
    }
    if (!selected) {
      if (!have_exception) abort();
      if (pending.kind == Kind_zError_ConstrainedUnpredictable) printf("C");
      else if (pending.kind == Kind_zError_Undefined) printf("U");
      else abort();
      printf(" %s", site);
    } else if (have_exception != inject || (inject && pending.kind != Kind_zError_ReservedEncoding)) {
      abort();
    }
    gmp_printf(" %Zd\n", zSEE);
  }
  if (!feof(stdin)) abort();
''')
    body.extend(f"  finish_z__Decode{g}();".encode() for g in reversed(active))
    body.append(b'''  KILL(sail_int)(&pc);
  KILL(sail_int)(&zSEE);
  KILL(sail_string)(throw_location);
  KILL(zexception)(current_exception);
  return 0;
}''')
    return b"\n".join(body)+b"\n"


def masked(tests, n):
    mask = value = 0
    for offset, width, v in tests:
        mask |= ((1 << (width or n))-1) << offset
        value |= v << offset
    return mask, value


def expected(source, checked):
    tables, misses, routes = source
    physical, accepted = {}, {}
    for g, rows in tables.items():
        n = 16 if g == "T16" else 32
        physical[g] = [(*masked(r.need, n), r) for r in rows]
        accepted[g] = [r.tag for r in rows]
        check(sorted(accepted[g]) == accepted[g], "non-monotone clause order")
    routing = {k: [(*masked(t, 32), g) for t, g in v] for k, v in routes.items()}

    def matches(w, tests):
        return any((w >> i) & ((1 << k)-1) == v for i,k,v in tests)

    def pick(isa, w, see):
        g = next(t for mask, val, t in routing[isa] if w & mask == val) if isa in routing else isa
        for mask, val, row in physical[g]:
            if (w & mask == val and see < row.tag and not matches(w, row.avoid)
                    and not (row.nested and w & 24 == 24)):
                if any((w >> i) & 1 != v for i,v in row.invalid):
                    return f"C {row.location} {row.tag}", "C", row.tag
                args = "".join(f" {(w >> i) & ((1 << k)-1)}" for i,k in row.fields)
                return f"{row.tag}{args} {row.tag}", "call", row.tag
        return f"U {misses[g]} {see}", "U", g

    cases = {}
    for w in range(1 << 16):
        cases["T16", w, 0] = None
    for isa in ("A64", "A32"):
        for mask, val, _ in routing[isa]:
            for w in (val, val | (0xffffffff ^ mask)):
                cases[isa, w, -(1 << 93)] = None
                cases[isa, w, 1 << 93] = None
    for g, rows in physical.items():
        isa = g.split("_")[0]
        full = 0xffff if isa == "T16" else 0xffffffff
        for mask, value, r in rows:
            for word in (value, value | (full ^ mask)):
                cases[isa, word, r.tag-1] = None
                cases[isa, word, r.tag] = None
                cases[isa, word, -1] = None
            w = value
            for bit, required in r.invalid:
                if not mask & (1 << bit):
                    w = (w & ~(1 << bit)) | (required << bit)
            cases[isa, w, r.tag-1] = None
            for bit, _ in r.invalid:
                cases[isa, w ^ (1 << bit), r.tag-1] = None
            if r.nested:
                for low in range(32):
                    cases[isa, value | low, r.tag-1] = None
    request, response, counts, seen = [], [], Counter(), {"C": set(), "U": set(), "call": set()}
    for (isa, w, see) in cases:
        msg, kind, key = pick(isa, w, see)
        seen[kind].add(key)
        modes = (0,1) if kind == "call" else (0,)
        for inject in modes:
            request.append(f"{ENTRIES.index(isa)} {w} {see} {inject}\n")
            response.append(msg+"\n")
            counts["injected" if inject else kind] += 1
    missing = sorted(set(range(1,3940)) - seen["call"])
    return ("".join(request).encode(), "".join(response).encode(),
            dict(runs=len(request), outcomes=dict(counts), reached={k: len(v) for k,v in seen.items()},
                 missing_handlers=missing, straight_returns=len(seen["call"]-checked)))


def run(packet, work, gmp, model, src, gen):
    library = work/"lib"
    lib = regenerate_sail.stage_library(packet/"inputs/releases/sail-0.19.tbz", library)["library"]
    sources = ["sail.c"]
    check(set(sources) <= lib.keys() and
          lib["sail.c"] == "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52",
          "unexpected C runtime")
    data = harness(model, gen[4], src[0])
    (work/"dispatch.c").write_bytes(data)
    command = ["clang", "-std=gnu11", "-O0", "-I", str(gmp/"include"), "-Ilib",
               "dispatch.c", *("lib/"+n for n in sources),
               "-L", str(gmp/"lib"), "-lgmp", "-o", "probe"]
    subprocess.run(command, cwd=work, check=True)
    request, want, report = expected(src, gen[3])
    got = subprocess.check_output([work/"probe"], input=request, cwd=work)
    if got != want:
        for x,y,z in zip(request.splitlines(), want.splitlines(), got.splitlines(), strict=True):
            check(y == z, f"dispatcher {x!r} expected {y!r}, got {z!r}")
        raise ValueError("inexact response framing")
    return {**report, "harness": digest(data), "requests": digest(request), "responses": digest(got)}
