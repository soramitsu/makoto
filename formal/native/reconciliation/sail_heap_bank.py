"""Check the inlined mpz_getlimbn paths in the isolated entry observer.

Capture compiles a trusted local step build. Replay never executes supplied
data. The application to a concrete history assumes a normal return from
step_vector with the observed header still valid.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import sail_heap_prefix as prefix
else:
    import sail_heap_prefix as prefix

cert, transient = prefix.cert, prefix.transient
read, check = prefix.read, prefix.check
SITES = (
    (0x144c, 21, "3c58913ec404c032d4d883c407f5cc72c2341492ea793b19deadbe8ea582518b"),
    (0x18d0, 28, "87586af0979e284074a54a2cb0557a5048132558c3b6516f92e33e02461b1dd8"),
)


def validate(blob):
    offset = 0
    for _, n, expected in SITES:
        check(sha256(blob[offset:offset+4*n]).hexdigest() == expected, "different observer code")
        offset += 4*n
    check(offset == len(blob), "trailing observer code")


def qualify(run, output, lean_bin):
    blob = read(run/"bank.bin", 196, "invalid observer code")
    validate(blob)
    for i in range(8*len(blob)):
        changed = bytearray(blob)
        changed[i//8] ^= 1 << (i%8)
        try:
            validate(changed)
        except ValueError:
            continue
        raise ValueError("accepted changed observer code")
    _, _, cuts, before, after, events, pins = prefix.parse(run)
    _, _, summary = prefix.replay(before, after, events, cuts)
    guards = [events[m+2*j+1] for _, m, _, _, _ in cuts for j in range(32)]
    check(len(guards) == 3072 and all(e[0] == 4 and e[6] == 0 for e in guards),
          "unexpected observed limb count")
    ns = "HeapBankData"
    source = (f"namespace NiuePay.{ns}\n"
              f"def text : Nat := {hex(int.from_bytes(blob, 'little'))}\nend NiuePay.{ns}\n").encode()
    prints = {name: pair for name, pair in cert.PRINTS.items() if name != "HeapObserved"}
    for name in ("HeapTransient", "HeapPrefix"):
        prints[name] = prefix.PRINTS[name]
    prints[ns] = (ns, "")
    prints["HeapBank"] = ("HeapBank", "linked branch reads sizeLoad pointerLoad significant empty controls")
    sources = {name: source if name == ns else (cert.HERE/(name+".lean")).read_bytes() for name in prints}
    report = dict(sites=SITES, rejected_bits=8*len(blob), empty_headers=len(guards), captures=pins,
                  observations=summary, scope="inlined observer GMP load paths after a successful "
                  "step_vector return with the guarded nonnegative header, assuming separate output storage")
    return cert.check_sources(sources, prints, report, output, lean_bin)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="trusted local step_replay build")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--gmp", type=Path, default=transient.GMP)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    check((args.build is None) == (args.request is None), "supply both --build and --request or neither")
    if args.build is not None:
        transient.capture("bank", args.build, args.request, args.run, args.gmp)
    print(json.dumps(qualify(args.run, args.output, args.lean_bin), indent=2))
