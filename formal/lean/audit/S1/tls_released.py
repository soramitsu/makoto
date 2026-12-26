"""Check every original rules-2 question for the Windows TLS example.

These are direct proofs of the caller's arithmetic and contract obligations.
The operations themselves and their trusted contracts remain external.
"""
import argparse
from pathlib import Path
import re
import textwrap

import real_goals as real
import released_claims as released

HERE = Path(__file__).resolve().parent

# Ordinals count the four credential postconditions and the two bounds
# (lower, upper) at each range projection. Point reads have one bound.
SITES = {
    "credential_size": {"postcondition": (2, 10, 11), "overflow": (6,)},
    "credential": {"postcondition": (4,)},
    "upgrade": {
        "postcondition": (4, 9, 31, 38, 52),
        "overflow": (35, 45, 47, 49),
        "range": (36, 46, 48, 50),
    },
    "serve": {
        "postcondition": (4, 19, 80, 81, 91, 106, 115, 126, 127),
        "overflow": (49, 51, 55, 57, 59, 92, 107),
        "range": (50, 52, 56, 58, 60, 93, 108),
        "assert": (65,),
    },
    "main": {
        "bounds": (24, 28, 34, 40, 46, 52, 56, 60, 65, 70, 75, 93, 126),
        "overflow": (58, 59, 62, 63, 64, 67, 68, 69, 72, 73, 74, 77, 78, 79, 87, 95, 142, 155),
        "range": (96, 143, 156),
    },
}


def inventory():
    for fn, groups in SITES.items():
        for site, kind in sorted((site, key) for key, sites in groups.items() for site in sites):
            count = 4 if (fn, kind) == ("credential_size", "postcondition") else 1
            if kind == "range":
                count, kind = 2, "bounds"
            for ordinal in range(1, count + 1):
                yield f"main::{fn}#s{site}.{kind}.{ordinal}"
    for example in range(1, 11):
        for ordinal in (1, 2):
            yield f"main::@example{example}#d.example.{ordinal}"


def size(site):
    if site == 2:
        return "have absent := of_decide_eq_true (h3.symm.trans h4)\nomega"
    if site == 6:
        return "exact positiveWord (comparison h5 h6) h1"
    decision = "have path := sizeGuard h5 h7 h8 h10 h11 h12 h13\n"
    if site == 10:
        return (decision + "have present := comparison h3 h4\n"
                "have rejected := mt path.mpr (by rw [h14]; decide)\nomega")
    return decision + "have valid := path.mp h14\nomega"


def guard(start, stop=None):
    """False continuation of a short-circuit test, in hypothesis order."""
    facts = " ".join(f"h{i}" for i in range(start, start + 5))
    return f"bothFalse {facts} {stop or 'h' + str(start + 5)}"


def credential_slice(item, cast, site, ordinal, last):
    """Recover each guarded credential length and the corresponding output slot."""
    branch, first = (38, 17) if item == "upgrade" else (72, 41)
    slot = {
        "upgrade": {35: 0, 45: 0, 47: 1, 49: 2},
        "serve": {49: 1, 51: 2, 55: 0, 57: 1, 59: 2},
    }[item][cast]
    n = first + 8*slot
    if site == cast:
        nonnegative = (f"(comparison h{branch} inner.1)", "inner.2", "outer.2")[slot]
        return (f"have outer := {guard(branch + 8)}\n"
                f"have inner := {guard(branch + 2, 'outer.1')}\n"
                f"exact word {nonnegative} h{n+4}")
    if ordinal == 1:
        return f"exact h{last}.1"
    return f"exact credentialLimit h{n} h{n+1} h{n+2} h{n+3} h{last-1} h{last}.1"


def server_status():
    """The rejected size path, then both server modes under the good path."""
    return """rw [h151]
rcases h85 with bad | good
· rw [h149 bad, h91 bad]
  decide
· rw [h150 good, h147 good]
  rcases h94 good with first | second
  · rw [h145 good first, h114 good first, h113 good first]
    exact status (h112 good first)
  · rw [h146 good second, h143 good second, h142 good second]
    exact status (h141 good second)"""


def guarded_slice(item, site, ordinal):
    # Cast site, comparison, size and length facts, returned array,
    # cast rule. In main the command-line size check has a preceding test.
    layout = {
        "serve": [(92, 170, 157, 160, 166, "positiveWord"), (107, 202, 189, 192, 198, "positiveWord")],
        "main": [(95, 55, 6, 33, 39, None), (142, 252, 239, 242, 248, "oneWord"),
                 (155, 282, 269, 272, 278, "word")],
    }
    for at, start, size, length, returned, rule in layout[item]:
        if site not in (at, at + 1):
            continue
        path = f"have good := {guard(start + 2)}\n"
        if site == at:
            if rule is None:
                return path + f"have cmd := {guard(51, 'good.1')}\nexact oneWord cmd.2 h42"
            return path + f"exact {rule} (comparison h{start} good.1) h{start-1}"
        bound = 190 if rule is None else start + 9
        if ordinal == 1:
            return f"exact h{bound}.1"
        return (path + f"rw [h{bound-1}, h{returned}, h{length}, h{size}.1]\n"
                "exact Int.le_of_not_gt good.2")
    raise ValueError(f"unknown slice at {item} s{site}")


def arithmetic(site):
    """Chase the five byte loads through the decimal weights and running totals."""
    body = []
    previous = None
    for k, (cast, h, weight) in enumerate(((58, 118, 10000), (62, 127, 1000),
                                           (67, 138, 100), (72, 149, 10), (77, 160, 1))):
        value = f"byte h{h}"
        if site == cast:
            return "\n".join([*body, f"exact ({value}).fits (by decide)"])
        value = f"({value}).moved h{h+1}"
        if weight > 1:
            product = f"({value}).scaled {weight}"
            if site == cast + 1:
                return "\n".join([*body, f"exact ({product}).fits (by decide)"])
            value = f"({product}).moved h{h+3}"
        if previous is not None:
            total = f"{previous}.plus ({value})"
            if site == cast + (2 if weight > 1 else 1):
                return "\n".join([*body, f"exact ({total}).fits (by decide)"])
            value = f"({total}).moved h{h+(5 if weight > 1 else 3)}"
        previous = f"sum{k}"
        body.append(f"have {previous} := {value}")
    real.require(site == 79, "unknown arithmetic site")
    return "\n".join([*body, f"exact {previous}.adjust (by decide)"])


def tactics(item, site, ordinal, last):
    if item == "credential_size":
        return size(site)
    if item == "credential":
        return "rw [h22, ← h15]\nexact credential h18 h19 h20 h21"
    if item == "upgrade" and site in (4, 9, 38, 52):
        return f"rw [h{last}]\nexact status h{last-1}"
    if item == "upgrade" and site == 31:
        return "decide"
    if item in ("upgrade", "serve"):
        for cast in ((35, 45, 47, 49) if item == "upgrade" else (49, 51, 55, 57, 59)):
            if site in (cast, cast + 1):
                return credential_slice(item, cast, site, ordinal, last)
    if item == "serve":
        if site == 65:
            return server_status()
        if site in (92, 93, 107, 108):
            return guarded_slice(item, site, ordinal)
        return "decide"
    real.require(item == "main", "unexpected TLS function")
    if site in (24, 28, 34, 40, 46, 56, 60, 65, 70, 75):
        return "rw [h15,h9,h2.1]\ndecide"
    if site in (52, 93):
        return "rw [h27,h21,h4.1]\ndecide"
    if site == 126:
        return "rw [h221,h215,h212.1]\ndecide"
    if site < 80:
        return arithmetic(site)
    if site == 87:
        return f"have good := {guard(169)}\nexact port (comparison h167 good.1) good.2"
    return guarded_slice(item, site, ordinal)


def statement(row):
    fid, key = row["id"].split("#")
    fn = fid.removeprefix("main::")
    name = fn.removeprefix("@") + "_" + key.replace(".", "_")
    claim = row["raw"]
    location, _, question = key.split(".")
    if location == "d":
        body = "decide"
        if question == "1" and fn in ("@example5", "@example6"):
            body = "exact ⟨singleton,empty,by decide,empty,rfl⟩"
        if question == "1" and fn in ("@example7", "@example8"):
            body = "exact ⟨by decide,by decide,singleton,by decide⟩"
    else:
        variables = re.findall(r"\((\w+) : ", claim.splitlines()[0])
        hypotheses = re.findall(r"^  \((h\d+) : ", claim, re.MULTILINE)
        proof = tactics(fn, int(location[1:]), int(question), len(hypotheses))
        body = "intro " + " ".join(variables + hypotheses) + "\n" + proof
    return name, f"theorem {name} :\n{claim} := by\n" + textwrap.indent(body, "  ") + "\n"


def statements(rows):
    header = ("import MakotoPkg.Defs\nimport TlsPaths\n\nnamespace Makoto.S1.TlsPaths\n"
              "set_option autoImplicit false\nset_option maxHeartbeats 3000000\n"
              "set_option maxRecDepth 4096\n")
    declarations = [statement(row) for row in rows]
    text = [header, *(text for _, text in declarations), "end Makoto.S1.TlsPaths\n"]
    return "\n".join(text), [name for name, _ in declarations]

def check(args):
    data = released.packet(args, "tls")
    prelude = released.package.sources()["Makoto.Prelude"]
    rows = released.bind("tls", data, prelude)
    ids = list(inventory())
    real.require([row["id"] for row in rows] == ids, "wrong ordered TLS inventory")
    for row in rows:
        item, key = row["id"].split("#")
        kind = "example" if item.startswith("main::@example") else "function"
        real.require((row["item"], row["class"], row["kind"]) == (item, key.split(".")[1], kind),
                     "wrong TLS goal metadata")
    refused = released.controls("tls", data, prelude, ids)
    source = HERE / "TlsPaths.lean"
    modules = {"TlsPaths": source.read_text(encoding="utf-8")}
    targets = ["bothFalse", "sizeGuard", "credential", "word", "credentialLimit", "status",
               "Limited.scaled", "Limited.plus", "Limited.adjust", "port"]
    # Bound the size of each generated module, including the long main paths.
    roots = []
    for offset in range(0, len(rows), 16):
        name = f"TlsReleased{offset // 16 + 1}"
        roots.append(name)
        modules[name], names = statements(rows[offset:offset+16])
        targets.extend(names)
    real.require(len(set(targets)) == len(targets), "duplicate TLS proof name")
    released.replay(args.work.resolve() / "proof", args.checked, modules,
                    ["Makoto.S1.TlsPaths." + name for name in targets], roots, data[2]["definitions"])
    real.require(data == released.packet(args, "tls") and
                 modules["TlsPaths"] == source.read_text(encoding="utf-8"), "TLS inputs changed")
    print(f"TLS proved {len(rows)} released statements, including 86 from credential, upgrade, serve and main.")
    print(f"Matched release base {data[3]['base']}. Refused {refused} mutations.")
    return ids


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows release Core inputs")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archive directory")
    parser.add_argument("--provider", type=Path, required=True, help="Windows provider archive directory")
    parser.add_argument("--checked", type=Path, required=True, help="checked data_package.py proof directory")
    args = parser.parse_args()
    released.produce(args, ["tls"])
    check(args)


if __name__ == "__main__":
    main()
