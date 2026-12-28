"""Check the proof-obligation ledger and render docs/assurance-ledger.md.

Every cited declaration must exist in its file, every dependency must name an
entry and every status must carry the fields that justify it. This says that
the ledger refers to real items. It does not check a proof.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STATUS = {
    "proved": "Proved for all inputs in the stated model",
    "conditional": "Proved under premises that are still open",
    "refuted": "Shown false or unsatisfiable, with a replacement named",
    "tested": "Checked on finitely many executions",
    "trusted": "Assumed",
    "open": "No proof or complete check yet",
    "external": "Needs hardware, objects, software or people outside this checkout",
}
FIELDS = {"id", "area", "title", "status", "proof", "source", "depends", "assumes", "remaining",
          "evidence", "run", "guide", "controls"}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def declaration(cite):
    path, _, name = cite.partition("::")
    file = ROOT/path
    check(file.is_file(), "missing file "+path)
    if name:
        text = file.read_text(encoding="utf-8")
        check(re.search(rf"^ *(?:private |noncomputable |pub(?:\([a-z]+\))? )*(?:theorem|def|structure|inductive|fn|const|struct|class) {re.escape(name)}\b",
                        text, re.M), "missing declaration "+cite)
    return path, name


def validate(data):
    items = data["entry"]
    ids = [x["id"] for x in items]
    check(len(ids) == len(set(ids)), "repeated ledger id")
    for x in items:
        check(set(x) <= FIELDS and x["status"] in STATUS, "invalid entry "+x["id"])
        for cite in x.get("proof", []) + x.get("source", []) + x.get("guide", []):
            declaration(cite)
        for d in x.get("depends", []):
            check(d in ids and d != x["id"], f"unknown dependency {d} of {x['id']}")
        s = x["status"]
        check(s not in ("proved", "conditional", "refuted") or x.get("proof"), x["id"]+" cites no proof")
        check(s != "conditional" or x.get("assumes"), x["id"]+" names no premise")
        check(s not in ("open", "conditional", "external", "tested") or x.get("remaining"), x["id"]+" names no remaining work")
        check(s not in ("proved", "conditional", "refuted", "tested") or ((x.get("run") or x.get("guide")) and x.get("controls")),
              x["id"]+" lacks a command or a negative control")
    state = {}

    def visit(i):
        check(state.get(i) != 1, "circular dependency at "+i)
        if i not in state:
            state[i] = 1
            for d in items[ids.index(i)].get("depends", []):
                visit(d)
            state[i] = 2
    for i in ids:
        visit(i)
    return items


def render(data):
    items = validate(data)
    out = ["# Proof-obligation ledger", "",
           "<!-- Generated from formal/ledger/ledger.toml by formal/ledger/ledger.py. -->", "",
           data["about"].strip(), "", "| Status | Meaning | Entries |", "| --- | --- | ---: |"]
    counts = Counter(x["status"] for x in items)
    out += [f"| {k} | {v} | {counts[k]} |" for k, v in STATUS.items()]
    for area in dict.fromkeys(x["area"] for x in items):
        out += ["", "## "+area]
        for x in (x for x in items if x["area"] == area):
            out += ["", f"### {x['id']} {x['title']}", "", f"**Status:** {x['status']}"]
            links = lambda cites: ", ".join(f"[{(n or Path(p).name)}](../{p})" for p, n in map(declaration, cites))
            for key, label in (("proof", "Proof"), ("source", "Source")):
                if x.get(key):
                    out += ["", f"**{label}:** {links(x[key])}"]
            if x.get("depends"):
                out += ["", "**Depends on:** "+", ".join(x["depends"])]
            for key, label in (("assumes", "Assumes"), ("remaining", "Remaining"), ("evidence", "Evidence"),
                               ("controls", "Negative controls")):
                if x.get(key):
                    out += ["", f"**{label}:** {x[key].strip()}"]
            if x.get("guide"):
                out += ["", f"**Reproduce:** {links(x['guide'])}"]
            if x.get("run"):
                out += ["", "```sh", x["run"].strip(), "```"]
    return "\n".join(out)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    data = tomllib.loads((HERE/"ledger.toml").read_text(encoding="utf-8"))
    text = render(data)
    target = ROOT/"docs/assurance-ledger.md"
    if a.write:
        target.write_text(text, encoding="utf-8")
    check(target.read_text(encoding="utf-8") == text, "docs/assurance-ledger.md is out of date")
    print("Checked", len(data["entry"]), "ledger entries.", dict(Counter(x["status"] for x in data["entry"])))


if __name__ == "__main__":
    main()
