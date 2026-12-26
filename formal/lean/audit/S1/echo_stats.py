"""Check the ordered counter invariant and replay all 21 released echo Stats obligations."""
import argparse
from pathlib import Path
import re
import textwrap

import real_goals as real
import released_claims as released


GROUPS = {
    "echo::empty_stats": ("s1.refinement.1", "s2.refinement.1", "s2.postcondition.1"),
    "echo::record": ("s1.overflow.1", "s5.overflow.1", "s9.overflow.1", "s13.overflow.1",
                     "s21.refinement.1", "s22.refinement.1", "s23.refinement.1",
                     "s23.postcondition.1", "s23.postcondition.2", "s23.postcondition.3"),
    "echo::records_keep_sent_below_received": tuple(
        f"s{i}.{'refinement' if i % 2 == 0 else 'assert'}.1" for i in range(2, 10)),
}


def tactics(item, site):
    """Use the guarded definitions, without assuming the refinement at either update."""
    if item == "echo::empty_stats":
        return "subst_vars\nsimp"
    if item != "echo::record":
        # The caller's obligations rely on the postconditions supplied at its calls.
        return "subst_vars\nsimp_all <;> omega"
    if site in ("s1.overflow.1", "s9.overflow.1"):
        return "omega"
    if site in ("s5.overflow.1", "s13.overflow.1"):
        code, guard = (9, 10) if site.startswith("s5.") else (25, 26)
        return f"rw [h{code}] at h{guard}\nhave guarded := of_decide_eq_true h{guard}\nomega"
    received = "have r := satJoin h5 h7 h9 h11 h13 h15 h17 h18 h19\n"
    sent = ("have candidate := satJoin h21 h23 h25 h27 h29 h31 h33 h34 h35\n"
            "have s := capJoin h37 h39 h41 h43 h44 h45\n")
    if site == "s21.refinement.1":
        return received + "rw [h47]\nchange x0_st.f_sent ≤ x0_r\nrw [r]\nsplit <;> omega"
    if site == "s23.postcondition.1":
        return received + "rw [h49, h47]\nexact r"
    if site == "s23.postcondition.3":
        return (sent + "rw [h49, h47]\nchange x0_s = _\n"
                "rw [s, candidate]\nexact capSat h20.2")
    return ("have s := capJoin h37 h39 h41 h43 h44 h45\n"
            "rw [h49, h47]\nchange x0_s ≤ x0_r\nrw [s]\nsplit <;> omega")


def theorem_name(row):
    item, site = row["id"].split("#")
    return item.split("::")[1] + "_" + site.replace(".", "_")


def statements(rows):
    text = ["import MakotoPkg.Defs\nimport StatsJoins\n\nnamespace Makoto.S1.StatsProof\n"
            "set_option autoImplicit false\nset_option maxHeartbeats 2000000\n"]
    for row in rows:
        item, site = row["id"].split("#")
        name = theorem_name(row)
        claim = row["raw"]
        names = re.findall(r"\((\w+) : ", claim.splitlines()[0])
        names.extend(re.findall(r"^  \((h\d+) : ", claim, re.MULTILINE))
        body = "intro " + " ".join(names) + "\n" + tactics(item, site)
        text.append(f"theorem {name} :\n{claim} := by\n" + textwrap.indent(body, "  ") + "\n")
    text.append("end Makoto.S1.StatsProof\n")
    return "\n".join(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows release Core inputs")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archive directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    args = parser.parse_args()
    released.produce(args, ["echo"])
    check(args)


def check(args):
    data = released.packet(args, "echo")
    prelude = released.package.sources()["Makoto.Prelude"]
    all_rows = released.bind("echo", data, prelude)
    rows = [g for g in all_rows if g["item"] in GROUPS]
    ids = [item + "#" + site for item, sites in GROUPS.items() for site in sites]
    real.require([g["id"] for g in rows] == ids and all(g["kind"] == "function" for g in rows),
                 "wrong Stats inventory")
    refused = released.controls("echo", data, prelude, ids)
    modules = {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in
               ("StatsJoins", "StatsRefinement", "StatsRefinementTerms", "StatsRefinementCases")}
    modules["StatsReleased"] = statements(rows)
    targets = ["Makoto.S1.StatsProof." + theorem_name(row) for row in rows]
    targets.extend("Makoto.S1.Raw.Full.StatsRefinement." + key for key in
                   ("recognize_iff", "valid_iff", "reflects", "recorded", "condition_iff",
                    "introduce_iff", "realized_iff", "updatedReceived", "updatedSent"))
    tree = args.work.resolve() / "proof"
    released.replay(tree, args.checked, modules, targets, ["StatsRefinementCases", "StatsReleased"],
                    data[2]["definitions"], ["DataBytes"])
    print(*released.machine.execute(tree, ["--run", real.HERE / "StatsRefinementObserve.lean",
                                           args.work.resolve() / "echo.json"]), sep="\n")
    print(f"Bound all {len(all_rows)} echo goals. Proved {len(rows)} Stats statements. "
          f"Refused {refused} mutations.")
    return ids


if __name__ == "__main__":
    main()
