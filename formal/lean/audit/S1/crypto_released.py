"""Prove host status and prefix rules at all original Windows crypto statements."""
import re
import textwrap

import real_goals as real
import released_claims as released


def proof(row):
    name = row["id"]
    if row["kind"] == "example":
        if name in ("main::@example5#d.example.1", "main::@example6#d.example.1"):
            return """simp [Makoto.Seq.len]
refine ⟨?_,?_,?_,?_⟩
all_goals intro i lo hi
all_goals try omega
have key : i = 0 ∨ i = 1 ∨ i = 2 := by omega
rcases key with rfl | rfl | rfl <;> decide
have eq : i = 0 := by omega
subst i
decide"""
        return "decide"
    statement = row["raw"]
    names = re.findall(r"\((\w+) : ", statement.splitlines()[0])
    names.extend(re.findall(r"^  \((h\d+) : ", statement, re.MULTILINE))
    intro = "intro " + " ".join(names) + "\n"
    if row["kind"] == "spec_fn":
        return intro + "exact h1"
    tactic = {
        "main::sign#s8.spec_wf.1": "rw [h19, h14, h11.1]\ndecide",
        "main::sign#s13.spec_wf.1": "rw [h34, h29, h26.1]\ndecide",
        "main::sign#s17.bounds.2": "rw [h34, h29, h26.1]\ndecide",
        "main::sign#s7.assert.1": "have := h16 (by omega)\nomega",
        "main::sign#s8.assert.1": "rw [h19, h17 (by omega), h10]\nrfl",
        "main::sign#s13.assert.1": "rw [h34, h33 (by omega), h25]\nrfl",
        "main::sign_prefix#s1.postcondition.1": "rw [h16]\nexact fixed h9",
        "main::sign_prefix#s1.postcondition.2":
            "intro short\nrw [h15] at short\nrw [h16]\nexact (small h8 h13 short).2",
        "main::sign_prefix#s1.postcondition.3":
            "intro short\nrw [h15] at short\nrw [h15,(small h8 h13 short.2).1]",
        "main::sign_prefix#s1.postcondition.4":
            "rw [h15]\nintro room\nexact unchanged (by decide) h8 h11 h12 (by omega) _ (by omega)",
    }.get(name, "decide" if row["class"] == "precondition" else "omega")
    return intro + tactic


def claims(rows):
    text = ["import MakotoPkg.Defs\nimport Prefix\n\nnamespace Makoto.S1.Prefix.Crypto\n"
            "set_option autoImplicit false\nset_option maxHeartbeats 2000000\n"]
    for i, row in enumerate(rows):
        body = textwrap.indent(proof(row), "  ")
        text.append(f"-- {row['id']}\ntheorem claim{i} :\n{row['raw']} := by\n{body}\n")
    text.append("end Makoto.S1.Prefix.Crypto\n")
    return "\n".join(text)


def check(args):
    data = released.packet(args, "crypto")
    prelude = released.package.sources()["Makoto.Prelude"]
    rows = released.bind("crypto", data, prelude)
    ids = [row["id"] for row in rows]
    real.require(len(ids) == 43 and len(set(ids)) == 43 and
                 data[1]["core"] == "sha256:84416d868f64462b38e10a81421c04393f74f1045ef5b928db9239c4c91ea744",
                 "changed crypto inventory")
    refused = released.controls("crypto", data, prelude, ids)
    modules = {"Prefix": (real.HERE / "Prefix.lean").read_text(encoding="utf-8"),
               "CryptoReleased": claims(rows)}
    targets = ["small", "unchanged", "fixed", "shortFailure", "changedPrefix"]
    targets.extend(f"Crypto.claim{i}" for i in range(len(rows)))
    released.replay(args.work.resolve() / "proof", args.checked, modules,
                    ["Makoto.S1.Prefix." + t for t in targets], ["CryptoReleased"], data[2]["definitions"])
    real.require(data == released.packet(args, "crypto"), "crypto inputs changed")
    print(f"Proved all {len(rows)} crypto questions and refused {refused} changes.")
    return ids
