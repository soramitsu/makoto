"""Prove all original std/text String postconditions with Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from kvstore_decrease import DEFS as STORE_DEFS
from linked_goals import fill_theorems, observer, verified_statements

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# Reviewed declarations and rules-2 goal identities from the unlinked text package.
DEFS = "6a8a6472b4aced5b337fd9d1390c259a4212e0111d8f05bb20c7b87153346294"
GOALS = {
    "byte_at#s2.postcondition.1": "a47d12b9afa8b3b309abf3bdbbcfeaf180451d01e0df924f42e02c769b519786",
    "try_clone#s10.postcondition.1": "c290578bc9540e8cefbe612653c7d4387036806eba242813827a847e9fcd3f81",
    "try_clone#s12.assert.1": "f19fc9030dd0c2edec01a66fe5cfbede11e1f738a72f7e76ee0399c1b3e11776",
    "try_clone#s15.postcondition.1": "2148d494b0238c77d532a8936858d1843d94188bb68d4f12c8e2b5b434f4a8d7",
    "new#s2.postcondition.1": "0eaa83ffa8fd94b1d81ee90c467895ac7295fdc25fc9dba879d49ea6f428fddd",
    "new#s2.postcondition.2": "67f642d97c1fac1848042cdb978afee7442655a3a9a84b126d1144ba1bb0b68b",
    "try_from#s10.postcondition.1": "0e5c825c55bccb7aa247dfc27b70b82a5b7c05c06d3e2df96e4049e046a915a6",
    "try_from#s12.assert.1": "008c1cd8daaa594a54b4693a0afa15a82792df6f881eafa196256a8bb0e2a992",
    "try_from#s15.postcondition.1": "1178f13308ec01d048d13b0ad5d8bd15df58a44b15fa7f6a7937c000acaed61e",
    "try_push_str#s7.postcondition.1": "47075c0e9068c80278c8c5328100f56464a34db5f186bf2b5f2297fafa13a63e",
    "try_push_str#s7.postcondition.2": "a2ddddc2b690aef525006ac7c8eae8b1c6ec0c22e9bf7fa1cf5e5b654a45654a",
    "try_push_str#s11.postcondition.1": "8f207a089f54fd9d8923b13cb2ddc0028ce7cc535aa963531bd64bc9960634af",
    "try_push_str#s11.postcondition.2": "59cf1d4b1d61b1db8fe812fc32aec44bb160a168a503f2462c385a63835fe281",
    "byte_len#s1.postcondition.1": "167667f0630132fbcef6f2132f8535bae6dedaae74dc7bc1c745e94c231dd747"
}


def observe(exe, directory, package, sources):
    directory.mkdir()
    files = [f for source in sources for f in sorted((ROOT / source / "src").glob("*.mkt"))]
    output = subprocess.check_output([exe, directory, package, *files], text=True)
    rows = [line.split() for line in output.splitlines()]
    defs = (directory / "Defs.lean").read_bytes()
    expected = DEFS if package == "makoto_text" else STORE_DEFS
    if hashlib.sha256(defs).hexdigest() != expected:
        raise ValueError(f"review the changed {package} declarations")
    goals = []
    for index, name, digest in rows:
        statement = (directory / f"{index}.goal").read_bytes().decode("utf-8")
        key = name.removeprefix("string::string::String::")
        if key not in GOALS:
            raise ValueError(f"unexpected {package} obligation {name}")
        if package == "makoto_text" and digest != "sha256:" + GOALS[key]:
            raise ValueError(f"review the changed statement for {name}")
        goals.append((key, digest, statement))
    declarations = defs.decode("utf-8")
    statements = verified_statements(declarations, goals)
    if statements.keys() != GOALS.keys():
        raise ValueError(f"missing {package} obligations {GOALS.keys() - statements.keys()}")
    return declarations, statements


def prove(directory, module, declarations, statements, env):
    checks = fill_theorems(HERE / "TextContracts.lean.inc", statements)
    source = "import Makoto.V2\nimport Makoto.Proof.Seq\nimport audit.NativeProof.AxiomCheck\n"
    (directory / f"{module}.lean").write_text(source + declarations + "\n" + checks, encoding="utf-8")
    commands = [["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                 "-DmaxRecDepth=4096", "-o", f"{module}.olean", f"{module}.lean"], ["leanchecker", module]]
    for cmd in commands:
        subprocess.run(cmd, cwd=directory, env=env, check=True)
    print(f"{module}: checked {len(statements)} string postconditions and assertions, plus boundary cases.", flush=True)


def check(exe, work, linked):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), os.environ["LEAN_PATH"]]))
    axioms = Path("audit/NativeProof/AxiomCheck.lean")
    (work / axioms).parent.mkdir(parents=True)
    (work / axioms).write_bytes((HERE / axioms.name).read_bytes())
    subprocess.run(["lean", "-DwarningAsError=true", "-o", axioms.with_suffix(".olean"), axioms],
                   cwd=work, env=env, check=True)
    defs, statements = observe(exe, work / "text", "makoto_text", ["std/text"])
    prove(work, "Text", defs, statements, env)
    if linked:
        # The linked Defs digest and goal identities differ. Compare raw statements
        # and check the proofs again under all declarations of the actual package.
        defs, actual = observe(exe, work / "store", "kvstore",
                               ["std/text", "std/collections", "examples/0.2/kvstore"])
        if statements != actual:
            raise ValueError("the linked string obligations differ from the original statements")
        prove(work, "StoreText", defs, actual, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kvstore", action="store_true", help="also check the linked store declarations")
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-text-") as tmp:
        work = Path(tmp)
        check(observer(work, HERE / "text_contracts.rs", args.release), work, args.kvstore)


if __name__ == "__main__":
    main()
