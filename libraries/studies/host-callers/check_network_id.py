"""Prove network ID parser decisions using independent CRC and hex examples."""
import argparse
from binascii import crc_hqx
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES.parent))
from libraries.studies.qualification import check_coverage, isolated_env, require

STOCK = "operators_select_a_marked_network_identity_with_a_checked_literal"
CASES = {"uppercase": "F", "lowercase": "f", "even": "2", "nonhex": "G"}


def literal(digit):
    prefix = "hash:" + "0" * 63 + digit
    return prefix + f"#{crc_hqx(prefix.encode('ascii'), 0xffff):04X}"


def control(name, digit):
    text = literal(digit)
    body = text[5:69]
    value = bytes.fromhex(body) if re.fullmatch("[0-9A-F]{64}", body) else None
    expected = "    assert id == None;"
    if value and value[-1] % 2:
        require(value[:-1] == bytes(31), "Unexpected reference prefix")
        expected = (f"    let mut wanted = [0u8; 32];\n    wanted[31] = {value[-1]};\n"
                    "    assert id == Some(wanted);")
    return f'''#[test]
fn valid_checksum_{name}() {{
    let input = b"{text}";
    let tag = HASH_TAG;
    let body = config_literal::checked(&input, Span {{ start: 0, end: input.len() }}, &tag);
    assert body == Some(Span {{ start: 5, end: 69 }});
    let id = network_id(&input, input.len());
{expected}
}}

'''


def extract(trial, package):
    dest = package / "src"
    dest.mkdir(parents=True)
    config = trial / "iroha_config"
    header = (config / "Kamotsu.toml").read_text().split("modules = ", 1)[0]
    (package / "Kamotsu.toml").write_text(header + 'modules = ["operator_profile", "config_literal", "payload"]\n')
    for file in ("config_literal.mkt", "config_literal.spec.mkt"):
        shutil.copyfile(trial / "iroha_config_base/src" / file, dest / file)
    payload = (trial / "norito/src/payload.spec.mkt").read_text()
    span, = re.findall(r"#\[derive\(Copy\)\]\npub struct Span \{[^}]*\}", payload)
    (dest / "payload.spec.mkt").write_text(span + "\n")
    (dest / "payload.mkt").touch()
    source = (config / "src/operator_profile.mkt").read_text()

    def section(start, end):
        i = source.index(start)
        return source[i:source.index(end, i)]

    code = (section("const HASH_TAG:", "use toml_reader") + section("spec fn digit_value(", "fn hex(")
            + section("fn network_id(", "fn raw_peer(")
            + section("#[test]\nfn " + STOCK, "#[test]\nfn policy_source_classification"))
    require(literal("1") in code, "The stock checksum differs from the reference CRC")
    code += "".join(control(name, digit) for name, digit in CASES.items())
    (dest / "operator_profile.mkt").write_text(code)
    (dest / "operator_profile.spec.mkt").touch()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path, help="an export containing iroha_config and its dependencies")
    parser.add_argument("--kamotsu", type=Path, default=LIBRARIES.parent / "target/makoto/bin/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="network-id-") as tmp:
        work = Path(tmp).resolve()
        package, report = work / "probe", work / "coverage.json"
        extract(args.trial, package)
        subprocess.run([args.kamotsu.resolve(), "--package", package, "proof-coverage", "--report", report],
                       env=isolated_env(work), check=True, cwd=work)
        data = json.loads(report.read_bytes())
        check_coverage("iroha_config", data, 213)
        require(data["profile"] == "makoto-linear/4", "Unexpected network ID proof profile")
        for name in [STOCK, *("valid_checksum_" + k for k in CASES)]:
            ids = [r["id"] for r in data["obligations"]
                   if r["id"].startswith("operator_profile::" + name + "#") and r["class"] == "assert"]
            require(len(set(ids)) == len(ids) == (1 if name == STOCK else 2), f"Changed assertions for {name}")
        print("Replayed nine network ID assertions, including the four valid-checksum controls.")


if __name__ == "__main__":
    main()
