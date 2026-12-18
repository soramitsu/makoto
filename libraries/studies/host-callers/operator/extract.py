"""Build a temporary executable for the complete operator_profile overlay."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEGACY = "8e4f32692fdd94a0b030526549045e539c7158eb546ea3bf46d29f5f06aa152f"
ORIGINAL = "7bc9e5760faf2c3de04680de7bf3fa5f5aa12288790fb44c2358db59de92bbb2"
STRENGTHENED = "c887951a1f76ac5107c01aab45b55cb4e89cff30b569b8e143b4e78509794bbf"
# The scratch overlay changes the read and read_policy effects to fs, alloc.
# Keep earlier exports pinned separately. The default replaces finite cases
# with model commitments in the operator and its dependencies.
SCRATCH_ORIGINAL = "2018c63b93d828bdddbf35c65b2ecb3222fee4ed036a2d7fafc94940d355a360"
SCRATCH_VECTORS = "48fbd86d4fdd224578cf5da16548c8cde9dbcbdeaacd7867adf684691af26fd5"
SCRATCH_MODELS = "45edaaf5ebc9f11c8745f2c73a0b9cd819544b7c667fcc7dcc8d192b4d473233"
BASELINES = (LEGACY, ORIGINAL, SCRATCH_ORIGINAL)
WITH_CONTRACTS = (STRENGTHENED, SCRATCH_VECTORS, SCRATCH_MODELS)
MODULES = {
    "norito": ["payload"],
    "simdutf8": ["simdutf8"],
    "sha2": ["sha2"],
    "blst": ["bls_min_pk"],
    "curve25519_dalek": ["edwards"],
    "iroha_primitives": ["chain_label"],
    "iroha_config_base": ["config_literal", "profile_address"],
    "iroha_config": ["handshake_config", "nexus_baseline"],
    "toml": ["toml_reader"],
}
TEST = re.compile(r"^#\[test\]\nfn (\w+)\(\) \{(.*?)^}\n", re.M | re.S)
TESTS = {
    "selected_fields_cannot_hide_in_inline_or_array_tables": 1,
    "operators_select_a_marked_network_identity_with_a_checked_literal": 1,
    "policy_source_classification_preserves_ordinary_crypto_and_tracks_the_catalog": 2,
    "inherited_policy_sources_cannot_hide_an_alternate_manifest_or_crypto_selection": 3,
    "configured_staking_commit_and_lease_controls": 4,
    "policy_bounds_and_nested_sections_refuse": 3,
}


def check_inventory(source):
    """Bind the probe to the exact files in the host migration study."""
    paths = [source / "iroha_config/src" / "operator_profile.mkt",
             source / "iroha_config/src" / "operator_profile.spec.mkt"]
    for package, modules in MODULES.items():
        for name in modules:
            paths.extend((source / package / "src").glob(f"{name}.*mkt"))
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(path.relative_to(source).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    if digest.hexdigest() not in BASELINES + WITH_CONTRACTS:
        raise ValueError(f"Review the operator probe source inventory (sha256:{digest.hexdigest()})")
    return digest.hexdigest()


def between(text, first, end):
    start = text.index(first)
    return text[start:text.index(end, start)].rstrip() + "\n"


PRIVATE = {"edwards", "handshake_config", "nexus_baseline"}


def private_definitions(source, strengthened):
    """Keep the admission and policy defaults and Edwards operations private to this binary."""
    declarations = []
    for module, record, name in [("handshake_config", "Admission", "admission_defaults"),
                                 ("nexus_baseline", "Policy", "policy_defaults")]:
        path = source / "iroha_config/src"
        spec = (path / f"{module}.spec.mkt").read_text()
        text = (path / f"{module}.mkt").read_text()
        record_decl = between(spec, "#[derive(Copy)]", "\n}").replace("pub ", "") + "}\n"
        default = between(text, f"pub fn defaults() -> {record}", "\n}") + "}\n"
        if strengthened and module == "nexus_baseline":
            # The overlay's initial-state guarantee uses the policy defaults contract.
            signature = f"pub fn defaults() -> {record}"
            default = default.replace(signature, between(spec, signature, ";").rstrip())
        declarations.extend([record_decl, default.replace("pub fn defaults(", f"fn {name}(")])
    path = source / "curve25519_dalek/src"
    support, _ = (path / "edwards.spec.mkt").read_text().split("/// Iroha admission", 1)
    body = support + (path / "edwards.mkt").read_text()
    body, removed = TEST.subn("", body)
    if removed != 7 or "#[test]" in body:
        raise ValueError("unexpected Edwards test inventory")
    # Avoid the operator's initial function and the TOML reader's Field type.
    body = re.sub(r"\binitial\(", "scalar_initial(", body)
    declarations.append(re.sub(r"\bField\b", "EdwardsField", body.replace("pub fn ", "fn ")))
    return "\n".join(declarations)


def operator(source, strengthened):
    path = source / "iroha_config/src"
    text = (path / "operator_profile.mkt").read_text()
    spec = (path / "operator_profile.spec.mkt").read_text()
    records = between(spec, "#[derive(Copy)]", "/// Read a custom") + between(
        spec, "pub enum PolicyIssue", "/// Local transport")
    records = records.replace("pub ", "")
    result = records + text[:text.index("fn finish(")]
    for before, after in [
        ("handshake_config::Admission", "Admission"),
        ("handshake_config::defaults()", "admission_defaults()"),
        ("nexus_baseline::Policy", "Policy"),
        ("nexus_baseline::defaults()", "policy_defaults()"),
        ("edwards::is_prime_order_key(", "is_prime_order_key("),
    ]:
        if result.count(before) != (2 if strengthened and before == "nexus_baseline::Policy" else 1):
            raise ValueError(f"Unexpected call sites for {before}")
        result = result.replace(before, after)
    result += private_definitions(source, strengthened)
    bodies = TEST.findall(text)
    if [name for name, _ in bodies] != list(TESTS) or text.count("#[test]") != len(TESTS):
        raise ValueError("unexpected operator tests")
    for name, body in bodies:
        checked, count = re.subn(r"^    assert (.*);$", r"    if !(\1) { return false; }", body, flags=re.M)
        if count != TESTS[name] or "assert " in checked:
            raise ValueError(f"unexpected assertion count in {name}")
        result += f"fn {name}() -> bool {{{checked}    true\n}}\n"
    calls = [f"    let ok{i} = {name}();\n    if !ok{i} {{ return false; }}" for i, name in enumerate(TESTS)]
    result += "fn original_tests() -> bool {\n" + "\n".join(calls) + "\n    true\n}\n"
    return result + (HERE / "driver.mkt").read_text()


def extract(source, root):
    strengthened = check_inventory(source) in WITH_CONTRACTS
    manifest = """[package]
name = "{name}"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
"""
    core = root / "settings"
    (core / "src").mkdir(parents=True)
    names = [name for modules in MODULES.values() for name in modules if name not in PRIVATE]
    (core / "Kamotsu.toml").write_text(
        manifest.format(name="settings") + "[library]\nmodules = " + json.dumps(names) + "\n")
    for package, modules in MODULES.items():
        for name in modules:
            if name in PRIVATE:
                continue
            path = source / package / "src"
            spec = (path / f"{name}.spec.mkt").read_text()
            body = (path / f"{name}.mkt").read_text()
            if name == "payload":
                examples = re.findall(r"^example valid_utf8\(.*?;$", spec, re.M)
                if len(examples) != 2:
                    raise ValueError("Unexpected UTF-8 examples")
                spec = between(spec, "#[derive(Copy)]\npub struct Span", "#[derive(Copy)]\npub struct TaggedSpan") + between(
                    spec, "pub fn valid_utf8(", "pub fn write_string(")
                spec += "\n".join(examples) + "\n"
                body = between(body, "pub fn valid_utf8(", "pub fn write_string(")
            if name == "bls_min_pk":
                body, removed = TEST.subn("", body)
                if removed != 7 or "#[test]" in body:
                    raise ValueError(f"unexpected {name} test inventory")
            (core / "src" / f"{name}.spec.mkt").write_text(spec)
            (core / "src" / f"{name}.mkt").write_text(body)
            proof = path / f"{name}.proof.mkt"
            if proof.exists() and name != "payload":
                (core / "src" / proof.name).write_bytes(proof.read_bytes())
    package = root / "operator_probe"
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(manifest.format(name=package.name) + """[dependencies]
settings = {path="../settings"}
[capabilities]
time = true
io = true
""")
    (package / "src/main.mkt").write_text(operator(source, strengthened))
    return package
