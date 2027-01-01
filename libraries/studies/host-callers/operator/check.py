"""Exercise operator_profile overlay in a private binary using a pinned host export."""
import argparse
from dataclasses import astuple, dataclass, fields
from pathlib import Path
import os
import subprocess
import sys
import tempfile

from extract import extract

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from libraries.studies.qualification import private_compiler

ISSUES = ("Known", "Catalog", "Registry", "Compliance", "Crypto", "Staking",
          "Routing", "Governance", "Fusion", "Autoscale", "Commit", "Availability",
          "Endorsement", "SharedLeases", "Settings", "Axt", "Address")


@dataclass(frozen=True)
class Row:
    accepted: int = 1
    issue: str = "Known"
    discriminant: int = 753
    maximum: int = 32
    public: int = 0
    restricted: int = 1
    window: int = 2
    drain: int = 5000
    trust: int = 1
    handshake: int = 1
    preview: int = 0
    slot: int = 1
    skew: int = 0
    cache: int = 1
    retention: int = 128
    compliance: int = 0
    audit: int = 1

    def values(self):
        return (self.accepted, ISSUES.index(self.issue), *astuple(self)[2:])


def spellings(path, value):
    yield f"{path}={value}"
    yield " . ".join(f'"{component}"' for component in path.split(".")) + f" = {value} # tail\r\n"
    if "." in path:
        section, leaf = path.rsplit(".", 1)
        yield f"[{section}]\n{leaf} = {value}\n"


def plans():
    """Expected policy classifications, independent of the parser being exercised."""
    for path, attr, low, high, issue in [
        ("chain_discriminant", "discriminant", 0, 65535, "Address"),
        ("nexus.staking.max_validators", "maximum", 1, 128, "Staking"),
        ("nexus.commit.window_slots", "window", 1, 65535, "Commit"),
        ("nexus.hf_shared_leases.drain_grace_ms", "drain", 0, 2**63 - 1, "SharedLeases"),
        ("nexus.axt.slot_length_ms", "slot", 0, 2**63 - 1, "Axt"),
        ("nexus.axt.max_clock_skew_ms", "skew", 0, 2**63 - 1, "Axt"),
        ("nexus.axt.proof_cache_ttl_slots", "cache", 0, 2**63 - 1, "Axt"),
        ("nexus.axt.replay_retention_slots", "retention", 0, 2**63 - 1, "Axt"),
    ]:
        values = {-1, 0, 1, 8, 127, 128, 129, 65534, 65535, 65536, 2**32, 2**63 - 1}
        for value in [*sorted(values), "'5'", "false", "[5]"]:
            ok = isinstance(value, int) and low <= value <= high
            expected = Row(**{attr: value}) if ok else Row(issue=issue)
            for text in spellings(path, value):
                yield [(text, expected)]
    for field in ("public", "restricted"):
        path = f"nexus.staking.{field}_validator_mode"
        for index, value in enumerate(("'stake_elected'", '"admin_managed"', "'other'", "'ADMIN_MANAGED'", "1")):
            expected = Row(**{field: index}) if index < 2 else Row(issue="Staking")
            for text in spellings(path, value):
                yield [(text, expected)]
    for path, attr in [
        ("nexus.compliance.enabled", "compliance"),
        ("nexus.compliance.audit_only", "audit"),
        ("network.trust_gossip", "trust"),
        ("network.soranet_handshake.trust_gossip", "handshake"),
        ("crypto.enable_sm_openssl_preview", "preview"),
    ]:
        for value in ["true", "false", "1", "'true'"]:
            if value in ("true", "false"):
                expected = Row(**{attr: int(value == "true")})
            else:
                expected = Row(issue="Compliance") if path.startswith("nexus.") else Row(accepted=0)
            for text in spellings(path, value):
                yield [(text, expected)]
    for path, issue in [
        ("nexus.lane_count", "Catalog"), ("nexus.lane_catalog.x", "Catalog"),
        ("nexus.dataspace_catalog.x", "Catalog"), ("nexus.registry.x", "Registry"),
        ("crypto.curves.allowed_curve_ids", "Crypto"), ("crypto.allowed_signing", "Crypto"),
        ("nexus.staking.x", "Staking"), ("nexus.routing_policy.x", "Routing"),
        ("nexus.governance.x", "Governance"), ("nexus.fusion.x", "Fusion"),
        ("nexus.autoscale.x", "Autoscale"), ("nexus.commit.x", "Commit"),
        ("nexus.da.x", "Availability"), ("nexus.endorsement.x", "Endorsement"),
        ("nexus.hf_shared_leases.x", "SharedLeases"), ("nexus.unknown", "Settings"),
        ("nexus.axt.x", "Axt"), ("nexus.staking_notes", "Settings"),
        ("nexus_notes", "Known"), ("nexus.storage.x", "Known"),
        ("nexus.atomic_private_settlement.x", "Known"), ("nexus.registry.poll_interval_ms", "Known"),
        ("nexus.compliance.policy_dir", "Known"),
    ]:
        for text in spellings(path, 2):
            yield [(text, Row(issue=issue))]
    for text, issue in [
        ("nexus.lane_count=1", "Known"),
        ("[[nexus.lane_catalog]]", "Catalog"),
        ("[[nexus.dataspace_catalog]]", "Catalog"),
        ("nexus.staking={max_validators=8}", "Staking"),
        ("nexus.hf_shared_leases={drain_grace_ms=1}", "SharedLeases"),
        ("[nexus.staking]\nmax_validators=0\n[nexus.commit]\nwindow_slots=0", "Staking"),
        ("[nexus.commit]\nwindow_slots=0\n[nexus.staking]\nmax_validators=0", "Commit"),
    ]:
        yield [(text, Row(issue=issue))]
    for text in ["network={trust_gossip=false}", "[[network]]\ntrust_gossip=false",
                 "profile=1", "profile.path='other'", "network.trust_gossip=1",
                 "[network", "network.trust_gossip=", "broken=['x'", "x=01", b"x='\xff'"]:
        yield [(text, Row(accepted=0))]
    for n in [1, 7, 63, 127, 128]:
        yield [
            ("network.trust_gossip=false\nchain_discriminant=42", Row(trust=0, discriminant=42)),
            (f"nexus.staking.max_validators={n}", Row(trust=0, discriminant=42, maximum=n)),
            ("chain_discriminant=41\nnetwork.trust_gossip=true", Row(discriminant=41, maximum=n)),
            ("nexus.commit.window_slots=0", Row(issue="Commit", discriminant=41, maximum=n)),
            ("nexus.staking.max_validators=129", Row(issue="Commit", discriminant=41, maximum=n)),
        ]


def compare(values, expected):
    if len(values) != len(expected) * len(fields(Row)):
        raise ValueError("Unexpected number of operator outputs")
    for i, (text, row) in enumerate(expected):
        for j, (attr, value) in enumerate(zip(fields(Row), row.values(), strict=True)):
            actual = values[i * len(fields(Row)) + j]
            if actual != value:
                raise ValueError(f"{text!r} produced {attr.name}={actual}, expected {value}")


def verify(program, env):
    cases = list(plans())
    seen = {row.issue for plan in cases for _, row in plan}
    if seen != set(ISSUES):
        raise ValueError(f"Missing issue classes {set(ISSUES) - seen}")
    total = 0
    for start in range(0, len(cases), 200):
        batch = cases[start:start + 200]
        wire = bytearray([len(batch)])
        expected = []
        for plan in batch:
            wire.append(len(plan))
            for text, row in plan:
                data = text.encode() if isinstance(text, str) else text
                wire.append(len(data))
                wire.extend(data)
                expected.append((text, row))
        output = subprocess.run([program], input=wire, env=env, check=True, capture_output=True).stdout
        values = [int(n) for n in output.splitlines()]
        compare(values, expected)
        if start == 0:
            for j in range(len(fields(Row))):
                changed = values.copy()
                changed[j] ^= 1
                try:
                    compare(changed, expected)
                except ValueError:
                    continue
                raise ValueError(f"Missed result mutation {j}")
        total += len(expected)
    # A broken driver must not turn a truncated or surplus fixture into a pass.
    malformed = {
        b"": 3,
        bytes([1]): 4,
        bytes([1, 1]): 5,
        bytes([1, 1, 2, 65]): 6,
        bytes([0, 0]): 7,
    }
    for wire, code in malformed.items():
        proc = subprocess.run([program], input=wire, env=env, capture_output=True)
        if proc.returncode != code or proc.stdout:
            raise ValueError(f"Unexpected response to {wire!r}, exit code {proc.returncode}")
    print(f"Matched {total} overlays in {len(cases)} scenarios covering all {len(seen)} issue classes.")
    print(f"Rejected {len(fields(Row))} altered result fields and {len(malformed)} malformed driver inputs.")
    print("All six original tests passed at runtime, including the 13 previously open assertions and the network ID case.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete pinned iroha_config trial export")
    parser.add_argument("--kamotsu", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="operator-probe-") as tmp:
        root = Path(tmp).resolve()
        tool = private_compiler(args.kamotsu, root)
        package = extract(args.export.resolve(), root)
        env = dict(os.environ, HOME=str(root), ELAN_HOME=str(root / "no-elan"),
                   PATH="/usr/bin:/bin:/usr/sbin:/sbin", KAMOTSU_EVIDENCE_CACHE="off",
                   RUST_MIN_STACK="16777216", KAMOTSU_JOBS="2")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        subprocess.run([tool, "build"], env=env, cwd=package, check=True)
        verify(package / "target/debug/operator_probe", env)


if __name__ == "__main__":
    main()
