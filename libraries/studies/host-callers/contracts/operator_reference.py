"""Reconstruct the operator test contracts independently with Python's TOML reader.

The reference covers the finite source documents below. The order of fields
in each record is the Makoto declaration order. The supported subset has one
assignment or header per line, with bare keys and no comments.
"""
from dataclasses import dataclass
from enum import IntEnum
from itertools import groupby
import re
import tomllib


class Issue(IntEnum):
    KNOWN = 0
    CATALOG = 1
    CRYPTO = 4
    STAKING = 5
    COMMIT = 10
    SHARED_LEASES = 13
    ADDRESS = 16


def _encode(value):
    if isinstance(value, Issue):
        return f"#{int(value)}"
    if isinstance(value, tuple):
        return "(" + ",".join(map(_encode, value)) + ")"
    if isinstance(value, bytes):
        fields = []
        for byte, run in groupby(value):
            n = sum(1 for _ in run)
            fields.append(str(byte) if n == 1 else f"{byte};{n}")
        return "[" + ",".join(fields) + "]"
    if type(value) in (bool, int):
        return str(value).lower()
    raise TypeError(type(value))


@dataclass
class _Settings:
    discriminant: int = 753
    issue: Issue = Issue.KNOWN
    trust: bool = True
    preview: bool = False
    seen: int = 0
    public: int = 0
    restricted: int = 1
    maximum: int = 32
    lease: int = 5000
    window: int = 2

    def snapshot(self):
        endpoint = (0, bytes(16), bytes(253), 0, 0)
        backend = b"pipa-r/pasta"
        admission = (65536, 2, 1, 6, 300, 30, 300, 3, 3, 8192, 900)
        node = (endpoint, endpoint, bytes(48), bytes(48), bytes(32), bytes(32),
                bytes(256), 0, 0, True, True, False, backend.ljust(256, b"\0"),
                len(backend), self.preview, admission, 300)
        policy = (1, 0, 1, 128, True, self.public, self.restricted, self.maximum,
                  self.lease, self.window)
        return (node, self.issue, policy, False, self.discriminant, self.seen,
                False, False, self.trust, True, False, False, bytes(4096), 0, 0,
                300000, False, True, True, True, 1, 0, 1)

    def note(self, issue):
        if self.issue == Issue.KNOWN:
            self.issue = issue

    def overlay(self, text):
        # Validate the whole document. Retain the distinction between an
        # ordinary section, an array-of-tables header and an inline table.
        tomllib.loads(text)
        section = ""
        added = 0
        for line in text.splitlines():
            if line.startswith("[["):
                if line == "[[network]]":
                    return False
                if line != "[[nexus.lane_catalog]]":
                    raise ValueError(line)
                self.note(Issue.CATALOG)
                continue
            if line.startswith("["):
                section = line[1:-1] + "."
                continue
            key, raw = line.split("=", 1)
            path = section + key
            if not re.fullmatch(r"[a-z_]+(?:\.[a-z_]+)*", path):
                raise ValueError(path)
            value = tomllib.loads("value=" + raw)["value"]
            if path == "network":
                return False
            if path in ("network.trust_gossip", "crypto.enable_sm_openssl_preview"):
                if type(value) is not bool:
                    return False
                if path == "network.trust_gossip":
                    self.trust = value
                    added |= 1 << 10
                else:
                    self.preview = value
                    added |= 1 << 15
            elif path == "crypto.curves.allowed_curve_ids":
                self.note(Issue.CRYPTO)
            elif path in ("nexus.staking.public_validator_mode", "nexus.staking.restricted_validator_mode"):
                mode = {"stake_elected": 0, "admin_managed": 1}.get(value)
                if mode is None:
                    self.note(Issue.STAKING)
                elif path.endswith("public_validator_mode"):
                    self.public = mode
                else:
                    self.restricted = mode
            elif path == "nexus.hf_shared_leases":
                self.note(Issue.SHARED_LEASES)
            elif path in _NUMERIC:
                attr, lower, upper, issue = _NUMERIC[path]
                if type(value) is int and lower <= value <= upper:
                    setattr(self, attr, value)
                else:
                    self.note(issue)
            elif path != "nexus_notes":
                raise ValueError(path)
        self.seen |= added
        return True


_NUMERIC = {
    "chain_discriminant": ("discriminant", 0, 65535, Issue.ADDRESS),
    "nexus.commit.window_slots": ("window", 1, 65535, Issue.COMMIT),
    "nexus.staking.max_validators": ("maximum", 1, 128, Issue.STAKING),
    "nexus.hf_shared_leases.drain_grace_ms": ("lease", 0, 2**63 - 1, Issue.SHARED_LEASES),
}

# Each tuple starts with fresh settings and reuses them across its sources.
_SOURCES = (
    ((0, "network={trust_gossip=false}"), (0, "[[network]]\ntrust_gossip=false"),
     (0, "[network]\ntrust_gossip=1"), (0, "[network]\ntrust_gossip=false")),
    ((0, "chain_discriminant=42\n[crypto]\nenable_sm_openssl_preview=false\n"),
     (1, "[nexus.staking]\nmax_validators=8\n")),
    ((0, "[[nexus.lane_catalog]]"),),
    ((0, "[crypto.curves]\nallowed_curve_ids=[1]"),),
    ((0, "nexus_notes=42"),),
    ((0, "[nexus.staking]\npublic_validator_mode='admin_managed'\n"
         "restricted_validator_mode='stake_elected'\nmax_validators=128\n"
         "[nexus.commit]\nwindow_slots=65535\n[nexus.hf_shared_leases]\ndrain_grace_ms=1001"),
     (1, "nexus.staking.public_validator_mode='unknown'")),
    ((0, "nexus.commit.window_slots=65536"),),
    ((0, "nexus.hf_shared_leases={drain_grace_ms=12}"),),
    ((0, "nexus.staking.max_validators=129"),),
)


def equations() -> dict[str, set[str]]:
    initial = f"{_encode((bytes(48),))} => {_encode((_Settings().snapshot(),))}"
    overlays = set()
    for sources in _SOURCES:
        state = _Settings()
        for index, text in sources:
            data = text.encode("ascii")
            args = _encode((data, (0, len(data)), index, state.snapshot()))
            accepted = state.overlay(text)
            result = _encode((accepted, state.snapshot()))
            overlays.add(f"{args} => {result}")
    return {"operator_profile::initial": {initial}, "operator_profile::overlay": overlays}
