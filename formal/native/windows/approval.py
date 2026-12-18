"""Independent check of the detached Windows specification signatures.

Production trust comes from an external operator policy. Fixture policies
are useful for exercising the compiler but can never grant promotion.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import tomllib

if __package__:
    from . import receipt
else:
    import receipt

REVIEWS = Path(__file__).resolve().parents[3] / "scripts/windows-reviews"
MARKER = "operator.json"
POLICIES = {"console", "gate", "files", "echo", "tls", "crypto"}
HEX = re.compile("[0-9a-f]{64}")
SIGNATURE = re.compile("[0-9a-f]{128}")


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key}")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def fixture(provider):
    return parse((REVIEWS / ("provider-signatures.json" if provider else "signatures.json")).read_bytes())


def delegated_digest():
    """The operator can pin a contributor's exact signed scope outside the candidate repository."""
    scope = dict(schema="makoto.windows.delegated-review.v1",
                 reviews=[fixture(False), fixture(True)],
                 policies={name: (REVIEWS / "policies" / (name + ".toml")).read_bytes().decode("utf-8")
                           for name in POLICIES})
    data = json.dumps(scope, sort_keys=True, separators=(",", ":")).encode()
    return "sha256:" + hashlib.sha256(data).hexdigest()


def check_delegation(pin):
    if pin != delegated_digest():
        raise ValueError("Windows contributor review differs from the externally approved scope")


def policy_name(name):
    return name if name in POLICIES else "console"


def trusted(text, *, operator):
    spec = tomllib.loads(text).get("specification", {})
    if not isinstance(spec, dict):
        raise ValueError("expected a specification table")
    threshold = spec.get("review_attestations")
    reviewers = spec.get("reviewers")
    if type(threshold) is not int or threshold < 1 or not isinstance(reviewers, list):
        raise ValueError("an explicit positive review threshold and trusted keys are required")
    keys = set()
    for entry in reviewers:
        if not isinstance(entry, str) or not re.fullmatch("ed25519:[0-9a-f]{64}", entry):
            raise ValueError("invalid trusted review key")
        keys.add(entry[8:])
    if len(keys) != len(reviewers) or threshold > len(keys):
        raise ValueError("reviewer identities must be distinct and satisfy the threshold")
    if operator and keys.intersection(fixture(group)["reviewer"] for group in (False, True)):
        raise ValueError("CI fixture keys cannot authorize a production release")
    return threshold, keys


def check_signatures(subject, text, signatures, *, operator):
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    threshold, keys = trusted(text, operator=operator)
    verified = []
    for key in sorted(keys.intersection(signatures)):
        try:
            Ed25519PublicKey.from_public_bytes(bytes.fromhex(key)).verify(
                bytes.fromhex(signatures[key]), subject)
        except InvalidSignature as error:
            raise ValueError("invalid signature for trusted reviewer") from error
        verified.append(key)
    if len(verified) < threshold:
        raise ValueError("reviewer quorum not met")
    return dict(subject=receipt.digest("review", subject), required=threshold, reviewers=verified,
                policy_sha256=hashlib.sha256(text.encode("utf-8")).hexdigest())


def operator_inputs():
    if not all(os.environ.get(k) for k in ("MAKOTO_WINDOWS_POLICIES", "MAKOTO_WINDOWS_SIGNATURES")):
        raise ValueError("production needs independent operator policies and signatures")
    policies = parse(os.environ["MAKOTO_WINDOWS_POLICIES"])
    signatures = parse(os.environ["MAKOTO_WINDOWS_SIGNATURES"])
    if (not isinstance(policies, dict) or set(policies) != POLICIES
            or not isinstance(signatures, dict) or not signatures):
        raise ValueError("incomplete Windows review configuration")
    for text in policies.values():
        if not isinstance(text, str):
            raise ValueError("missing operator policy text")
        trusted(text, operator=True)
    for pin, group in signatures.items():
        if not HEX.fullmatch(pin) or not isinstance(group, dict) or not group:
            raise ValueError("invalid Windows review digest or empty signature group")
        for key, value in group.items():
            if not HEX.fullmatch(key) or not isinstance(value, str) or not SIGNATURE.fullmatch(value):
                raise ValueError("invalid Windows signature or reviewer ID")
    return policies, signatures


def record(name, subject, inputs):
    policies, signatures = inputs
    pin = receipt.digest("review", subject).removeprefix("sha256:")
    return check_signatures(subject, policies[policy_name(name)], signatures.get(pin, {}), operator=True)


if __name__ == "__main__":
    check_delegation(os.environ["MAKOTO_WINDOWS_DELEGATED_REVIEW"])
