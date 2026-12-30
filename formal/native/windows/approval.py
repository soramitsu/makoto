"""Independent check of the detached Windows specification signatures.

Production trust comes from an external operator policy. Fixture policies
are useful for exercising the compiler but can never grant promotion.
"""
import hashlib
import json
import os
from pathlib import Path

if __package__:
    from . import receipt
else:
    import receipt

REVIEWS = Path(__file__).resolve().parents[3] / "scripts/windows-reviews"
MARKER = "operator.json"
POLICIES = {"console", "gate", "files", "echo", "tls", "crypto"}
CHECKER = "windows/review_policy"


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
    return receipt.run_checker(CHECKER, ["scope"], [], trailing=[REVIEWS]).decode("ascii")


def check_delegation(pin):
    if receipt.run_checker(CHECKER, ["delegation"], [pin.encode("utf-8")], trailing=[REVIEWS]) != b"ok":
        raise ValueError("Windows contributor review differs from the externally approved scope")


def policy_name(name):
    return name if name in POLICIES else "console"


def _policy(mode, text, *values, operator):
    inputs = [text.encode()]
    if operator:
        inputs.append(receipt.encoded([fixture(provider)["reviewer"] for provider in (False, True)]))
    return json.loads(receipt.run_checker(CHECKER, [mode], [*inputs, *values]))


def check_signatures(subject, text, signatures, *, operator):
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    mode = "record" if operator else "fixture-record"
    proposed = _policy(mode, text, receipt.encoded(signatures), subject, operator=operator)
    keys, required = proposed["reviewers"], proposed["required"]
    if (proposed["subject"] != receipt.digest("review", subject)
            or proposed["policy_sha256"] != hashlib.sha256(text.encode()).hexdigest()
            or type(required) is not int or not 1 <= required <= len(keys) or keys != sorted(set(keys))):
        raise ValueError("invalid review identity or threshold")
    for key in keys:
        try:
            Ed25519PublicKey.from_public_bytes(bytes.fromhex(key)).verify(
                bytes.fromhex(signatures[key]), subject)
        except InvalidSignature as error:
            raise ValueError("invalid signature for trusted reviewer") from error
    return proposed


def operator_inputs():
    policies = os.environ.get("MAKOTO_WINDOWS_POLICIES")
    signatures = os.environ.get("MAKOTO_WINDOWS_SIGNATURES")
    if not policies or not signatures:
        raise ValueError("production needs independent operator policies and signatures")
    return tuple(_policy("inputs", policies, signatures.encode(), operator=True))


def record(name, subject, inputs):
    policies, signatures = inputs
    pin = receipt.digest("review", subject).removeprefix("sha256:")
    return check_signatures(subject, policies[policy_name(name)], signatures.get(pin, {}), operator=True)


if __name__ == "__main__":
    # This independent check runs on the producer before a compiler exists.
    # Qualification checks the same pin again with the Makoto policy reader.
    scope = dict(schema="makoto.windows.delegated-review.v1",
                 reviews=[fixture(False), fixture(True)],
                 policies={name: (REVIEWS / "policies" / (name + ".toml")).read_bytes().decode("utf-8")
                           for name in POLICIES})
    data = json.dumps(scope, sort_keys=True, separators=(",", ":")).encode()
    if os.environ["MAKOTO_WINDOWS_DELEGATED_REVIEW"] != "sha256:" + hashlib.sha256(data).hexdigest():
        raise ValueError("Windows contributor review differs from the externally approved scope")
