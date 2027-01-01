"""Exercise the original genesis tests, examples, typed JSON readers and extension cursor."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from random import Random
import tempfile

from check import compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory


METADATA = {
    "mode": "Npos", "block_cadence_ms": 1000, "wire_protocol_version": 1,
    "consensus_fingerprint": "0x" + "42" * 32,
    "sumeragi_context": {
        "da_layout": {
            "chunk_size_bytes": 16, "data_shards": 2, "parity_shards": 2,
            "max_chunk_count": 8, "max_payload_size_bytes": 64,
            "encoding": {"encoding": "reed_solomon16", "details": None},
        },
        "root_scope": {"kind": "global", "value": None},
        "nexus_amx_context_hash": "13" * 32,
        "execution_policy_hash": "fd" * 32,
    },
}
ELECTION = {
    "epoch_seed": "01" * 32, "epoch_length_blocks": 3,
    # The original asset_literal test vector. The comparison checks the decoded UUID.
    "xor_asset_definition_id": "7jaUwtjho8A4e9VxyrpYq92Nqpfz", "max_validators": 7,
    "min_self_bond": "123.45", "min_nomination_bond": "0.000000001",
    "finality_margin_blocks": 1, "evidence_horizon_blocks": 2,
    "activation_lag_blocks": 3, "slashing_delay_blocks": 4,
}


TRANSCRIPT = [
    "5 tests, 16 examples", "metadata passed 41 cases (10 accepted)",
    "election_parameters passed 57 cases (6 accepted)", "skip_value passed 145 cases (69 accepted)",
]


def encode(obj):
    return obj if isinstance(obj, bytes) else json.dumps(obj, separators=(",", ":")).encode()


def extension_fits(raw, available):
    """Cross-check the test oracle with Python's JSON reader and the Norito depth rule."""
    def reject_constant(value):
        raise ValueError(value)

    def levels(obj):
        if isinstance(obj, str):
            obj.encode("utf-8")  # Reject unpaired surrogates accepted by Python's JSON decoder.
        if isinstance(obj, dict):
            for key in obj:
                key.encode("utf-8")
            obj = list(obj.values())
        if isinstance(obj, list):
            return 1 + max((levels(child) for child in obj), default=0)
        return 1

    try:
        return levels(json.loads(raw.decode("utf-8"), parse_constant=reject_constant)) <= available
    except ValueError:
        return False


def cases():
    rows = []
    labels = set()

    def emit(kind, label, obj, expected=None, *, depth=0, span=None):
        # Bytes outside the selected field must not affect its validation.
        raw = encode(obj)
        wire = b"\xffx!" + raw + b"?\x00\xff"
        start, end = span or (3, 3 + len(raw))
        key = f"{kind}-{label}"
        require(key not in labels, f"Repeated case {key}")
        labels.add(key)
        if kind == "skip_value":
            require(extension_fits(raw, depth) == (expected is not None), f"Review JSON case {label}")
            if expected is not None:
                # A valid value must consume exactly its own extent and leave the delimiter.
                expected, end = end, len(wire)
        answer = "-" if expected is None else str(expected)
        rows.append(f"{key} {kind} {wire.hex()} {start} {end} {depth} {answer}\n")

    for name, obj, answer in [("metadata", METADATA, 1000), ("election_parameters", ELECTION, 3)]:
        emit(name, "plain", obj, answer)
        emit(name, "reordered", dict(reversed(obj.items())), answer)
        emit(name, "space", b" \r\n\t" + json.dumps(obj, indent=2).encode() + b"\r\n", answer)
        emit(name, "past", obj, span=(0, 4096))
        emit(name, "reversed", obj, span=(100, 15))
        emit(name, "empty", obj, span=(3, 3))
        emit(name, "tail", json.dumps(obj).encode() + b"x")
        emit(name, "utf8", b'{"z":"\xff"}')
        emit(name, "unknown", obj | {"unrecognized": False})
        for key in obj:
            emit(name, f"omit-{key}", {k: v for k, v in obj.items() if k != key})
            duplicate = json.dumps({key: obj[key]})[:-1] + "," + json.dumps(obj)[1:]
            emit(name, f"repeat-{key}", duplicate.encode())

    for value in [1, 10_001, 2**64 - 1]:
        emit("metadata", f"cadence-{value}", METADATA | {"block_cadence_ms": value}, value)
    for value in [4, 555, (2**64 - 1) // 3]:
        emit("election_parameters", f"epoch-{value}", ELECTION | {"epoch_length_blocks": value}, value)

    for key, values in {
        "block_cadence_ms": [0, -1, 2**64, "1000", 1.5, None],
        "mode": ["npos", None],
        "wire_protocol_version": [0, 2, 2**32 + 1],
        "consensus_fingerprint": ["42" * 32, "0x" + "AB" * 32],
    }.items():
        for i, value in enumerate(values):
            emit("metadata", f"wrong-{key}-{i}", METADATA | {key: value})
    for key, values in {
        "epoch_length_blocks": [0, 1, 2, (2**64 - 1) // 3 + 1],
        "max_validators": [3, 6, 32, 2**32 + 7],
        "epoch_seed": ["00" * 32, "ff" * 31],
        "xor_asset_definition_id": ["7jaUwtjho8A4e9VxyrpYq92Nqpfy"],
        "min_self_bond": ["0", "00", "1.20", "0.0000000001", 123],
        "min_nomination_bond": ["0", "01"],
        "activation_lag_blocks": [0],
        "slashing_delay_blocks": [0, 8],
        "finality_margin_blocks": [0],
        "evidence_horizon_blocks": [0, 6, 2**64 - 1],
    }.items():
        for i, value in enumerate(values):
            emit("election_parameters", f"wrong-{key}-{i}", ELECTION | {key: value})

    emit("skip_value", "empty-object", {}, True, depth=1)
    for n in [0, 1, 28, 29, 30, 31]:
        obj = deepcopy(METADATA)
        obj["sumeragi_context"]["root_scope"]["extra"] = "@"
        extension = b"[" * n + b"true" + b"]" * n
        data = json.dumps(obj).encode().replace(b'"@"', extension)
        # The leaf consumes one of the 30 levels remaining inside root_scope.
        emit("metadata", f"depth-{n}", data, 1000 if n < 30 else None)
        emit("skip_value", f"depth-{n}", extension, True if n < 30 else None, depth=30)
    for i, data in enumerate([
        b"null", b"false", b"true", b"0", b"-0", b"12.1e-09", b"-123E+1", b"\t  1",
        b'""', b'"' + b"x" * 511 + b'"', b"{}", b"[]", b'{ "a": [ -1, 1e3 ] }',
        rb'"\uD834\uDD1E"', rb'"\u0000\f\r\n\t\/\\\""', b'{"a":0,"a":1}',
    ]):
        emit("skip_value", f"value-{i}", data, True, depth=30)
    for i, data in enumerate([
        b"", b"1.", b"-", b"[3,]", b"[,3]", b"01", b"-01", b"1e", b"1E-", b"1e+",
        b"1.e3", b".1", b"trux", b"{}", b"[1,2,}", b"[a]", b'{"x":1,}', b'{"x":}',
        b'{"a" 5}', b'"\n"', rb'"\udfff"', rb'"\ud800"', rb'"\ud800\u1234"',
        rb'"\u000g"', rb'"\u12"', rb'"\x00"',
    ]):
        emit("skip_value", f"bad-{i}", data, depth=0 if data == b"{}" else 30)
    rng = Random(20261214)
    for i in range(48):
        obj = {"sizes": [rng.randrange(0, 1 << 20), rng.choice([None, True, False]), rng.random()],
               "text": "雪♡\t🟢" + " " * i, "child": {"next": [-2.5e34, 9]}}
        data = json.dumps(obj, ensure_ascii=bool(i % 2), separators=(",", ":")).encode()
        emit("skip_value", f"generated-{i}", data, True, depth=30)
        emit("skip_value", f"truncated-{i}", data[:rng.randrange(1, len(data))], depth=30)
    return "".join(rows).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete client or peer export")
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with genesis.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    with tempfile.TemporaryDirectory(prefix="makoto-genesis-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "genesis", source / name, tree)
        output = run_driver(driver, "genesis", tree, cases(), work)
        require(output.splitlines() == TRANSCRIPT, f"Unexpected genesis comparison results\n{output}")
        print(output, end="")


if __name__ == "__main__":
    main()
