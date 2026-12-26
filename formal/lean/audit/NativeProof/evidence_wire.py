"""Check canonical native /3 and /4 certificate bytes against the Rust wire schema.

This standalone audit checks the schema, encoding and bindings to Ofuda entries.
It does not execute Rust, regenerate source goals, evaluate proof rules or extend
the Lean EvidenceRead theorem. Use receipt_identity.py and kamotsu verify for the
source identity and proof replay checks.
"""
import argparse
import json
from pathlib import Path
import re

import evidence_decoder as schema
import receipt_identity as identity


LIMIT = 1 << 20
REQUIRED = {"profile", "base", "id", "goal", "translation", "weights"}
OPTIONAL = {"components", "cuts", "steps", "prepared"}


def production_schema():
    """Read the actual selector and step enums. Refuse changes to the wire layout."""
    module = schema.MODULE.read_text()
    derivation = schema.DERIVATION.read_text()
    schema.source_writer()
    schema.contract_projections()
    cert = schema.CERT
    schema.require(schema.declaration(module, "struct", "Certificate"), cert)
    schema.require(schema.block(module, "impl Certificate {"), schema.ENCODE)
    for line in ('const MAX_EVIDENCE_BYTES: usize = 1 << 20;',
                 f'const PROFILE: &str = "{identity.PROFILE}";',
                 f'const PROFILE_4: &str = "{identity.PROFILE_4}";',
                 f'const CONTIGUOUS: &str = "{identity.CONTIGUOUS}";',
                 f'const GUARDED_PUSH: &str = "{identity.GUARDED_PUSH}";',
                 f'const HOST_EQUALITY: &str = "{identity.HOST_EQUALITY}";',
                 f'const CRYPTO_EQUALITY: &str = "{identity.CRYPTO_EQUALITY}";',
                 f'const CLOSED_CONSTRUCTOR: &str = "{identity.CLOSED_CONSTRUCTOR}";',
                 f'const GUARDED_DATA: &str = "{identity.GUARDED_DATA}";',
                 f'const RECORD_CASES: &str = "{identity.RECORD_CASES}";',
                 f'const FINITE_COLLECTIONS: &str = "{identity.FINITE_COLLECTIONS}";',
                 f'const CONSTRUCTOR_EQUALITY: &str = "{identity.CONSTRUCTOR_EQUALITY}";',
                 f'const RECORD_SEQUENCES: &str = "{identity.RECORD_SEQUENCES}";',
                 f'const FINITE_CONTRACTS: &str = "{identity.FINITE_CONTRACTS}";',
                 f'const CONTRACT_MODELS: &str = "{identity.CONTRACT_MODELS}";',
                 f'const SYMBOLIC_MODELS: &str = "{identity.SYMBOLIC_MODELS}";',
                 f'const CLOSED_STORE: &str = "{identity.CLOSED_STORE}";',
                 f'const RECORD_PATHS: &str = "{identity.RECORD_PATHS}";',
                 f'const STRUCTURAL_WF: &str = "{identity.STRUCTURAL_WF}";',
                 f'const FOLD_STEP: &str = "{identity.FOLD_STEP}";',
                 f'const MAP_CANCEL: &str = "{identity.MAP_CANCEL}";',
                 f'const MAP_UPDATES: &str = "{identity.MAP_UPDATES}";',
                 f'const RECORD_CONCAT: &str = "{identity.RECORD_CONCAT}";',
                 f'const JOINED_READS: &str = "{identity.JOINED_READS}";',
                 f'const BRANCH_READS: &str = "{identity.BRANCH_READS}";',
                 f'const VECTOR_SLICE: &str = "{identity.VECTOR_SLICE}";',
                 f'const FIELD_SLICE: &str = "{identity.FIELD_SLICE}";',
                 f'const FRAME_READS: &str = "{identity.FRAME_READS}";',
                 f'const BIG_INTEGERS: &str = "{identity.BIG_INTEGERS}";',
                 f'const SIGNED_RANGES: &str = "{identity.SIGNED_RANGES}";',
                 f'const OFFSET_FRAMES: &str = "{identity.OFFSET_FRAMES}";'):
        if module.count(line) != 1:
            raise ValueError(f"production identity or size limit changed: {line}")
    attrs = '#[derive(Clone, Copy, Serialize, Deserialize)] #[serde(rename_all = "snake_case")]'
    selectors = schema.declaration(module, "enum", "Translation")
    schema.require(selectors.split("{")[0], attrs + "enum Translation")
    names = [s.strip() for s in schema.inner(selectors).split(",") if s.strip()]
    if not names or not all(re.fullmatch("[A-Z][A-Za-z0-9]*", s) for s in names):
        raise ValueError("unknown translation shape")
    steps = schema.declaration(derivation, "enum", "Step")
    schema.require(steps.split("{")[0], attrs + "pub(super) enum Step")
    kinds = {}
    for line in schema.inner(steps).strip().splitlines():
        m = re.fullmatch(r"\s*([A-Z][A-Za-z0-9]*)(?:\((Translation|u16|i16|u16, u16)\))?,", line)
        if not m:
            raise ValueError(f"unknown proof step {line!r}")
        kinds[schema.snake(m[1])] = m[2]
    # Composite tags and the prepared flag are routing checks after serde decoding.
    check = schema.item(module, "check")
    schema.require(check[check.index("let version ="):check.index("if cert.encode()")], """
        let version = Version::of(g);
        let halves = cert.profile == CONTIGUOUS && version == Version::V4 && cert.prepared;
        let vector_slice = cert.profile == VECTOR_SLICE && version == Version::V4 && cert.prepared;
        let field_slice = cert.profile == FIELD_SLICE && version == Version::V4 && cert.prepared;
        let push = cert.profile == GUARDED_PUSH && version == Version::V4 && cert.prepared;
        let host = cert.profile == HOST_EQUALITY && version == Version::V4 && cert.prepared;
        let crypto = cert.profile == CRYPTO_EQUALITY && version == Version::V4 && cert.prepared;
        let constructor = cert.profile == CLOSED_CONSTRUCTOR && version == Version::V4 && cert.prepared;
        let data = cert.profile == GUARDED_DATA && version == Version::V4 && cert.prepared;
        let records = cert.profile == RECORD_CASES && version == Version::V4 && cert.prepared;
        let finite = cert.profile == FINITE_COLLECTIONS && version == Version::V4 && cert.prepared;
        let equality = cert.profile == CONSTRUCTOR_EQUALITY && version == Version::V4 && cert.prepared;
        let sequences = cert.profile == RECORD_SEQUENCES && version == Version::V4 && cert.prepared;
        let contracts = cert.profile == FINITE_CONTRACTS && version == Version::V4 && cert.prepared;
        let models = cert.profile == CONTRACT_MODELS && version == Version::V4 && cert.prepared;
        let symbolic = cert.profile == SYMBOLIC_MODELS && version == Version::V4 && cert.prepared;
        let closed_store = cert.profile == CLOSED_STORE && version == Version::V4 && cert.prepared;
        let record_paths = cert.profile == RECORD_PATHS && version == Version::V4 && cert.prepared;
        let structural_wf = cert.profile == STRUCTURAL_WF && version == Version::V4 && cert.prepared;
        let fold_step = cert.profile == FOLD_STEP && version == Version::V4 && cert.prepared;
        let map_cancel = cert.profile == MAP_CANCEL && version == Version::V4 && cert.prepared;
        let map_updates = cert.profile == MAP_UPDATES && version == Version::V4 && cert.prepared;
        let record_concat = cert.profile == RECORD_CONCAT && version == Version::V4 && cert.prepared;
        let joined_reads = cert.profile == JOINED_READS && version == Version::V4 && cert.prepared;
        let branch_reads = cert.profile == BRANCH_READS && version == Version::V4 && cert.prepared;
        let frame_reads = cert.profile == FRAME_READS && version == Version::V4 && cert.prepared;
        let big_integers = cert.profile == BIG_INTEGERS && version == Version::V4 && cert.prepared;
        let signed_ranges = cert.profile == SIGNED_RANGES && version == Version::V4 && cert.prepared;
        let offset_frames = cert.profile == OFFSET_FRAMES && version == Version::V4 && cert.prepared;
        if (!contracts && version == Version::V4 && definitions.contract_cases(&obligation.goal))
            || (!models && version == Version::V4 && definitions.contract_models(&obligation.goal))
            || (!halves && !push && !host && !crypto && !constructor && !data && !records && !finite && !equality && !sequences && !contracts && !models && !symbolic && !closed_store && !record_paths && !structural_wf && !fold_step && !map_cancel && !map_updates && !record_concat && !joined_reads && !branch_reads && !vector_slice && !field_slice && !frame_reads && !signed_ranges && !offset_frames && !big_integers && cert.profile != version.profile()) || cert.base != base
            || cert.id != obligation.id || cert.goal != g.bundle.goal_names[i].digest {
            return Err("native evidence does not match the regenerated profile, base or obligation".into(),);
        }""")
    guard = schema.block(check, "if cert.prepared && version != Version::V4 {")
    schema.require(guard, '''if cert.prepared && version != Version::V4 {
        return Err("native goal preparation outside makoto-linear/4".into()); }''')
    # Check the dispatch at the preparation boundary. Source replay alone
    # determines which model hypotheses the regenerated obligation contains.
    schema.require(check[check.index("let selected ="):check.index("} else if halves")], """
        let selected = obligation.for_model_proof(symbolic);
        let obligation = selected.as_ref();
        single_scope(&obligation.goal)?;
        let prepared_goal;
        let goal = if contracts {
            prepared_goal = linear4::prepare_contract_cases(&obligation.goal, definitions)?;
            &prepared_goal
        } else if models {
            prepared_goal = linear4::prepare_contract_models(&obligation.goal, definitions)?;
            &prepared_goal
        } else if symbolic {
            prepared_goal = linear4::prepare_symbolic_models(obligation, definitions)?;
            &prepared_goal
        } else if joined_reads {
            prepared_goal = linear4::prepare_joined_reads(&obligation.goal, definitions)?;
            &prepared_goal
        } else if branch_reads {
            prepared_goal = linear4::prepare_branch_reads(&obligation.goal, definitions)?;
            &prepared_goal
        } else if frame_reads {
            prepared_goal = linear4::prepare_frame_reads(&obligation.goal, definitions)?;
            &prepared_goal
        } else if signed_ranges {
            prepared_goal = linear4::prepare_signed_ranges(&obligation.goal, definitions)?;
            &prepared_goal
        } else if offset_frames {
            prepared_goal = linear4::prepare_offset_frames(&obligation.goal, definitions)?;
            &prepared_goal
    """)
    groups = re.findall(r"else if matches!\(\s*cert\.translation,\s*([\w:\s|]+?)\s*\)\s*\{", check)
    (group,) = [s for s in groups if "|" in s]
    composite = [x.strip().removeprefix("Translation::") for x in group.split("|")]
    if not set(composite) <= set(names):
        raise ValueError("unrecognised component selector")
    return names, composite, kinds


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field {key!r}")
        result[key] = value
    return result


def reject_number(text):
    raise ValueError("expected a decimal integer")


def decode(data):
    # json.loads(bytes) would silently accept other encodings and byte-order marks.
    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                          parse_constant=reject_number, parse_float=reject_number)
    except RecursionError as exc:
        raise ValueError("excessive JSON nesting") from exc


def integer(value, bits, signed=False):
    start = -(1 << (bits - 1)) if signed else 0
    if type(value) is not int or not start <= value < start + (1 << bits):
        raise ValueError(f"invalid {'i' if signed else 'u'}{bits} value")


def require_selector(name, selectors):
    if type(name) is not str or name not in selectors:
        raise ValueError("unknown translation")


def step(value, selectors, kinds):
    if type(value) is str and value in kinds and kinds[value] is None:
        return
    if type(value) is not dict or len(value) != 1:
        raise ValueError("expected an externally tagged step")
    ((tag, payload),) = value.items()
    match kinds.get(tag):
        case "Translation":
            require_selector(payload, selectors)
        case "u16" | "i16" as kind:
            integer(payload, 16, signed=kind == "i16")
        case "u16, u16":
            if type(payload) is not list or len(payload) != 2:
                raise ValueError("expected a step operand pair")
            for v in payload:
                integer(v, 16)
        case _:
            raise ValueError("invalid proof step tag or unexpected payload")


def read(data, selectors, kinds):
    """Typed decode and canonical re-encoding, before replay-specific routing."""
    if len(data) > LIMIT:
        raise ValueError("native evidence exceeds the byte limit")
    obj = decode(data)
    if type(obj) is not dict or not REQUIRED <= obj.keys() <= REQUIRED | OPTIONAL:
        raise ValueError("invalid certificate fields")
    for key in ("profile", "id", "base", "goal"):
        if type(obj[key]) is not str:
            raise ValueError(f"expected a string for {key}")
    for key in ("base", "goal"):
        identity.file_key(obj[key])
    require_selector(obj["translation"], selectors)
    for key in ("steps", "components", "cuts"):
        if key in obj and (type(obj[key]) is not list or not obj[key]):
            raise ValueError(f"invalid or redundant {key}")
    for component in obj.get("components", ()):
        require_selector(component, selectors)
    for cut in obj.get("cuts", ()):
        integer(cut, 32)
    for value in obj.get("steps", ()):
        step(value, selectors, kinds)
    if "prepared" in obj and obj["prepared"] is not True:
        raise ValueError("prepared must be true or absent")
    if type(obj["weights"]) is not list:
        raise ValueError("invalid weights")
    for row in obj["weights"]:
        if type(row) is not list:
            raise ValueError("invalid weight row")
        for weight in row:
            # The certificate field is u64. makoto-base's canonical writer
            # additionally requires as_i64() for every number.
            integer(weight, 64)
            if weight >= 1 << 63:
                raise ValueError("weight exceeds canonical i64 range")
    if identity.canonical(obj) != data:
        raise ValueError("noncanonical evidence bytes")
    return obj


def bind(obj, expected, composite):
    if (not identity.matches_profile(expected[0], obj)
            or (obj["base"], obj["id"], obj["goal"]) != expected[1:]):
        raise ValueError("evidence does not match its profile, base or obligation")
    for key, required in (("steps", obj["translation"] == "tree"),
                          ("cuts", obj["translation"] == "pruned"),
                          ("components", obj["translation"] in composite)):
        if (key in obj) != required:
            raise ValueError(f"unexpected or missing {key} for this translation")
    if not obj["weights"] or any(not row or not any(row) for row in obj["weights"]):
        raise ValueError("an accepted branch needs at least one nonzero weight")


def check_record(data, address, expected, selectors, composite, kinds):
    if identity.tagged("evidence", data) != address:
        raise ValueError(f"wrong evidence bytes for {expected[2]}")
    obj = read(data, selectors, kinds)
    bind(obj, expected, composite)
    return "prepared" in obj


def archive(path, selectors, composite, kinds):
    doc = decode(path.read_bytes())
    identity.native_rules(doc["toolchain"])
    profile = doc["toolchain"]["saniwa_profile"]
    seen = set()
    prepared = 0
    for goal in doc["obligations"]:
        name = goal["id"]
        if goal["status"] != "proved" or name in seen:
            raise ValueError(f"unproved or duplicate obligation {name}")
        seen.add(name)
        address = goal["evidence"]
        p = path.with_suffix(".evidence") / identity.file_key(address)
        with p.open("rb") as stream:
            data = stream.read(LIMIT + 1)
        expected = (profile, doc["base"], name, goal["goal"])
        prepared += int(check_record(data, address, expected, selectors, composite, kinds))
    print(f"{path.name} ({profile}): matched {len(seen)} canonical certificates, {prepared} prepared.")


def controls(names, groups, selectors, composite, kinds):
    """Separate decoding from binding. A wrong goal can have a valid wire encoding."""
    negative = {
        "unknown-field", "unknown-selector", "bad-digest", "uppercase-digest",
        "wrong-weights-type", "negative", "float", "oversized", "above-signed", "max-u64",
        "step-wrong-shape", "step-out-of-range", "bad-cut-width", "empty-cuts",
        "empty-components", "empty-steps", "space", "trailing", "reordered", "duplicate",
        "utf8-escape", "bad-utf8", "null", "too-long", "zero-padded-number",
    } | {"missing-" + key for key in REQUIRED}
    count = 0
    for profile in (identity.PROFILE, identity.PROFILE_4):
        cases = schema.payloads(names, groups, profile)
        raw = cases["direct"][0]
        doc = json.loads(raw)
        expected = (profile, doc["base"], doc["id"], doc["goal"])
        # Some Rust controls are rejected only during rule replay. Their
        # certificates still have to decode as typed values here.
        if not negative <= cases.keys():
            raise ValueError("missing decoder controls")
        for label, (data, _, _) in cases.items():
            try:
                read(data, selectors, kinds)
            except ValueError:
                if label not in negative:
                    raise ValueError(f"typed fixture rejected: {profile} {label}") from None
            else:
                if label in negative:
                    raise ValueError(f"invalid encoding accepted: {profile} {label}")
            count += 1

        # Cover all enum tags, including any not reached by a release.
        for selector in selectors:
            read(identity.canonical(dict(doc, translation=selector)), selectors, kinds)
            count += 1
        wire = json.loads(cases["wire-steps"][0])
        covered = {s if isinstance(s, str) else next(iter(s)) for s in wire["steps"]}
        if covered != kinds.keys():
            raise ValueError("incomplete step coverage")
        for name in ("direct", "wire-steps", "pruned", "components", "max-i64"):
            c = json.loads(cases[name][0])
            if profile == identity.PROFILE_4:
                c["prepared"] = True
            bind(read(identity.canonical(c), selectors, kinds), expected, composite)
            count += 1

        def changed(**edits):
            return identity.canonical(dict(doc, **edits))

        # The size boundary counts UTF-8 bytes. Both encodings would be valid
        # without the cap, including the one that exceeds it by just one byte.
        padding = "x" * (LIMIT - len(raw))
        exact = changed(id=doc["id"] + padding)
        if len(exact) != LIMIT:
            raise ValueError("incorrect byte-limit fixture")
        read(exact, selectors, kinds)
        count += 1
        invalid = [
            changed(id=doc["id"] + padding + "x"),
            raw + raw, raw + b"}", raw + bytes([0xf0, 0x9f]),
            raw.replace("λ".encode(), br"\ud800"), raw.replace(b"[17]", b"[1e1000000000]"),
            raw.replace(b"[17]", b"[NaN]"), raw.decode().encode("utf-16"),
            changed(prepared=False), changed(prepared=1), changed(prepared=None),
            changed(prepared="true"), changed(weights=[[True]]), changed(weights=[[[17]]]),
            changed(steps=[{"specialize": [1, 2, 3]}]), changed(steps=[{"split": -1}]),
            changed(steps=[{"exists": -32769}]), changed(steps=[{"by": "unknown"}]),
            changed(steps=[{"guards": None}]), changed(cuts=[False]), changed(components=[17]),
        ]
        for index, data in enumerate(invalid):
            try:
                read(data, selectors, kinds)
            except ValueError:
                count += 1
                continue
            raise ValueError(f"wire mutation {index} accepted for {profile}")

        mismatches = [cases[k][0] for k in ("wrong-profile", "wrong-base", "wrong-goal", "wrong-id",
                      "unselected-step", "unselected-cut", "missing-cut", "tree-has-parts",
                      "tree-declined", "unused-component", "empty-branches")]
        other = identity.PROFILE if profile == identity.PROFILE_4 else identity.PROFILE_4
        mismatches.extend([changed(profile=other), changed(weights=[[0]])])
        if profile == identity.PROFILE:
            mismatches.append(changed(prepared=True))
        for mode in identity.PREPARED_PROFILES:
            mismatches.extend([changed(profile=mode), changed(profile=mode + "0", prepared=True)])
            data = changed(profile=mode, prepared=True)
            if profile == identity.PROFILE:
                mismatches.append(data)
            else:
                check_record(data, identity.tagged("evidence", data), expected, selectors, composite, kinds)
                count += 1
                for key in ("base", "goal", "id"):
                    wrong = json.loads(cases["wrong-" + key][0])
                    mismatches.append(changed(profile=mode, prepared=True, **{key: wrong[key]}))
        # Exercise both an altered file at the original address and valid
        # addresses of certificates that belong to another obligation.
        pairs = [(changed(weights=[[18]]), identity.tagged("evidence", raw))]
        pairs.extend((data, identity.tagged("evidence", data)) for data in mismatches)
        for index, (data, address) in enumerate(pairs):
            read(data, selectors, kinds)
            try:
                check_record(data, address, expected, selectors, composite, kinds)
            except ValueError:
                count += 1
                continue
            raise ValueError(f"binding mutation {index} accepted for {profile}")
    print(f"Checked {count} encoding and binding controls across {len(selectors)} selectors and {len(kinds)} step tags.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ofuda", type=Path, action="append", default=[])
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if not args.controls and not args.ofuda:
        parser.error("supply --controls or --ofuda FILE")
    names, groups, kinds = production_schema()
    selectors = set(map(schema.snake, names))
    composite = set(map(schema.snake, groups))
    if args.controls:
        controls(names, groups, selectors, composite, kinds)
    for path in args.ofuda:
        archive(path.resolve(strict=True), selectors, composite, kinds)


if __name__ == "__main__":
    main()
