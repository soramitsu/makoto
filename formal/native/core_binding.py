"""Bind an audited Core fragment with qualified names for function and specification calls."""

import hashlib
import json


def qualified_calls(core, value, *, source_locations=True):
    """Resolve the two Core call encodings while leaving operands, contracts and source spans intact."""
    if isinstance(value, list):
        return [qualified_calls(core, item, source_locations=source_locations) for item in value]
    if not isinstance(value, dict):
        return value
    result = {key: qualified_calls(core, item, source_locations=source_locations)
              for key, item in value.items()}
    if not source_locations and isinstance(location := value.get("span"), dict):
        if set(location) != {"file", "lo", "hi"} or any(type(v) is not int for v in location.values()):
            raise ValueError("unrecognized Core source location")
        result["span"] = "source location"
    call = value.get("Call")
    if isinstance(call, list):
        index = call[0] if call else None
        if type(index) is not int or not 0 <= index < len(core["spec_fns"]):
            raise ValueError("invalid Core specification call")
        result["Call"] = [core["spec_fns"][index]["name"], *result["Call"][1:]]
    elif isinstance(call, dict) and isinstance(call.get("callee"), dict) and "Fn" in call["callee"]:
        index = call["callee"]["Fn"]
        if type(index) is not int or not 0 <= index < len(core["fns"]):
            raise ValueError("invalid Core function call")
        result["Call"]["callee"]["Fn"] = core["fns"][index]["name"]
    return result


def binding_digest(core, fragment, *, source_locations=True):
    for table in ("fns", "spec_fns"):
        names = [(f["name"]["module"], f["name"]["name"]) for f in core[table]]
        if len(set(names)) != len(names):
            raise ValueError(f"ambiguous qualified names in {table}")
    data = json.dumps(qualified_calls(core, fragment, source_locations=source_locations), sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()
