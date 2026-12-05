"""Transfer executable proof obligations across an example-only change to the checked library Core."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def example_semantics(example):
    def without_locations(value):
        if isinstance(value, list):
            return [without_locations(item) for item in value]
        if not isinstance(value, dict):
            return value
        if "span" in value:
            span = value["span"]
            require(isinstance(span, dict) and set(span) == {"file", "lo", "hi"}
                    and all(type(v) is int and v >= 0 for v in span.values()) and span["lo"] <= span["hi"],
                    "invalid example location")
        return {k:without_locations(v) for k, v in value.items() if k != "span"}

    name = example["name"]
    require(set(name) == {"module", "name"} and re.fullmatch(r"@example[0-9]+", name["name"]),
            "expected compiler-numbered example")
    return encoded({**without_locations(example), "name":name["module"]})


def compare_core(reference, candidate):
    fixed = {"fns", "types", "spec_fns", "lemmas", "entry", "files", "package"}
    require(set(reference) == set(candidate) == fixed | {"consts", "examples"}, "unreviewed Core table")
    for key in sorted(fixed):
        require(encoded(reference[key]) == encoded(candidate[key]), f"changed executable Core or contract: {key}")
    # Named constant values at all uses are already inlined in the tables above.
    def constants(core):
        items = {(v["name"]["module"], v["name"]["name"]):v for v in core["consts"]}
        require(len(items) == len(core["consts"]), "duplicate constant")
        return items

    old, new = constants(reference), constants(candidate)
    require(old.keys() <= new.keys() and all(encoded(new[k]) == encoded(v) for k, v in old.items()),
            "changed existing constant")
    added_constants = sorted(new.keys() - old.keys())
    require(all(new[k]["public"] is False for k in added_constants), "changed public constants")
    before, after = (Counter(example_semantics(e) for e in c["examples"]) for c in (reference, candidate))
    require(before <= after, "removed or changed source example")
    return {"identical_tables":sorted(fixed), "identical_function_records":len(reference["fns"]),
            "identical_specification_functions":len(reference["spec_fns"]), "existing_examples":sum(before.values()),
            "added_examples":sum((after-before).values()), "added_private_constants":["::".join(k) for k in added_constants]}


def check(reference_image, reference_core, imagefile, corefile):
    old_core, new_core = reference_core.read_bytes(), corefile.read_bytes()
    first, second = json.loads(old_core), json.loads(new_core)
    result = compare_core(first, second)
    image = Image(reference_image)
    require(imagefile.read_bytes() == image.data, "linked library bytes differ")
    entries = image.core_entries(first)
    require(image.core_entries(second) == entries, "Core-to-library entries differ")
    return {**result, "reference_core_sha256":sha(old_core), "core_sha256":sha(new_core),
            "image_sha256":sha(image.data), "linked_core_entries":len(entries),
            "linked_generated_entries":len(image.starts)-len(entries),
            "claim":"the same executable code, data, bindings, ABI, Core functions, specifications and diagnostic spans; previously established native properties retain their original domains"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("reference_image", "reference_core", "image", "core", "out"):
        parser.add_argument(key, type=Path)
    a = parser.parse_args()
    result = check(a.reference_image, a.reference_core, a.image, a.core)
    write_json(a.out, result)
    print(result["linked_core_entries"], "identical linked Core entries")
