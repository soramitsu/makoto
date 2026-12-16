"""Bind the 997 additional collection proofs to both original Ukehi bundles."""
import hashlib
from pathlib import Path
import re

from kvstore_decrease import LOOKUP, WRITES
from linked_goals import family_proofs, fill_theorems

HERE = Path(__file__).resolve().parent
TABLES = {"table_hit", "table_miss", "table_equal", "pushed_table", "replaced_table", "erase_table"}
LEMMAS = TABLES | {
    "include_zero", "include_step", "valid_zero", "valid_last", "distinct_hash",
    "lookup_other", "absent_step", "lookup_missing", "prefix_has", "lookup_found",
    "valid_empty_buckets", "fold_equal", "valid_step", "valid_equal", "equal_cell",
    "fold_before_push", "valid_before_push", "pushed_chain", "fold_other_insert",
    "untouched_cell", "untouched_chain", "later_chain", "replaced_chain", "erase_length",
    "erase_before", "erase_after", "erase_absent", "fold_remove_other", "keep_prefix",
    "erase_prefix", "erase_level",
}
# The same ten table conclusions are already in StoreLookup and StoreWrites.
# Only their intermediate obligations belong to this selection.
PRIOR = {name for name in (*LOOKUP, *WRITES) if "#d.lemma." in name}
INVENTORIES = {
    "makoto_collections": "f44146a80bb95c8e51e0f2831c630e6961f6d619587eabfae8d7269e8e4ab641",
    "kvstore": "08093e8cc541cd1ca23c5d516b18ef7d1b18c62c0d39c07ccb59ac30136aebc1",
}
PARTS = (
    "ValidityLemmas", "LookupLemmas", "PushLemmas", "ReplaceLemmas", "EraseLemmas",
    "PrefixLemmas", "TableSearch", "TableEqual", "TablePush", "TableReplace", "TableErase",
)


def lemma_goals(directory, package, goals):
    """Use the already digest-checked propositions, in package order."""
    items = {f"collections::{item}" for item in LEMMAS}
    selected = {}
    digest = hashlib.sha256()
    for row in (directory / "inventory.tsv").read_bytes().splitlines(keepends=True):
        name = row.decode().split("\t", 1)[0]
        if name.partition("#")[0] in items and name not in PRIOR:
            digest.update(row)
            selected[name] = goals[name]
    if digest.hexdigest() != INVENTORIES[package]:
        raise ValueError(f"review the changed {package} lemma inventory")
    return selected


def lemma_proofs(goals, templates=HERE):
    # The 272 table accesses use one proof script. Each instance still gets
    # the complete proposition (including branch hypotheses), a separate
    # declaration and a check of its axioms in its own namespace.
    template = templates / "CollectionTableRange.lean.inc"
    explicit, ranges = {}, []
    for name, (kind, statement) in goals.items():
        match = re.fullmatch(r"collections::(\w+)#(d|s\d+)\.spec_wf\.(\d+)", name)
        if kind == "spec_wf" and match and match[1] in TABLES:
            namespace = "NativeProof.CollectionRange." + "_".join(match.groups())
            proof = fill_theorems(template, {"bounds": statement})
            ranges.append(f"namespace {namespace}\n{proof}\nend {namespace}\n")
        else:
            explicit[name] = kind, statement
    ranges.append(family_proofs(explicit, templates, "Collection", PARTS))
    return "\n".join(ranges)
