"""Prove the public literal codec, its private validation cache and closed entry points."""

from core_closed import run as closed
from literal_cache import run as cached_formatter
from literal_io import run as public_operations
from macho import require
from package_closed import PackageCalls

from package_closed_mutations import check as reject_bad_loans


def run(image, core, out):
    operations = public_operations(image, core, out / "public")
    helper = cached_formatter(image, core, out / "cache")
    for row in operations:
        row["requires_entries"] = ["literal::prefix_crc", "simdutf8::valid_utf8"]
        if row["name"] == "literal::format":
            row["cache_helper"] = helper
            row["cache_helper_total"] = True

    class WithCache(PackageCalls):
        helper_total = True

    callees = {r["name"] for r in operations} | {"literal::prefix_crc"}
    fixtures = {
        "literal::" + f["name"]["name"] for f in core["fns"]
        if f["name"]["module"] == "literal" and f["test"]
    }
    require(len(fixtures) == 3, "missing closed literal entries")
    rows = closed(image, core, out / "closed", callees, names=fixtures, call_model=WithCache)
    require(all(not row["excluded_paths"] for row in rows), "unsupported reachable literal fixture path")
    require(reject_bad_loans(image, core, literals_only=True) == 2,
            "missing literal fixture loan controls")
    for row in rows:
        if row["name"] in ("literal::literal_roundtrip_and_capacity", "literal::literal_spelling_and_invalid_text"):
            row["mutation_checks"] = 1
    return [*operations, *rows]
