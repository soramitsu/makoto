"""Check the remaining release Unit fixtures, including stack-local data and ABI restoration."""
from core_closed import CASES, run as closed
from package_closed import NAMES, PackageCalls, text_fixture


def run(image, core, out, available):
    names = {n for n in CASES | NAMES if not n.startswith("literal::")}
    names.update(("main::main", "payload::boolean_and_character_payloads","payload::signed_and_nonzero_payloads",
                  "encoder::unfinished_fields_and_failed_writes_cannot_seal"))
    rows = closed(image, core, out / "units", available, names=names, call_model=PackageCalls)
    return [*rows, text_fixture(image,core,out,available,release=True)]
