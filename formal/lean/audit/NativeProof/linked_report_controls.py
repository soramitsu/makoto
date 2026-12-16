"""Exercise coverage report rejection on the actual observed inventory."""
from receipt_identity import CLOSED_STORE, PROFILE_4, canonical


def exercise(report, check):
    rejected = 0

    def reject(edit, message):
        nonlocal rejected
        try:
            check(edit if isinstance(edit, bytes) else canonical(edit))
        except ValueError as exc:
            if message not in str(exc):
                raise
            rejected += 1
        else:
            raise ValueError(f"accepted changed coverage, expected {message!r}")

    first, second, *tail = report["obligations"]
    for key, value in (
        ("package", "other"), ("profile", "makoto-linear/3"),
        ("base", report["source_tree"]), ("source_tree", report["base"]),
        ("replayed", report["total"] - 1), ("total", report["total"] + 1),
        ("open", 1), ("open", False), ("open_reasons", {"unsupported": 1}),
        ("definition_admission_error", "unsupported"),
        ("unadmitted_definitions", ["unverified"]), ("generic_items", [{}]),
    ):
        reject(dict(report, **{key: value}), f"coverage mismatch for {key}")

    def change_row(**edits):
        return dict(report, obligations=[dict(first, **edits), second, *tail])

    reject(change_row(replayed=False), "incomplete native replay")
    reject(change_row(replayed=1), "incomplete native replay")
    reject(change_row(open_reason="unsupported"), "incomplete native replay")
    reject(change_row(evidence_profile=None), "unexpected evidence profile")
    reject(change_row(evidence_profile="makoto-linear/3"), "unexpected evidence profile")
    reject(change_row(translation=None), "unknown translation")
    reject(change_row(translation="invented"), "unknown translation")
    # Every name is legal and the totals still match. Neither change
    # represents the rule that replayed for this particular goal.
    other = CLOSED_STORE if first["evidence_profile"] == PROFILE_4 else PROFILE_4
    reject(change_row(evidence_profile=other), "changed replay rules")
    rows = report["obligations"].copy()
    i = next(i for i, row in enumerate(rows) if row["translation"] != first["translation"])
    rows[0] = dict(first, translation=rows[i]["translation"])
    rows[i] = dict(rows[i], translation=first["translation"])
    reject(dict(report, obligations=rows), "changed replay rules")
    reject(change_row(goal_digest=report["base"]), "coverage differs")
    reject(change_row(**{"class": "other"}), "coverage differs")
    reject(change_row(id=second["id"]), "coverage differs")
    reject(change_row(extra=True), "unexpected fields")
    reject(dict(report, obligations=[second, first, *tail]), "coverage differs")
    reject(dict(report, obligations=[first, *tail]), "wrong coverage row count")
    reject(dict(report, translation_counts={}), "translation_counts disagree")
    reject(dict(report, extra=True), "unexpected coverage fields")
    original = canonical(report)
    reject(b'{"open":0,' + original[1:], "duplicate JSON field")
    reject(original.replace(b'"replayed":true', b'"replayed":false,"replayed":true', 1), "duplicate JSON field")
    if check(original) != report:
        raise ValueError("coverage controls changed the original report")
    print(f"Rejected {rejected} changes to the {report['package']} coverage report.")
