"""Check that corrupting a decimal writer or its short-buffer test reopens the expected goals."""
from libraries.studies.qualification import check_source_edits

# Keep the type and control flow well formed. A parse error or a different
# obligation inventory cannot substitute for refusing the changed arithmetic.
CONTROLS = [
    ("divide", "48 + (last % 10)", "47 + (last % 10)", ["s26.postcondition.2"]),
    ("unsigned", "out[end] = qr.digit;", "out[at] = qr.digit;", ["s40.precondition.3", "s40.precondition.4"]),
    ("format_magnitude", "out[at] = 45;", "out[at] = 46;", ["s27.postcondition.2"]),
    ("format_i128", "if low == 0 { 1 }", "if low == 0 { 0 }",
     ["s20.precondition.1", "s21.postcondition.1"]),
    ("unsigned", "limit - 1, qr.high", "limit - 0, qr.high",
     ["s27.termination.1", "s35.assert.1", "s43.postcondition.1"]),
    ("limb_extremes_and_capacity_failure", "short_write == None", "short_write != None", ["s20.assert.1"]),
]


def check_decimal(tool, package, env, report):
    controls = [("itoa", item, before, after, *suffixes) for item, before, after, suffixes in CONTROLS]
    check_source_edits(tool, package, env, report, controls)
