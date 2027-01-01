"""Identify the archived Rust controls that extend the capacity shortcut.

Each value is the digest of one complete selfcheck.rs. LOCAL writes the totals
back once per call. DIFFERENCE also checks maintenance by guarded subtraction.
DELTA also defers two maintenance fields and uses the same batch bound.
driver/reference.mkt holds the maintained references for fresh comparisons.
"""

LOCAL = "681b3a87034dca3726ec756bb4078c6d2aa73d23a4e02562169d760c1f9d1a86"
DIFFERENCE = "daf7111b9264c2aa776d48c627c2cc09eda4fd20ab6c43125f7659c212b8accb"
DELTA = "ad6a94453f33f7cfb43b249a6881f3089f96d6b8b6fd8b588673344083c49311"
