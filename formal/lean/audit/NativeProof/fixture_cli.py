"""CLI compatibility for temporary local release rehearsals and replay of audit fixtures."""
from functools import cache
import subprocess


@cache
def rehearsal_flags(compiler):
    """Older archived compilers predate review policies. Never retry a failed release."""
    help_text = subprocess.check_output([compiler, "--help"], text=True, stderr=subprocess.STDOUT)
    return ("--unreviewed",) if "--unreviewed" in help_text.split() else ()
