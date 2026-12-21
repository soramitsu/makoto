"""CLI compatibility for temporary local release rehearsals and replay of audit fixtures."""
from functools import cache
import os
import subprocess


def lean_environment(lean_bin, *module_paths):
    """Use the selected Lean for leanchecker's child process outside the project."""
    return dict(os.environ, PATH=os.pathsep.join([str(lean_bin), *os.get_exec_path()]),
                LEAN_PATH=os.pathsep.join(map(str, module_paths)))


@cache
def rehearsal_flags(compiler):
    """Older archived compilers predate review policies. Never retry a failed release."""
    help_text = subprocess.check_output([compiler, "--help"], text=True, stderr=subprocess.STDOUT)
    return ("--unreviewed",) if "--unreviewed" in help_text.split() else ()
