"""Run independent audit commands within a stage, reporting all failed checks."""
from concurrent.futures import ThreadPoolExecutor
import os
import shlex
import subprocess
import sys
from threading import Lock


output = Lock()


def report(message):
    # Keep each marker and its newline together even with unbuffered stdout.
    with output:
        print(message, flush=True)


def check(command):
    report(f"Checking {command}")
    try:
        status = subprocess.run(shlex.split(command), stdin=subprocess.DEVNULL).returncode
    except (OSError, ValueError) as error:
        report(f"Could not start {command} ({error})")
        return False
    # Record completion in the worker. The ordered results iterator can
    # otherwise hide completed checks behind a long-running earlier command.
    outcome = "Passed" if status == 0 else f"Failed (status {status})"
    report(f"{outcome} {command}")
    return status == 0


if __name__ == "__main__":
    jobs = int(os.environ.get("MAKOTO_AUDIT_JOBS", "1"))
    commands = [s.strip() for s in sys.stdin if s.strip() and not s.lstrip().startswith("#")]
    if not commands:
        raise SystemExit("Empty audit stage")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failed = [cmd for cmd, ok in zip(commands, pool.map(check, commands), strict=True) if not ok]
    if failed:
        raise SystemExit("Failed checks:\n" + "\n".join(failed))
    print(f"Passed {len(commands)} audit commands.", flush=True)
