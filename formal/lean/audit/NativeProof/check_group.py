"""Run independent audit commands within a stage, reporting all failed checks."""
from concurrent.futures import ThreadPoolExecutor
import os
import shlex
import subprocess
import sys


def check(command):
    print(f"Checking {command}", flush=True)
    return subprocess.run(shlex.split(command), stdin=subprocess.DEVNULL).returncode


if __name__ == "__main__":
    jobs = int(os.environ.get("MAKOTO_AUDIT_JOBS", "1"))
    commands = [s.strip() for s in sys.stdin if s.strip() and not s.lstrip().startswith("#")]
    if not commands:
        raise SystemExit("Empty audit stage")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failed = [cmd for cmd, rc in zip(commands, pool.map(check, commands), strict=True) if rc]
    if failed:
        raise SystemExit("Failed checks:\n" + "\n".join(failed))
    print(f"Passed {len(commands)} audit commands.", flush=True)
