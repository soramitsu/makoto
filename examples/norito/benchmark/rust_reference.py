"""Compatibility adapter for callers of the native Rust identity checker."""
import json
from pathlib import Path
import subprocess


def _reference(*args):
    proc = subprocess.run([Path(__file__).with_suffix(".sh"), *args],
                          capture_output=True, text=True)
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or "Rust reference check failed")
    return proc.stdout.strip()


def rust_sources(iroha):
    return _reference("sources", iroha)


def checkout_id(iroha):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=iroha, text=True).strip()


def check_reference(build_log, iroha, rlib):
    return json.loads(_reference("check", build_log, iroha, rlib))
