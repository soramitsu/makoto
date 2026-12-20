#!/opt/homebrew/bin/python3.12
"""Interop: Node's built-in WebSocket client against the Makoto server (loopback).

usage: node_interop.py PATH_TO_SERVER_BINARY [MODE]

Starts the server for the scenarios in node_client.mjs (MODE 1: the server echoes
in 7-byte fragments, so Node reassembles; MODE 4: actix_web reads the request and
writes the 101, then hands over to ws_io), runs Node, and checks Node's verdicts and
the server's line for each connection.
"""
import json
import os
import subprocess
import sys

NODE = "/opt/homebrew/bin/node"
HERE = os.path.dirname(os.path.abspath(__file__))

# Server line expected per scenario (after "conn I ").
EXPECT = [
    ("text-echo", "close 1000 6 msgs 26"),
    ("binary-echo", "close 4001 9 msgs 7"),
    ("many-messages", "close 1000 2 msgs 300"),
    ("close-without-status", "close 0 0 msgs 1"),
    ("frame-over-limit", "error -9 sent 1009 msgs 0 len 0"),
]


def main():
    binary = sys.argv[1]
    mode = sys.argv[2] if len(sys.argv) > 2 else "0"
    proc = subprocess.Popen([binary, str(len(EXPECT)), "0", mode], stdout=subprocess.PIPE, text=True)
    first = proc.stdout.readline().strip()
    assert first.startswith("port "), first
    port = first.split()[1]
    node = subprocess.run([NODE, os.path.join(HERE, "node_client.mjs"), port],
                          capture_output=True, text=True, timeout=300)
    results = [json.loads(line) for line in node.stdout.splitlines() if line.startswith("{")]
    lines = [proc.stdout.readline().strip() for _ in EXPECT]
    tail = proc.stdout.read()
    proc.wait(timeout=30)
    failures = 0
    for i, (name, want) in enumerate(EXPECT):
        r = next((x for x in results if x["name"] == name), None)
        node_ok = r is not None and r["ok"]
        line_ok = lines[i] == "conn %d %s" % (i, want)
        if not (node_ok and line_ok):
            failures += 1
            print("FAIL", name, r, repr(lines[i]), "expected", repr(want))
    if node.stderr.strip():
        print("node stderr:", node.stderr.strip()[:2000])
    print("node interop mode %s: %d scenarios, %d failures, server exit %d (%s)" % (
        mode, len(EXPECT), failures, proc.returncode, tail.strip()))
    sys.exit(1 if failures or proc.returncode != 0 or node.returncode != 0 else 0)


if __name__ == "__main__":
    main()
