#!/usr/bin/env python3.12
"""Timing of p256 verification and signing through the conformance driver.

Each sample is a fresh driver process running `count` operations on the RFC 6979 A.2.5
key and signature. Two clocks are reported per operation: the driver's own wall clock
(os_steady_ms around the loop) and the child's user+system CPU time from wait4, less the
CPU time of a process that runs zero operations. The median over the samples is printed.
Build the driver with `kamotsu --package libraries/p256/conformance build --release
--unreviewed` (release C, proved checks erased) and pass target/release/p256_conformance.
"""

import argparse
import hashlib
import os
import statistics
import subprocess

D = "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721"
U = ("0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"
     "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299")
R = "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"
S = "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"
H = hashlib.sha256(b"sample").hexdigest()


def sample(driver, line):
    proc = subprocess.Popen([driver], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    out, _ = proc.communicate((line + "\n").encode())
    _, _, usage = os.wait4(proc.pid, 0) if proc.returncode is None else (0, 0, None)
    return out.decode().split(), usage


def run(driver, line):
    proc = subprocess.Popen([driver], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    proc.stdin.write((line + "\n").encode())
    proc.stdin.close()
    out = proc.stdout.read().decode().split()
    _, status, usage = os.wait4(proc.pid, 0)
    assert status == 0, status
    return out, usage.ru_utime + usage.ru_stime


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    ap.add_argument("--samples", type=int, default=31)
    ap.add_argument("--count", type=int, default=400)
    args = ap.parse_args()
    cnt = "%08x" % args.count
    ops = {
        "verify_prehashed": "B %s %s %s %s %s" % (cnt, U, H, R, S),
        "sign_prehashed_rfc6979": "T %s %s %s" % (cnt, D, H),
    }
    base = []
    for _ in range(args.samples):
        _, cpu = run(args.driver, "B 00000000 %s %s %s %s" % (U, H, R, S))
        base.append(cpu)
    base_cpu = statistics.median(base)
    print("load average at start: %.1f %.1f %.1f" % os.getloadavg())
    for name, line in ops.items():
        walls, cpus = [], []
        for _ in range(args.samples):
            out, cpu = run(args.driver, line)
            assert out[1] == str(args.count), out
            walls.append(int(out[0]) * 1000.0 / args.count)
            cpus.append((cpu - base_cpu) * 1e6 / args.count)
        print("%-24s median wall %7.1f us  median cpu %7.1f us  (min cpu %.1f, max cpu %.1f; %d samples x %d ops)"
              % (name, statistics.median(walls), statistics.median(cpus), min(cpus), max(cpus),
                 args.samples, args.count))
    print("load average at end: %.1f %.1f %.1f" % os.getloadavg())


if __name__ == "__main__":
    main()
