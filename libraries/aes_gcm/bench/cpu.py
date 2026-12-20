"""CPU-time throughput of aes_gcm seal_into and open_into on 64 KiB chunks.

Runs the bench binary (build it first: kamotsu --package bench build) once per mode
and repetition, interleaved, and reads each child's user + system CPU time from
wait4. Per repetition:

  overhead = CPU of a run with 0 chunks (start-up and buffer set-up)
  seal     = (CPU of mode 1 with C chunks - overhead) / C
  open     = (CPU of mode 2 with C chunks - overhead - seal) / C   (mode 2 seals once)

and prints the median of each over the repetitions, in ms per 64 KiB and MiB/s.
CPU time, unlike wall time, is not inflated by waiting for a core on a loaded host.

Usage: python3.12 -B bench/cpu.py [--chunks 8] [--reps 5] [--binary PATH]
"""
import argparse
import os
import statistics
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def cpu_seconds(binary, data):
    p = subprocess.Popen([str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL)
    p.stdin.write(data)
    p.stdin.close()
    out = p.stdout.read()
    p.stdout.close()
    _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode != 0:
        raise SystemExit(f"bench exited with {p.returncode} for input {data.hex()}: {out!r}")
    return usage.ru_utime + usage.ru_stime


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--chunks", type=int, default=8)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--binary", type=Path, default=HERE / "target/debug/aes_gcm_bench")
    args = ap.parse_args()
    c = args.chunks
    seals, opens, overheads = [], [], []
    for _ in range(args.reps):
        overhead = cpu_seconds(args.binary, bytes([0, 1, 0]))
        seal_total = cpu_seconds(args.binary, bytes([c, 1, 1]))
        open_total = cpu_seconds(args.binary, bytes([c, 1, 2]))
        seal = (seal_total - overhead) / c
        opened = (open_total - overhead - seal) / c
        overheads.append(overhead)
        seals.append(seal)
        opens.append(opened)
    mib = 65536 / (1024 * 1024)
    for name, xs in (("seal_into", seals), ("open_into", opens)):
        m = statistics.median(xs)
        runs = ", ".join(f"{x * 1000:.2f}" for x in xs)
        print(f"{name}: {m * 1000:.2f} ms CPU per 64 KiB, {mib / m:.1f} MiB/s (runs: {runs} ms)")
    print(f"start-up overhead: {statistics.median(overheads) * 1000:.2f} ms CPU (median); "
          f"{c} chunks per run, {args.reps} repetitions; load average {os.getloadavg()[0]:.0f}")


if __name__ == "__main__":
    main()
