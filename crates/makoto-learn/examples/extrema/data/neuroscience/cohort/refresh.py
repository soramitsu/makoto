"""Regenerate the 20 C3 recordings from PhysioNet EEGMMIDB 1.0.0."""

import argparse
import hashlib
import struct
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen

ROOT = "https://physionet.org/files/eegmmidb/1.0.0/"
INPUTS = Path(__file__).with_name("inputs.sha256")
CSV = Path(__file__).with_name("series.csv")
CSV_SHA256 = "d7328ab00a93446711d741a5253288ac134fa99f4595ee0bf89dd441e78b7fa7"


def verify(name, data, expected):
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{name} SHA-256 mismatch: {actual}")


def fetch(line):
    digest, path = line.split()
    with urlopen(ROOT + path, timeout=45) as response:
        edf = response.read()
    verify(path, edf, digest)

    # Fixed layout of these EDF+ files. Signal 8 is C3. The annotation
    # channel adds 80 signed words to the stride between one-second records.
    signals = int(edf[252:256])

    def field(index, offset, width=8):
        start = 256 + signals * offset + index * width
        return edf[start : start + width].decode("ascii").strip()

    samples = [int(field(i, 216)) for i in range(signals)]
    if samples != [160] * 64 + [80] or int(edf[244:252]) != 1 or int(edf[236:244]) < 60:
        raise ValueError(f"Unexpected timing in {path}")
    limits = [int(field(8, offset)) for offset in (104, 112, 120, 128)]
    if field(8, 0, 16) != "C3.." or field(8, 96) != "uV" or limits[:2] != limits[2:]:
        raise ValueError(f"Unexpected C3 calibration in {path}")

    start = int(edf[184:192]) + 2 * sum(samples[:8])
    stride = 2 * sum(samples)
    row = [path.split("/")[0]]
    for second in range(60):
        values = struct.unpack_from("<160h", edf, start + second * stride)
        row.extend(map(str, values))
    return ",".join(row) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify the CSV offline")
    args = parser.parse_args()
    if args.check:
        verify(CSV.name, CSV.read_bytes(), CSV_SHA256)
    else:
        sources = INPUTS.read_text(encoding="ascii").splitlines()
        with ThreadPoolExecutor(max_workers=3) as pool:
            data = "".join(pool.map(fetch, sources)).encode("ascii")
        verify(CSV.name, data, CSV_SHA256)
        CSV.write_bytes(data)
    print(f"{CSV_SHA256}  {CSV.name}")


if __name__ == "__main__":
    main()
