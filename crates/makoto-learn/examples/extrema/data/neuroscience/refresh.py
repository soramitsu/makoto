"""Reproduce eeg.csv from the pinned PhysioNet EDF+ recording using Python 3."""

import argparse
import hashlib
import struct
from pathlib import Path
from urllib.request import urlopen

URL = "https://physionet.org/files/eegmmidb/1.0.0/S001/S001R01.edf"
EDF_SHA256 = "4743b736131a7e147c150e8b37711029b6cda5e356c4b3e8261a03cdcaaf8b0c"
CSV_SHA256 = "b29e639b3624c09b2eaa717b17bd9fb4f3667c25c04f1cf72aa30b86a15cc70e"
CSV = Path(__file__).with_name("eeg.csv")


def verify(data, expected):
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"Expected SHA-256 {expected}, got {actual}")


def extract(edf):
    verify(edf, EDF_SHA256)
    header = int(edf[184:192])
    signals = int(edf[252:256])

    # EDF groups the header fields by property, then by signal.
    def field(i, offset, width=8):
        start = 256 + signals * offset + i * width
        return edf[start : start + width].decode("ascii").strip()

    samples = [int(field(i, 216)) for i in range(signals)]
    record_bytes = 2 * sum(samples)  # Include the annotation channel in the stride.
    offsets = []
    for i, label in [(8, "C3.."), (10, "Cz.."), (12, "C4..")]:
        limits = [int(field(i, k)) for k in (104, 112, 120, 128)]
        if field(i, 0, 16) != label or samples[i] != 160 or int(edf[244:252]) != 1:
            raise ValueError(f"Unexpected EDF layout for {label}")
        if field(i, 96) != "uV" or limits[:2] != limits[2:]:
            raise ValueError(f"Expected one microvolt per digital unit for {label}")
        offsets.append(2 * sum(samples[:i]))

    lines = ["sample,c3_uv,cz_uv,c4_uv\n"]
    for second in range(60):
        start = header + second * record_bytes
        channels = [struct.unpack_from("<160h", edf, start + off) for off in offsets]
        for j, (c3, cz, c4) in enumerate(zip(*channels)):
            lines.append(f"{second * 160 + j},{c3},{cz},{c4}\n")
    return "".join(lines).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the CSV offline")
    args = parser.parse_args()
    if args.check:
        verify(CSV.read_bytes(), CSV_SHA256)
    else:
        with urlopen(URL, timeout=30) as response:
            data = extract(response.read())
        verify(data, CSV_SHA256)
        CSV.write_bytes(data)
    print(f"{CSV_SHA256}  {CSV.name}")


if __name__ == "__main__":
    main()
