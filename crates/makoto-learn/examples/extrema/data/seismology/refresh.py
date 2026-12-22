"""Rebuild parkfield.csv from the three USGS SMC files, or check it offline."""

import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import Request, urlopen

BASE = "https://ca.water.usgs.gov/nsmp/20040928_1715/corrected/"
# CSV order is north, east, up. The instrument recorded north, up, east.
CHANNELS = [
    ("0722a_a.smc", "0bdc0bbd01b98623387536db956a94d951afe12de4b718324e304b9064e4b541"),
    ("0722c_a.smc", "98cdaec90fcf1964f60d163c0cfb966d8fa6bd734dd5c96351655f4677aff25a"),
    ("0722b_a.smc", "d27e65a176a33afd1b8e29b8b5330e958dd2106bcdf802135ddd2a82a61cff9c"),
]
CSV = Path(__file__).with_name("parkfield.csv")
CSV_SHA256 = "027a7bed96faa9ef404a63b4062b61c2712cadf6abc17f88d1aeaffdb6bec371"


def verify(name, data, expected):
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f"{name} SHA-256 mismatch: {digest}")


def channel(name, digest):
    headers = {"User-Agent": "makoto-learn/0.1 (seismology example dataset refresh)"}
    with urlopen(Request(BASE + name, headers=headers), timeout=30) as response:
        source = response.read()
    verify(name, source, digest)
    lines = source.decode("ascii").splitlines()
    # SMC has 11 text, 6 integer, 10 real and a variable number of comment lines.
    integers = list(map(int, " ".join(lines[11:17]).split()))
    rate = float(lines[17].split()[1])
    if integers[1:7] != [2004, 272, 17, 15, 55, 0] or rate != 200:
        raise ValueError(f"Unexpected start time or sample rate in {name}")
    # Fixed-width fields can touch at a minus sign. Preserve the numeric text.
    values = [
        line[i : i + 10].strip()
        for line in lines[27 + integers[15] :]
        for i in range(0, len(line), 10)
    ]
    if len(values) != integers[16] or len(values) != 8200:
        raise ValueError(f"Unexpected sample count in {name}")
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify local CSV only")
    if parser.parse_args().check:
        verify(CSV.name, CSV.read_bytes(), CSV_SHA256)
        return
    columns = [channel(*item) for item in CHANNELS]
    rows = ["time_s,north_cm_s2,east_cm_s2,up_cm_s2"]
    for i, values in enumerate(zip(*columns)):
        rows.append(f"{i / 200:.3f}," + ",".join(values))
    data = ("\n".join(rows) + "\n").encode("ascii")
    verify(CSV.name, data, CSV_SHA256)
    CSV.write_bytes(data)


if __name__ == "__main__":
    main()
