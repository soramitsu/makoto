"""Reproduce the Kepler cohort from 32 pinned MAST long-cadence products."""

import csv
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import isfinite
from pathlib import Path
from struct import Struct
from urllib.request import urlopen


SOURCES = Path(__file__).with_name("sources.csv")
OUTPUT = Path(__file__).with_name("series.csv")
SOURCES_SHA256 = "ace21fe3bb14816589e653fe245d40b0759a6af3fd1f2b6be1745a6248d04386"
OUTPUT_SHA256 = "7659e18da0ef01cd19996b7fa21f0c64c895903e71df17eea14d59f23b6ed43d"
MAST = "https://archive.stsci.edu/missions/kepler/lightcurves/"
MIRROR = "https://stpubdata.s3.amazonaws.com/kepler/public/lightcurves/"


def check(data, digest, name):
    actual = sha256(data).hexdigest()
    if actual != digest:
        raise ValueError(f"unexpected SHA-256 for {name}: {actual}")


def fetch(path):
    try:
        with urlopen(MAST + path, timeout=30) as response:
            return response.read()
    except OSError:
        with urlopen(MIRROR + path, timeout=30) as response:
            return response.read()


def series(source):
    code = source["kic"].zfill(9)
    # The pinned FITS tables start after seven 2880-byte blocks. Each row
    # stores TIME, PDCSAP_FLUX and SAP_QUALITY at byte offsets 0, 32 and 40.
    start = 7 * 2880
    row = Struct(">d24xf4xi56x")
    previous = -float("inf")
    values = ["KIC" + source["kic"]]
    quarters = [("q1", "2009166043257", 1639), ("q2", "2009259160929", 4354)]
    for quarter, stamp, n in quarters:
        path = f"{code[:4]}/{code}/kplr{code}-{stamp}_llc.fits"
        data = fetch(path)
        check(data, source[quarter + "_sha256"], path)
        before = len(values)
        for time, flux, quality in row.iter_unpack(data[start : start + row.size * n]):
            if quality == 0 and isfinite(time) and isfinite(flux):
                if time <= previous:
                    raise ValueError(f"unordered time in {path}")
                previous = time
                values.append(str(flux))
        if len(values) - before != int(source[quarter + "_rows"]):
            raise ValueError(f"unexpected row count in {path}")
    return ",".join(values) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify local files offline")
    args = parser.parse_args()
    check(SOURCES.read_bytes(), SOURCES_SHA256, SOURCES)
    if args.check:
        check(OUTPUT.read_bytes(), OUTPUT_SHA256, OUTPUT)
    else:
        with SOURCES.open(encoding="ascii", newline="") as manifest, ThreadPoolExecutor(4) as pool:
            data = "".join(pool.map(series, csv.DictReader(manifest))).encode("ascii")
        check(data, OUTPUT_SHA256, OUTPUT)
        OUTPUT.write_bytes(data)
    print(OUTPUT_SHA256, OUTPUT.name)


if __name__ == "__main__":
    main()
