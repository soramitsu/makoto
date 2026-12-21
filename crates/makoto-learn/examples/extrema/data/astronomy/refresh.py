"""Reproduce kepler.csv from the two pinned Kepler DR25 long-cadence files."""

from argparse import ArgumentParser
from hashlib import sha256
from math import isfinite
from pathlib import Path
from struct import Struct
from urllib.request import urlopen


BASE = "https://archive.stsci.edu/missions/kepler/lightcurves/0114/011446443/"
FILES = [
    ("2009166043257", 1639, "10bfca91bdd928deda2e638de7a27cdc940b879452408a96b5be6146944639e9"),
    ("2009259160929", 4354, "6d41c0b2a8784c922789c5ceb53258b795d7b220c6026ff514d86c81dde65e83"),
]
CSV = Path(__file__).with_name("kepler.csv")
CSV_SHA256 = "a3e996fc77f1c8ae714d7fad9a0cb00f25b2f24cde294207bc68fba52d68068b"


def check(data, digest, name):
    actual = sha256(data).hexdigest()
    if actual != digest:
        raise ValueError(f"unexpected SHA-256 for {name}: {actual}")


def observations():
    # For these exact files, the primary and light-curve headers span seven
    # FITS blocks. Each 100-byte row stores TIME, PDCSAP_FLUX, SAP_QUALITY
    # at byte offsets 0, 32 and 40 respectively. Validate before decoding.
    start = 7 * 2880
    row = Struct(">d24xf4xi56x")
    for stamp, count, digest in FILES:
        url = f"{BASE}kplr011446443-{stamp}_llc.fits"
        with urlopen(url, timeout=30) as response:
            data = response.read()
        check(data, digest, url)
        table = data[start : start + count * row.size]
        for time, flux, quality in row.iter_unpack(table):
            if quality == 0 and isfinite(time) and isfinite(flux):
                yield time, flux


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the local CSV offline")
    args = parser.parse_args()
    if args.check:
        check(CSV.read_bytes(), CSV_SHA256, CSV)
    else:
        rows = ["time_bkjd,pdcsap_flux\n"]
        rows.extend(f"{time},{flux}\n" for time, flux in observations())
        data = "".join(rows).encode("ascii")
        check(data, CSV_SHA256, CSV)
        CSV.write_bytes(data)
    print(CSV_SHA256, CSV.name)


if __name__ == "__main__":
    main()
