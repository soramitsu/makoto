"""Reproduce the Parkfield vector norms from the USGS corrected SMC archives."""

import argparse
from hashlib import sha256
from io import BytesIO
from math import isfinite, sqrt
from pathlib import Path
from urllib.request import Request, urlopen
from zipfile import ZipFile

BASE = "https://ca.water.usgs.gov/nsmp/20040928_1715/zips/"
ARCHIVES = [
    ("20040928_1715_corr.zip", "4fe2c4bc61938def7ea534930fb95eda5f800b6a7b9878700dfe89094bee261d"),
    ("20040928_1715_upsar_corr.zip", "90e866b657a9935fc647991a075a080ea4beff0a8577c9ede4d1809855a83981"),
]
CSV = Path(__file__).with_name("series.csv")
CSV_SHA256 = "15453f20f7fa8d3134dfce8757bfe78be3342b5a0f0bbb3aea4eae9c704d1694"


def verify(name, data, expected):
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f"{name} SHA-256 mismatch: {digest}")


def channel(archive, name):
    lines = archive.read(name).decode("ascii").splitlines()
    if not lines[0].startswith("2 CORRECTED ACCELEROGRAM") or not lines[7].rstrip().endswith("USGS"):
        raise ValueError(f"Unexpected source or product in {name}")

    # SMC header cells are numbered from 1 in the USGS specification.
    ints = list(map(int, " ".join(lines[11:17]).split()))
    rate = float(lines[17].split()[1])
    location = tuple(lines[19].split()[:2])
    station, first, last = ints[29:32]
    comments, count = ints[15:17]
    if rate != 200 or first not in (ints[0], 1) or last != count or count <= 512:
        raise ValueError(f"Unexpected sample span in {name}")
    if ints[1:3] != [2004, 272] or int(lines[2][:4]) != station:
        raise ValueError(f"Unexpected date or station in {name}")
    if name.startswith("upsar"):
        site = f"UPSAR{station:02d}"
        if not name.endswith(f".{station:02d}_a.smc"):
            raise ValueError(f"Unexpected UPSAR station in {name}")
    else:
        site = f"NSMN{station}"
        if int(name[:4]) != ints[7]:
            raise ValueError(f"Unexpected recorder in {name}")

    # North and east have a horizontal azimuth even when inclination is unset.
    inclination, azimuth = ints[12:14]
    if inclination == 0:
        axis = "up"
    elif inclination in (ints[0], 90) and azimuth in (0, 360, 90):
        axis = "east" if azimuth == 90 else "north"
    else:
        raise ValueError(f"Unexpected orientation in {name}")

    # Fixed-width fields touch when the next value is negative.
    values = [
        float(line[i : i + 10])
        for line in lines[27 + comments :]
        for i in range(0, len(line), 10)
    ]
    if len(values) != count or not all(map(isfinite, values)):
        raise ValueError(f"Invalid samples in {name}")
    # Compare the full timestamp, recorder, location and length within each site.
    return site, (ints[1:8], location, count), axis, values


def stations(archive):
    records = {}
    for name in sorted(archive.namelist()):
        if not name.endswith("_a.smc") or not (name[:4].isdigit() or name.startswith("upsar.")):
            continue
        site, metadata, axis, values = channel(archive, name)
        if site == "NSMN1748":  # Already included in the single-station example.
            continue
        reference, axes = records.setdefault(site, (metadata, {}))
        if reference != metadata or axis in axes:
            raise ValueError(f"Duplicate or misaligned channel in {name}")
        axes[axis] = values

    for site, (_, axes) in records.items():
        if axes.keys() != {"north", "east", "up"}:
            raise ValueError(f"Incomplete record at {site}")
        # Use an explicit binary64 sum in component order for reproducibility.
        samples = zip(axes["north"], axes["east"], axes["up"])
        yield site, [sqrt(n * n + e * e + u * u) for n, e, u in samples]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify local CSV offline")
    if parser.parse_args().check:
        verify(CSV.name, CSV.read_bytes(), CSV_SHA256)
        return
    rows = []
    for name, digest in ARCHIVES:
        headers = {"User-Agent": "makoto-learn/0.1 (seismology example dataset refresh)"}
        with urlopen(Request(BASE + name, headers=headers), timeout=120) as response:
            source = response.read()
        verify(name, source, digest)
        with ZipFile(BytesIO(source)) as archive:
            for site, values in stations(archive):
                rows.append(site + "," + ",".join(map(repr, values)))
    data = ("\n".join(rows) + "\n").encode("ascii")
    verify(CSV.name, data, CSV_SHA256)
    CSV.write_bytes(data)


if __name__ == "__main__":
    main()
