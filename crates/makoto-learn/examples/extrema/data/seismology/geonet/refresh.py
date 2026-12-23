"""Rebuild the GeoNet 2019 earthquake cohort from pinned V2A versions."""

import csv
from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
from hashlib import sha256
from math import isfinite, sqrt
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import urlopen

BASE = (
    "https://geonet-open-data.s3.ap-southeast-2.amazonaws.com/"
    "seismic-products/strong-motion/volume-products/"
)
SOURCES = Path(__file__).with_name("sources.csv")
OUTPUT = Path(__file__).with_name("series.csv")
SOURCES_SHA256 = "9a6ecbf0ff026fbaf96eaa82a90af5849b9150977e2b97776bf825dbe0e6fdf1"
OUTPUT_SHA256 = "fa69a2371996074b6dd1adf913d99345cd325c10a1f75ed878659723a7362dca"


def check(data, digest, name):
    actual = sha256(data).hexdigest()
    if actual != digest:
        raise ValueError(f"unexpected SHA-256 for {name}: {actual}")


def fields(lines, convert):
    # Fortran 10I8 or 10F8.0. Adjacent negative fields need no separator.
    return [convert(line[i : i + 8]) for line in lines for i in range(0, len(line.rstrip()), 8)]


def decode(path, data):
    stamp = path.split("/")[2].replace("-", "")
    station = path.split("_")[-2]
    origin = datetime.strptime(stamp, "%Y%m%d_%H%M%S")
    lines = data.decode("ascii").splitlines()
    offset = 0
    axes = {}
    clocks = set()
    for _ in range(3):
        header = lines[offset : offset + 26]
        offset += 26
        if header[0].split()[2] != f"{stamp}_{station}_20":
            raise ValueError(f"event/station mismatch in {path}")
        axis = header[12].split()[1]
        ints = fields(header[16:20], int)
        info = fields(header[20:26], float)
        if ints[:6] != [*origin.timetuple()[:5], 10 * origin.second]:
            raise ValueError(f"origin time mismatch in {path}")
        # Integer fields 9–10, 19–20 and 39–40 identify the UTC buffer start.
        start = ints[8:10] + ints[18:20] + ints[38:40]
        lead, trail, n, nv, nd = ints[31:36]
        clocks.add((*start, lead, trail, n, info[25]))
        if info[25] != 0.020 or (lead, trail) != (250, 250) or n <= lead + trail + 512:
            raise ValueError(f"unexpected cadence, padding or length in {path}")
        count = (n + 9) // 10
        acc = fields(lines[offset : offset + count], float)
        if len(acc) != n or not all(map(isfinite, acc)):
            raise ValueError(f"invalid accelerations in {path}")
        axes[axis] = acc[lead : n - trail]
        # Velocity and displacement each start on a new line.
        offset += count + (nv + 9) // 10 + (nd + 9) // 10
    orthogonal = axes.keys() in ({"N00E", "N90W", "Up"}, {"N00E", "S90E", "Up"})
    if len(clocks) != 1 or not orthogonal or offset != len(lines):
        raise ValueError(f"expected three aligned components in {path}")
    # The V2A accelerations are in mm/s². Return the vector norm in cm/s².
    values = [sqrt(x * x + y * y + z * z) / 10 for x, y, z in zip(*axes.values())]
    return stamp[:13], station, values


def fetch(record):
    path = record["path"]
    url = BASE + path + "?" + urlencode({"versionId": record["version"]})
    with urlopen(url, timeout=30) as response:
        data = response.read()
    check(data, record["sha256"], path)
    event, station, values = decode(path, data)
    if len(values) != int(record["samples"]):
        raise ValueError(f"unexpected sample count in {path}")
    return f"{event},{station},50," + ",".join(map(str, values)) + "\n"


def sources():
    check(SOURCES.read_bytes(), SOURCES_SHA256, SOURCES)
    with SOURCES.open(encoding="ascii", newline="") as manifest:
        records = list(csv.DictReader(manifest))
    stations = defaultdict(set)
    for row in records:
        path = row["path"]
        origin = datetime.strptime(path.split("/")[2], "%Y-%m-%d_%H%M%S")
        stations[origin].add(path.split("_")[-2])
    if (
        len(records) != 36
        or any(len(sites) != 3 for sites in stations.values())
        or [(o.year, o.month) for o in stations] != [(2019, m) for m in range(1, 13)]
    ):
        raise ValueError("expected 12 monthly events with three distinct stations each")
    times = list(stations)
    if any(b - a < timedelta(days=7) for a, b in zip(times, times[1:])):
        raise ValueError("too little separation between earthquake origins")
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify local files offline")
    args = parser.parse_args()
    records = sources()
    if args.check:
        check(OUTPUT.read_bytes(), OUTPUT_SHA256, OUTPUT)
    else:
        with ThreadPoolExecutor(4) as pool:
            data = "".join(pool.map(fetch, records)).encode("ascii")
        check(data, OUTPUT_SHA256, OUTPUT)
        OUTPUT.write_bytes(data)
    print(OUTPUT_SHA256, OUTPUT.name)


if __name__ == "__main__":
    main()
