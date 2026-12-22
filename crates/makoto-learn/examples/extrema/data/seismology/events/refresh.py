"""Reproduce 200 Hz acceleration norms from the USGS corrected SMC archives."""

import argparse
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
from math import isfinite, sqrt
from pathlib import Path
from urllib.request import Request, urlopen
from zipfile import ZipFile

BASE = "https://ca.water.usgs.gov/nsmp"
ARCHIVES = {
    "20100107_1809": "b0e62d420bcff06bbe4af6def32230d4bd999ea3878aa217f5f1cccfbe35c1ff",
    "20100110_0027": "0bc8e21c61fff24e6370d3cfc8de436ba948b02416405a5688da5b18b97bfa6f",
    "20100204_2020": "1a9b614949fd2631d0afd44a805c8f645fcc2424fb17843d0e8d0d5801a90de3",
    "20100707_2353": "40f5ace610d98dc729fcc9f13269c30db52392395259bcff2b38c10082cf2765",
    "20100806_1739": "5411e9d78495639839dab405b0c5d81f7b441a0ee0b9f0daa676c79af6354d6d",
    "20110112_0851": "7dccae5dd13efdf38e2ad54b279303305bcff285a61d574c12a650502f8add36",
    "20110827_0718": "9e62adbcfd9aa735808e086db2e7df3bb4c3a90934d1f9cadd7487717a1f0aff",
    "20111119_2032": "ac9b4756dd9d2e511a502aea57c68e25cecfe43fe0ae6dc09ceb66329066143a",
    "20120213_2107": "aa713d62f28256ce7571007f2bbed1de15758ea1a0f044addfd978b399a0902d",
    "20120216_0209": "b64cd2a12d6eadae58582cf10536a5210e6f95a4e47ff42ced5db2f3d0f7ba99",
    "20120305_1333": "17ffc153e33d52c465ea6c1309a9b981e69e36d32f1141c2488083d8641c6987",
    "20120406_0316": "5378fa555dc3485a3bbbde96a9b5c5381b905528202341ecc8888232ab09588a",
    "20120505_0923": "1c44063736a30e6a67b83769f7bb9c9f317d7d374692a7ad20240e515b38c6b1",
    "20120808_1633": "34f93189259b3b74d8fb0ef50b134ef949254e18aa3eb8d1b9fc3ceddc974a16",
    "20140310_0518": "55ce0c0fb935ca56b415f7cd530659c177251297066a5827a2b908b3121891c7",
    "20140317_1325": "d969ff8287619ed6444b47cb5e397c18d8e881207fd9a2474f8687a75475466f",
}
CSV = Path(__file__).with_name("series.csv")
CSV_SHA256 = "0a87eb9116e734117c6be4b8c8216e4e8167366c4385d4dff3119532a02bb0cc"


def verify(name, data, expected):
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f"{name} SHA-256 mismatch: {digest}")


def records(event, archive):
    # Group by the station number, which can differ from the recorder
    # serial number in the archive file name.
    groups = defaultdict(list)
    for name in sorted(archive.namelist()):
        if not name.endswith("_a.smc"):
            continue
        lines = archive.read(name).decode("ascii").splitlines()
        ints = list(map(int, " ".join(lines[11:17]).split()))
        station = ints[29]
        if station <= 0 or station in (1678, 5069):  # Bridge and tank sites.
            continue
        if lines[7].split("=")[-1].strip() != "USGS":
            continue
        rate = float(lines[17].split()[1])
        count = ints[16]
        if rate != 200 or not 4000 <= count <= 20000:
            continue
        date = lines[3].split()
        origin = "".join(date[:3]) + "_" + date[3]
        if origin != event or int(lines[2][:4]) != station:
            raise ValueError(f"Wrong station or event in {name}: {origin}")
        # Some files in the Encino corrected archive have volume-1 headers.
        if not lines[0].startswith("2 CORRECTED ACCELEROGRAM") or ints[30:32] != [1, count]:
            continue

        # Require matching start time (including milliseconds), recorder,
        # station coordinates, and count across the three components.
        metadata = (tuple(ints[1:8]), tuple(lines[19].split()[:2]), count)
        incline, azimuth = ints[12:14]
        if incline == 0:
            axis = "up"
        elif incline in (ints[0], 90) and 0 <= azimuth <= 360:
            axis = azimuth % 180
        else:
            continue
        groups[station].append((metadata, axis, lines[27 + ints[15] :]))

    selected = 0
    for station, group in sorted(groups.items()):
        if len(group) != 3 or len({metadata for metadata, _, _ in group}) != 1:
            continue
        axes = {axis: lines for _, axis, lines in group}
        horizontal = sorted(a for a in axes if a != "up")
        if len(horizontal) != 2 or horizontal[1] - horizontal[0] != 90 or "up" not in axes:
            continue
        components = []
        for axis in [*horizontal, "up"]:
            # Fixed-width 10-character fields can touch at a minus sign.
            values = [
                float(line[i : i + 10])
                for line in axes[axis]
                for i in range(0, len(line.rstrip()), 10)
            ]
            if len(values) != group[0][0][2] or not all(map(isfinite, values)):
                raise ValueError(f"Invalid samples at {event} station {station}")
            components.append(values)
        norms = (sqrt(x * x + y * y + z * z) for x, y, z in zip(*components))
        yield f"{event},NSMN{station},200," + ",".join(map(repr, norms))
        selected += 1
        if selected == 3:
            break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify local CSV offline")
    if parser.parse_args().check:
        verify(CSV.name, CSV.read_bytes(), CSV_SHA256)
        return

    rows = []
    for event, expected in ARCHIVES.items():
        url = f"{BASE}/{event}/zips/{event}_corr.zip"
        headers = {"User-Agent": "makoto-learn/0.1 (seismology example dataset refresh)"}
        with urlopen(Request(url, headers=headers), timeout=120) as response:
            source = response.read()
        verify(event, source, expected)
        with ZipFile(BytesIO(source)) as archive:
            rows.extend(records(event, archive))
    data = ("\n".join(rows) + "\n").encode("ascii")
    verify(CSV.name, data, CSV_SHA256)
    CSV.write_bytes(data)


if __name__ == "__main__":
    main()
