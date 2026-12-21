# Three-component acceleration during the 2004 Parkfield earthquake

Source of the corrected accelerograms is the U.S. Geological Survey (USGS),
[National Strong-Motion Project](https://earthquake.usgs.gov/monitoring/nsmp/nsmpdata.php).
The [Parkfield event archive](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20040928_1715.html)
identifies the September 28, 2004 Mw 6.0 earthquake in California as
`nc51147892`. Each file header credits USGS. USGS-produced data are in the
U.S. public domain under its [copyright and credit policy](https://www.usgs.gov/information-policies-and-instructions/copyrights-and-credits).

## What the samples measure

[`parkfield.csv`](parkfield.csv) contains the entire corrected record from
the Fresno NSMP USGS office, station 1748, recorder 0722. This station
provides three synchronized components and fits in a small offline example.
All 8,200 samples per component share a 200 Hz clock. The first sample is
2004-09-28 17:15:55 UTC. The [SMC format](https://escweb.wr.usgs.gov/nsmp-data/smcfmt.html)
defines the timing, orientations and units.

| CSV column | Meaning | USGS file |
|---|---|---|
| `time_s` | Seconds since the first recorded sample, from 0.000 to 40.995 | Zero-based sample index divided by 200 |
| `north_cm_s2` | Signed acceleration in cm/s² toward 360° | [0722a_a.smc](https://ca.water.usgs.gov/nsmp/20040928_1715/corrected/0722a_a.smc) |
| `east_cm_s2` | Signed acceleration in cm/s² toward 90° | [0722c_a.smc](https://ca.water.usgs.gov/nsmp/20040928_1715/corrected/0722c_a.smc) |
| `up_cm_s2` | Signed acceleration in cm/s² upward | [0722b_a.smc](https://ca.water.usgs.gov/nsmp/20040928_1715/corrected/0722b_a.smc) |

The extraction preserves each published acceleration value as text.
It removes field padding, reorders the channels and adds elapsed time.
USGS applied the signal corrections. There is no additional filtering
or resampling. The east component reaches its minimum of −5.1209 cm/s²
at 9.740 s. The largest three-component Euclidean norm occurs earlier,
at 9.265 s.

## Reproduce the CSV

From this directory, run either command with Python 3 and its standard library.

```sh
python3 refresh.py --check   # verify the bundled CSV offline
python3 refresh.py           # download and verify all three inputs, then rebuild
```

[`refresh.py`](refresh.py) pins the SHA-256 of each source file and verifies
the output before writing. The CSV SHA-256 is
`027a7bed96faa9ef404a63b4062b61c2712cadf6abc17f88d1aeaffdb6bec371`.
