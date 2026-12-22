# Parkfield earthquake at 17 stations

[`series.csv`](series.csv) contains 393,800 acceleration norms from the
September 28, 2004 Mw 6.0 [Parkfield earthquake](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20040928_1715.html)
in California, event `nc51147892`. The U.S. Geological Survey (USGS)
provided the corrected accelerograms in the
[regional archive](https://ca.water.usgs.gov/nsmp/20040928_1715/zips/20040928_1715_corr.zip)
and the [Parkfield Dense Seismograph Array archive](https://ca.water.usgs.gov/nsmp/20040928_1715/zips/20040928_1715_upsar_corr.zip).
USGS-produced data are in the [U.S. public domain](https://www.usgs.gov/information-policies-and-instructions/copyrights-and-credits).

Each headerless row starts with a station ID. The remaining fields are
ordered samples of the three-component acceleration norm in cm/s².
Consecutive samples are 0.005 seconds apart. For each sample we compute
`sqrt(north² + east² + up²)` in binary64 and write round-trip decimal
values. The original components have five significant digits. We keep
the entire published record without rescaling or further filtering.

## Station selection

Include every additional station with three complete, synchronized 200 Hz
components and more than 512 samples. Selection uses recording metadata
alone. All five National Strong-Motion Network (NSMN) stations below and
all 12 available UPSAR stations meet these criteria. All rows represent
one earthquake. The nearby UPSAR instruments in particular may have
strongly correlated signals. Station starts differ, so aligning rows by
index would compare different times.

| Station | Location | Recorder or array number | First sample UTC | Samples |
|---|---|---|---|---:|
| NSMN1575 | Hollister City Hall Annex | 1404 | 17:16:01.000 | 18,000 |
| NSMN1747 | Coalinga Fire Station 39 | 1406 | 17:15:23.000 | 17,200 |
| NSMN1083 | San Luis Obispo Recreation Center | 1429 | 17:15:26.000 | 19,800 |
| NSMN1797 | Hollister Airport building | 1854 | 17:16:03.000 | 18,400 |
| NSMN1840 | Fresno VA Medical Center | 4022 | 17:15:54.000 | 8,400 |
| UPSAR01, UPSAR02, UPSAR09 | Parkfield | 01, 02, 09 | 17:15:25.420 | 26,000 each |
| UPSAR03, UPSAR05–08, UPSAR10 | Parkfield | 03, 05–08, 10 | 17:15:25.425 | 26,000 each |
| UPSAR11 | Parkfield | 11 | 17:15:25.445 | 26,000 |
| UPSAR12 | Parkfield | 12 | 17:15:25.545 | 26,000 |
| UPSAR13 | Parkfield | 13 | 17:15:25.575 | 26,000 |

The [single-station example](../README.md) already uses NSMN1748.
Hog Canyon (PHOB) recorded at 100 Hz. The 11 GEOS stations have different
component start times by 1–2 ms or a missing component. We exclude those
records to avoid interpolation. The UPSAR archive has no station 04.

## Reproduction

From this directory with Python 3.8 or newer and the standard library, run

```sh
python3 refresh.py --check   # verify local CSV offline
python3 refresh.py           # download both archives and rebuild
```

[`refresh.py`](refresh.py) checks the SHA-256 of both archives, then reads
the NSMN `RRRR[a-c]_a.smc` and UPSAR `upsar.np.hn[nez].SS_a.smc`
files. Here `RRRR` is the recorder number and `SS` is the array number.
The [SMC headers](https://escweb.wr.usgs.gov/nsmp-data/smcfmt.html)
identify station and sensor orientation. The script checks that component
timestamps, coordinates, recorder, sample rates and lengths agree at each
station before combining the signals. It verifies the CSV SHA-256 before
writing the file.

Expected CSV SHA-256 is
`15453f20f7fa8d3134dfce8757bfe78be3342b5a0f0bbb3aea4eae9c704d1694`.
