# Sixteen Kepler light curves

[series.csv](series.csv) contains 77,889 long-cadence measurements of
16 stars. Each line starts with a Kepler Input Catalog identifier such as
`KIC10666592`, followed by that star's flux samples in time order. There
is no header. The number of samples ranges from 3,471 to 5,220 per star.
[sources.csv](sources.csv) lists the Kepler numbers, catalog identifiers,
retained counts per quarter and SHA-256 digests of all 32 FITS files.

## Selection

We fixed the cohort before downloading the observations. For each integer
N from 2 through 17, we looked up `Kepler-N b` in the NASA Exoplanet
Archive's [Kepler Names table](https://exoplanetarchive.ipac.caltech.edu/docs/API_keplernames_columns.html)
using the `kepler_name` and `kepid` fields. We kept every star in this
range in numerical order. [Kepler-1](../README.md) already has a separate
example. This selection favors early confirmed planetary systems. It can
test whether a search works across different stars, but it cannot estimate
performance across all Kepler targets.

For each star we used all 1,639 rows from quarter 1 and all 4,354 rows from
quarter 2 of the [Kepler DR25 light curves](https://archive.stsci.edu/missions-and-data/kepler).
We retained the rows with `SAP_QUALITY == 0` and finite `TIME` and
`PDCSAP_FLUX`. That leaves 22,393 observations from Q1 and 55,496 from Q2.
We verified that times increase before dropping timestamps. The output
stores the pipeline-corrected aperture flux in electrons per second at
round-trip precision, without clipping, interpolation or normalization.

Adjacent samples can be separated by days. The compact CSV drops the
timestamps, so a window of observations has no fixed duration. Changes of
baseline between quarters remain in the data. A flux extremum may
reflect a baseline shift or an instrumental effect. Median flux varies by
a factor of about 96 across stars, so absolute errors give the brightest
systems more influence in a pooled comparison.

## Reproduction and credit

Use `python3 refresh.py --check` in this directory to verify both local CSV
files offline. Run `python3 refresh.py` to download the source files and
rebuild the series using the Python standard library. The script checks
each FITS digest before decoding and verifies the output before writing it.

For a nine-digit zero-padded KIC number `ID` and its first four digits
`D`, the [MAST archive](https://archive.stsci.edu/missions/kepler/lightcurves/)
path is `D/ID/kplrID-STAMP_llc.fits`. The stamps are
[2009166043257 for Q1](https://archive.stsci.edu/missions/kepler/lightcurves/0106/010666592/kplr010666592-2009166043257_llc.fits)
and [2009259160929 for Q2](https://archive.stsci.edu/missions/kepler/lightcurves/0106/010666592/kplr010666592-2009259160929_llc.fits).
The examples link to Kepler-2. The script can also retrieve the identical
files from the [MAST AWS mirror](https://archive.stsci.edu/contents/newsletters/november-2019/kepler-mission-data-available-through-aws).

NASA's Kepler mission collected these observations with funding from the
NASA Science Mission Directorate. The Mikulski Archive for Space Telescopes
at STScI distributes the public mission data under
[CC0](https://archive.stsci.edu/publishing/data-use).
