# External test on New Zealand earthquakes

[series.csv](series.csv) holds 223,377 corrected ground acceleration norms
from 12 earthquakes in 2019. Each event has three recordings. Use this
collection for external evaluation after fitting on USGS earthquakes.
Group results by earthquake because recordings of a shared event can be
correlated. The 36 records cover 25 distinct New Zealand stations.

## Selection and format

From the [GeoNet strong motion archive](https://www.geonet.org.nz/data/types/strong_motion),
we selected the first event in each UTC calendar month of 2019 with at
least three distinct stations providing `Vol2/data/*_20.V2A` files and an
origin at least seven days after the previous selected event. Within
each event we took the first three station codes in alphabetical order,
breaking any tie by object path. Selection uses only archive metadata.

| Event origin (UTC) | Stations | Total samples |
|---|---|---:|
| 2019-01-01 09:17:25 | APPS, BWRS, CECS | 15,350 |
| 2019-02-02 14:03:33 | HNPS, MRZ, PGFS | 15,150 |
| 2019-03-19 17:39:34 | MWZ, PUZ, RTZ | 17,650 |
| 2019-04-05 12:16:52 | HCDS, HNPS, MTHZ | 19,792 |
| 2019-05-14 11:16:38 | DVHS, ECLS, GHHS | 21,784 |
| 2019-06-03 17:24:38 | ECLS, GKBS, GWTS | 20,142 |
| 2019-07-04 08:31:47 | FGPS, FJDS, GLNS | 19,936 |
| 2019-08-05 15:38:24 | ARKS, BMTS, BOWS | 18,659 |
| 2019-09-03 14:23:20 | DVHS, GHHS, GISS | 20,156 |
| 2019-10-01 05:16:40 | BFZ, FAHS, GHHS | 18,783 |
| 2019-11-01 01:30:30 | ARKS, BMTS, BOWS | 15,554 |
| 2019-12-04 12:53:58 | GHHS, GISS, GKBS | 20,421 |

The CSV has no header. Each row starts with an event label
(`YYYYMMDD_HHMM`, origin UTC to the minute), a station code and the sample
rate in Hz. The remaining 4,500 to 7,692 fields give ordered acceleration
norms in cm/s². Stations trigger at different times, so matching sample
indices across stations would not align the signals.

We follow the [GeoNet V2A format](https://www.geonet.org.nz/data/supplementary/strong_motion_file_formats).
The extract checks the origin time to the second, the station and three
orthogonal components with common buffer start, length and 0.020 s sample
interval. It removes the 250 prepended and 250 appended samples declared
by each component header to exclude filter padding. It converts each
synchronized triple from mm/s² with `sqrt(x*x + y*y + z*z) / 10`, retaining
binary64 round-trip precision. No resampling or additional filtering is
applied. The interval between neighboring measurements is 20 ms here
and 5 ms on a 200 Hz USGS record.

## Reproduction

Run `python3 refresh.py --check` here to verify both CSV files offline.
Run `python3 refresh.py` with network access to rebuild the extract using
the Python standard library. [sources.csv](sources.csv) gives the relative
object path, version ID, SHA-256 and retained sample count per record.
The paths start under
`s3://geonet-open-data/seismic-products/strong-motion/volume-products/`
in [GeoNet AWS Open Data](https://www.geonet.org.nz/data/access/aws).
The script verifies input hashes and the generated CSV before writing it.

## Attribution

GNS Science (2020). [GeoNet Aotearoa New Zealand Strong Motion Data Products](https://doi.org/10.21420/X0MD-MV58).
GNS Science, GeoNet. Data © Earth Sciences New Zealand, distributed under
[Creative Commons Attribution 3.0 New Zealand](https://creativecommons.org/licenses/by/3.0/nz/).
We thank the [New Zealand GeoNet programme and sponsors](https://www.geonet.org.nz/policy)
NHC, Earth Sciences NZ, LINZ, NEMA and MBIE for providing the data.
