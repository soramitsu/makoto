# California earthquakes at 32 USGS stations

[`series.csv`](series.csv) contains 41 complete corrected acceleration
records from 16 earthquakes on distinct dates. Each headerless row has
an event ID (`YYYYMMDD_HHMM` in UTC), an NSMN station ID, the sample
rate in Hz and one value per sample in chronological order. The 487,688
values are three-component acceleration norms in cm/s². Every record
has a 200 Hz sample rate. Sample `i` is `i / 200` seconds after the first
sample at that station. Start times can differ across stations.

Use the event ID to keep **all stations for each earthquake together**
when splitting training and test data. Six station IDs recur on different
dates. An unseen earthquake can therefore include a familiar site.
Station installation conditions vary and the headers do not establish
free-field conditions for every recording.

## Sources and selection

The U.S. Geological Survey (USGS) National Strong-Motion Network (NSMN)
recorded the signals. The [USGS event index](https://escweb.wr.usgs.gov/nsmp-data/nsmn_eqdata.html)
links to the National Strong-Motion Project archives. Every included
component credits USGS alone in its source field. USGS-produced data are
in the [U.S. public domain](https://www.usgs.gov/information-policies-and-instructions/copyrights-and-credits).

We screened California events listed for 2010 through March 2014, keeping
the later event on dates with two entries. Parkfield 2004 is outside this
period. Three dates had only jointly credited source data (March 16 and
July 15, 2010 and July 9, 2012). On June 15, 2010 the Ocotillo archive
failed ZIP member validation. These four dates are excluded.

For each remaining event, choose the first three eligible stations in
numeric order, or all eligible stations if fewer. Selection depends on
metadata and file integrity. We limit records to 4,000–20,000 samples
each to allow searches on at least 20 seconds of signal and keep the
distribution small. We omit the bridge and water tank sites (1678 and
5069), require a positive numeric station number and retain only fully
recorded [SMC volume 2](https://escweb.wr.usgs.gov/nsmp-data/smcfmt.html)
accelerograms. Some files in the Encino corrected archive have volume 1
headers and are excluded.

Each station must have one upward and two orthogonal horizontal components
with matching recorder, coordinates, first sample time, sample rate and
length. At each tick we compute `sqrt(x² + y² + z²)` in binary64 from the
published component values, then write round-trip decimal text. We retain
the USGS processing, including any trimming and filtering. There is no
additional filtering, resampling or normalization.

| USGS event archive | Network event ID | Location | Selected NSMN station numbers |
|---|---|---|---|
| [20100107_1809](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20100107_1809.html) | nc71336726 | Milpitas | 1003, 1684, 1688 |
| [20100110_0027](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20100110_0027.html) | nc71338066 | Offshore Northern California | 1580 |
| [20100204_2020](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20100204_2020.html) | nc71348851 | Petrolia | 1023, 1580, 1581 |
| [20100707_2353](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20100707_2353.html) | ci10736069 | Collins Valley | 5037, 5044, 5061 |
| [20100806_1739](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20100806_1739.html) | ci10771621 | Desert Hot Springs | 5071, 5295, 5435 |
| [20110112_0851](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20110112_0851.html) | nc71508850 | San Juan Bautista | 1479, 1575, 1758 |
| [20110827_0718](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20110827_0718.html) | nc71627835 | Pinnacles | 1479, 1575, 1797 |
| [20111119_2032](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20111119_2032.html) | ci11034469 | Borrego Springs | 5220, 5270, 5375 |
| [20120213_2107](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120213_2107.html) | nc71734741 | Weitchpec | 1023, 1580, 1581 |
| [20120216_0209](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120216_0209.html) | nc71736351 | Crockett | 1759, 1765 |
| [20120305_1333](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120305_1333.html) | nc71746766 | El Cerrito | 1676, 1691, 1722 |
| [20120406_0316](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120406_0316.html) | nc71759475 | Pinnacles | 1479 |
| [20120505_0923](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120505_0923.html) | nc71776130 | Cobb | 1765 |
| [20120808_1633](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20120808_1633.html) | ci15189281 | Yorba Linda | 5034, 5339, 5396 |
| [20140310_0518](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20140310_0518.html) | nc72182046 | WNW of Ferndale | 1581, 1584, 1725 |
| [20140317_1325](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20140317_1325.html) | ci15476961 | Encino | 5296, 5424, 5425 |

## Reproduction

From this directory with Python 3.8 or later and its standard library, run

```sh
python3 refresh.py --check   # verify local CSV offline
python3 refresh.py           # fetch 16 corrected archives (78 MB) and rebuild
```

[`refresh.py`](refresh.py) pins the SHA-256 of each archive at
`https://ca.water.usgs.gov/nsmp/{event}/zips/{event}_corr.zip` and checks
the resulting CSV before writing it. Expected CSV SHA-256 is
`0a87eb9116e734117c6be4b8c8216e4e8167366c4385d4dff3119532a02bb0cc`.
