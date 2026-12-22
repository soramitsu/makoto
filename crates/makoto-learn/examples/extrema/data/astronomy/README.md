# Kepler light curve of TrES-2

[kepler.csv](kepler.csv) contains 4,925 long-cadence observations of
[TrES-2, KIC 11446443](https://exoplanetarchive.ipac.caltech.edu/overview/TrES-2b),
the host star of Kepler-1 b. The recurring transit dips give a minimum
search brief opportunities to sample the star at low flux.

NASA's [Kepler mission](https://archive.stsci.edu/missions-and-data/kepler)
collected these data with funding from the NASA Science Mission Directorate.
The Mikulski Archive for Space Telescopes (MAST) at STScI distributes the
public mission products under [CC0](https://archive.stsci.edu/publishing/data-use).
The two source files are Kepler Data Release 25 light curves.

| Observing quarter | Original FITS rows | Rows retained |
|---|---:|---:|
| [Q1](https://archive.stsci.edu/missions/kepler/lightcurves/0114/011446443/kplr011446443-2009166043257_llc.fits) | 1,639 | 1,410 |
| [Q2](https://archive.stsci.edu/missions/kepler/lightcurves/0114/011446443/kplr011446443-2009259160929_llc.fits) | 4,354 | 3,515 |

We took both quarters in full, keeping every row with finite time and flux
and zero `SAP_QUALITY` flags. Both columns preserve the source values at
round-trip precision.

- `time_bkjd` gives the FITS `TIME` in days, the barycentric Julian date
  on the TDB time scale minus 2,454,833.
- `pdcsap_flux` gives the pipeline-corrected aperture flux
  (`PDCSAP_FLUX`) in electrons per second.

The quarter boundary after row 1,410 has a gap of about 4.8 days and a shift
in baseline flux. We retain the gap and the shift, with no interpolation or
quarter normalization. Window lengths in rows therefore vary in elapsed time.
A minimum ranks recorded flux and cannot by itself establish a transit depth.

## Reproduction

Run `python3 refresh.py --check` here to verify the local CSV offline. To
rebuild, run `python3 refresh.py` with network access. The script uses the
Python standard library and checks each FITS file's SHA-256 before decoding
its fixed layout. It also checks the generated CSV before replacing the file.

Expected CSV SHA-256
`a3e996fc77f1c8ae714d7fad9a0cb00f25b2f24cde294207bc68fba52d68068b`.
