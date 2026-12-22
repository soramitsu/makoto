# Resting EEG from 20 participants

[series.csv](series.csv) contains data from Gerwin Schalk's
[EEG Motor Movement/Imagery Dataset v1.0.0](https://physionet.org/content/eegmmidb/1.0.0/)
(PhysioNet, 2009, [DOI 10.13026/C28G6P](https://doi.org/10.13026/C28G6P)).
This CSV is distributed under the
[Open Data Commons Attribution License v1.0](https://physionet.org/content/eegmmidb/view-license/1.0.0/).
Keep this notice and license link with the data when redistributing them.
Credit the dataset and license in published results.

The benchmark uses consecutive participant IDs [S002](https://physionet.org/content/eegmmidb/1.0.0/S002/)
through [S021](https://physionet.org/content/eegmmidb/1.0.0/S021/) inclusive.
S001 belongs to the [single-recording example](../README.md). All 20 selected
participants contributed their first run (R01), the
[eyes-open baseline](https://archive.physionet.org/pn4/eegmmidb/).
There were no exclusions or substitutions. Repeated searches on a row
measure variation across sampling seeds for that same participant.

Each CSV row starts with the participant ID followed by 9,600 signed C3
measurements in microvolts. There is no header. At 160 Hz, sample `i`
occurs `i / 160` seconds after recording starts, with `i` from 0 to 9,599.
The extract keeps the first 60 seconds for everyone. S014 has 60 seconds
available and the other 19 recordings have 61 seconds each.

The [EDF](https://www.edfplus.info/specs/edf.html) header identifies C3
as zero-based signal 8. Its physical and digital limits agree, so the
stored integers already give microvolts. All samples in the interval are
preserved without filtering, interpolation, normalization or artifact rejection.

## Reproduction

Run `python3 refresh.py --check` here to verify the bundled CSV offline.
Run `python3 refresh.py` to rebuild it with the Python standard library.
The script downloads the 20 recordings (about 25 MB) using the paths
and SHA-256 digests in [inputs.sha256](inputs.sha256), taken from
[PhysioNet's checksum list](https://physionet.org/files/eegmmidb/1.0.0/SHA256SUMS.txt).
It checks each recording before decoding and verifies the CSV bytes
before writing. The expected CSV SHA-256 is
`d7328ab00a93446711d741a5253288ac134fa99f4595ee0bf89dd441e78b7fa7`.

## References

* Schalk et al. (2004), [BCI2000](https://pubmed.ncbi.nlm.nih.gov/15188875/),
  IEEE Transactions on Biomedical Engineering 51(6), 1034–1043.
* Pollard et al. (2026), [PhysioNet as a global platform for biomedical research](https://doi.org/10.1038/s44360-026-00096-z),
  Nature Health.
