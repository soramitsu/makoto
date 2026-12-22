//! Strict readers for the numeric CSV extracts bundled with the examples.

pub const CREDIT: &str =
    "Kepler light curve from NASA/MAST. Parkfield accelerograms from USGS NSMP.\n\
    EEG from G. Schalk, EEG Motor Movement/Imagery Dataset v1.0.0 (PhysioNet, 2009)\n\
    https://physionet.org/content/eegmmidb/1.0.0/ under ODC-By 1.0\n\
    https://physionet.org/content/eegmmidb/view-license/1.0.0/";

fn load<const N: usize, T>(
    csv: &str,
    header: &str,
    count: usize,
    mut parse: impl FnMut(usize, [&str; N]) -> T,
) -> Vec<T> {
    let mut lines = csv.lines();
    assert_eq!(lines.next(), Some(header));
    let mut rows = Vec::with_capacity(count);
    for (i, line) in lines.enumerate() {
        let mut fields = line.split(',');
        let row = std::array::from_fn(|_| fields.next().expect("missing CSV field"));
        assert!(fields.next().is_none(), "extra field at sample {i}");
        rows.push(parse(i, row));
    }
    assert_eq!(rows.len(), count);
    rows
}

fn finite(field: &str) -> f64 {
    let value: f64 = field.parse().expect("invalid measurement");
    assert!(value.is_finite());
    value
}

/// BKJD days and corrected flux in electrons per second. Timestamps contain gaps.
pub fn kepler() -> Vec<(f64, f64)> {
    let mut previous = f64::NEG_INFINITY;
    load(
        include_str!("data/astronomy/kepler.csv"),
        "time_bkjd,pdcsap_flux",
        4925,
        |_, [time, flux]| {
            let (time, flux) = (finite(time), finite(flux));
            assert!(time > previous && flux > 0.0);
            previous = time;
            (time, flux)
        },
    )
}

/// Elapsed seconds and north, east, up accelerations in cm/s² at 200 Hz.
pub fn parkfield() -> Vec<(f64, [f64; 3])> {
    load(
        include_str!("data/seismology/parkfield.csv"),
        "time_s,north_cm_s2,east_cm_s2,up_cm_s2",
        8200,
        |i, [time, north, east, up]| {
            let time = finite(time);
            assert_eq!(time, i as f64 / 200.0);
            (time, [north, east, up].map(finite))
        },
    )
}

/// Zero-based sample number and C3, Cz, C4 in microvolts at 160 Hz.
pub fn eeg() -> Vec<(usize, [i16; 3])> {
    load(
        include_str!("data/neuroscience/eeg.csv"),
        "sample,c3_uv,cz_uv,c4_uv",
        9600,
        |i, [sample, c3, cz, c4]| {
            assert_eq!(sample.parse::<usize>().unwrap(), i);
            let channels = [c3, cz, c4].map(|s| s.parse::<i16>().unwrap());
            assert!(channels.iter().all(|v| (-8092..=8092).contains(v)));
            (i, channels)
        },
    )
}

#[test]
fn known_extrema_in_original_units() {
    let dimmest = kepler()
        .into_iter()
        .min_by(|a, b| a.1.total_cmp(&b.1))
        .unwrap();
    assert_eq!(dimmest, (144.99888316356373, 397874.8125));
    let east = parkfield()
        .into_iter()
        .map(|(t, a)| (t, a[1]))
        .min_by(|a, b| a.1.total_cmp(&b.1))
        .unwrap();
    assert_eq!(east, (9.740, -5.1209));
    let c3 = eeg()
        .into_iter()
        .map(|(i, v)| (i, v[0]))
        .max_by_key(|p| p.1);
    assert_eq!(c3, Some((6041, 269)));
}
