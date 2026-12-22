use super::*;
use crate::commands::learn::{fit::Fit, replace_body, Options};
use makoto_front::{check_linked_package_as, LanguageProfile};

const SOURCE: &str = "
    #[derive(Copy)]
    struct Sample { active: bool, level: u8, }
    #[derive(Copy)]
    struct Reading { history: Option<Sample>, channels: [u8; 17], }
    fn exact(r: &Reading) -> u8 { r.channels[16] }
    fn preview(r: &Reading) -> u8 { 0 }
    fn main() {}";

fn checked(source: &str) -> (Program, FnId, FnId) {
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &Default::default(),
        &[],
    )
    .unwrap()
    .program;
    let [teacher, target] = ["exact", "preview"]
        .map(|name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32));
    (p, teacher, target)
}

fn options(extra: &[&str]) -> Options {
    let args = [
        "--item",
        "main::exact",
        "--as",
        "main::preview",
        "--samples",
        "128",
        "--max-error",
        "0",
    ];
    Options::parse(
        &args
            .iter()
            .chain(extra)
            .map(|s| s.to_string())
            .collect::<Vec<_>>(),
    )
    .unwrap()
}

#[test]
fn wide_models_recover_the_last_channel_and_replay_identical_holdouts() {
    let (p, teacher, target) = checked(SOURCE);
    let mut previous = None;
    for (flags, family) in [
        (&["--architecture", "bit-tree"][..], "bit-tree"),
        (&["--discover"], "graph"),
        (&["--learn-representation"], "numeric-expansion"),
        (&["--induce"], "program"),
        (&["--learn-memory"], "memory"),
        (&[], "affine"),
    ] {
        let opts = options(flags);
        let fit = Fit::new(&p, teacher, target, &opts).unwrap();
        let info = fit.model(&[]);
        assert_eq!(info["family"], family);
        assert_eq!(info["scalar_coordinates"], 20);
        assert_eq!(info["active_columns"], json!([19]));
        assert_eq!(info["active_features"], json!(["r.channels[16]"]));
        assert_eq!(
            info["observations"],
            128 + info["additional_queries"].as_u64().unwrap_or(0)
        );
        if flags.is_empty() {
            let winner = info["selected_trial"].as_u64().unwrap() as usize;
            assert_eq!(info["trials"][winner]["family"], family);
            assert_eq!(
                info["training_rows"].as_u64().unwrap() + info["validation_rows"].as_u64().unwrap(),
                128
            );
        } else {
            assert!(info.get("trials").is_none());
        }
        let emitted =
            replace_body(SOURCE.as_bytes(), &opts.target, "exact", &fit, &[], false).unwrap();
        let (generated, a, b) = checked(&emitted);
        let report = fit.validate(&generated, a, b, &[]).unwrap();
        let panels = [
            ("training", 128),
            ("random_holdout", 4096),
            ("boundary_holdout", 512),
        ]
        .map(|(panel, n)| {
            assert_eq!(report[panel]["exact"], n);
            report[panel]["rows_digest"].as_str().unwrap().to_owned()
        });
        assert_ne!(panels[0], panels[1]);
        assert_ne!(panels[1], panels[2]);
        if let Some(prior) = previous.replace(panels.clone()) {
            assert_eq!(prior, panels);
        }
    }
}

#[test]
fn optional_payloads_are_zero_padded_and_never_projected_from_none() {
    let source = SOURCE.replace(
        "r.channels[16]",
        "match r.history { Some(s) => s.level, None => 0u8 }",
    );
    let (p, teacher, target) = checked(&source);
    let wide = Wide::explicit(&p, teacher, target, 128).unwrap();
    assert_eq!(
        wide.model()["active_features"],
        json!(["r.history.value.level"])
    );
    let mut seed = TRAIN;
    let mut absent = 0;
    for _ in 0..128 {
        let row = wide.layout.row(&mut seed, true);
        if row[0] == 0 {
            assert_eq!(&row[1..3], &[0, 0]);
            absent += 1;
        }
    }
    assert!((1..128).contains(&absent));
    assert!(wide
        .validate(&p, teacher, target)
        .unwrap_err()
        .contains("training row"));
    let fit = Fit::Wide(Box::new(wide));
    let emitted = replace_body(
        source.as_bytes(),
        &p.func(target).name,
        "exact",
        &fit,
        &[],
        false,
    )
    .unwrap();
    let (generated, a, b) = checked(&emitted);
    assert_eq!(fit.validate(&generated, a, b, &[]).unwrap()["exact"], 4736);
}

#[test]
fn wide_layout_rejects_stale_names_and_out_of_budget_requests() {
    let (p, teacher, target) = checked(SOURCE);
    let native = options(&["--selection", "native"]);
    assert!(Wide::automatic(&p, teacher, target, &native)
        .err()
        .unwrap()
        .contains("native"));
    for samples in [1, 65537] {
        assert!(Wide::explicit(&p, teacher, target, samples)
            .err()
            .unwrap()
            .contains("budget"));
    }
    let wide = Wide::explicit(&p, teacher, target, 128).unwrap();
    assert!(wide.body(&[]).unwrap_err().contains("parameter names"));
    let (changed, a, b) = checked(&SOURCE.replace("17]", "18]"));
    assert!(wide
        .validate(&changed, a, b)
        .unwrap_err()
        .contains("layout changed"));
}
