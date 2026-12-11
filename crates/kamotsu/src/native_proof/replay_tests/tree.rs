use super::*;
use derivation::Step::{self, *};

fn tree(src: &str, steps: Vec<Step>) -> (Generated, DefinitionBodies, usize, Certificate) {
    let (g, d) = generate(src);
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.class == Class::Assert)
        .unwrap();
    let o = &g.obligations.list[i];
    let branches = derivation::replay(&o.goal, &d, &steps, 128).unwrap();
    let weights = branches
        .iter()
        .map(|b| search::refute(b).expect("each branch must close"))
        .collect();
    let cert = Certificate {
        profile: PROFILE.into(),
        base: base(&g, &Digest([7; 32])),
        id: o.id.clone(),
        goal: g.bundle.goal_names[i].digest,
        translation: Translation::Tree,
        components: vec![],
        cuts: vec![],
        steps,
        prepared: false,
        weights,
    };
    assert!(replay(&d, &g, cert.base, i, &cert.encode().unwrap()).accepted());
    (g, d, i, cert)
}

#[test]
fn an_existential_premise_supplies_a_fresh_witness_only_after_opening() {
    let src = r#"
fn test(x:u8)
    requires exists |i:int| i > x as int
{
    assert exists |j:int| j >= x as int + 1;
}
fn main() {}
"#;
    let (g, d, i, mut cert) = tree(
        src,
        vec![Guards, Premise(1), WitnessVar(1), By(Translation::Direct)],
    );
    for steps in [
        vec![Guards, Premise(1), WitnessVar(0), By(Translation::Direct)],
        vec![Guards, WitnessVar(1), By(Translation::Direct)],
        vec![Guards, Premise(0), WitnessVar(1), By(Translation::Direct)],
    ] {
        cert.steps = steps;
        rejected(&g, &d, i, &cert);
    }
}

#[test]
fn disjunction_elimination_needs_the_correct_conclusion_in_each_branch() {
    let src = r#"
fn test(x:u8)
    requires x < 4 || x > 8
{
    assert x <= 3 || x >= 9;
}
fn main() {}
"#;
    let leaf = By(Translation::Direct);
    let (g, d, i, mut cert) = tree(src, vec![Guards, Premise(1), Left, leaf, Right, leaf]);
    for steps in [
        vec![Guards, Premise(1), Left, leaf],
        vec![Guards, Premise(1), Left, leaf, Right, leaf, leaf],
        vec![Guards, Premise(1), Right, leaf, Left, leaf],
    ] {
        cert.steps = steps;
        rejected(&g, &d, i, &cert);
    }
}

#[test]
fn equal_coverage_totals_can_hide_different_open_goals() {
    use crate::{native::WorkDir, report::Reporter};
    use std::fs;
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    fs::write(
        root.join("Kamotsu.toml"),
        include_str!("../../../../../examples/transfer/Kamotsu.toml"),
    )
    .unwrap();
    fs::create_dir(root.join("src")).unwrap();
    let source = root.join("src/main.mkt");
    let path = root.join("coverage.json");
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.to_owned(), &reporter);
    let run = |a: bool, b: bool| {
        // Keep the two assertions in separate functions to avoid a false
        // earlier assertion becoming a premise of its successor.
        fs::write(&source,format!("spec fn down(n:int)->int decreases n+1 {{ if n>0 {{down(n-1)}} else {{0}} }}\nfn first() {{assert {a};}}\nfn second() {{assert {b};}}\nfn main() {{}}\n")).unwrap();
        assert_eq!(coverage(&ctx, Some(&path)), SUCCESS);
        let bytes = fs::read(&path).unwrap();
        assert_eq!(coverage(&ctx, Some(&path)), SUCCESS);
        assert_eq!(bytes, fs::read(&path).unwrap());
        let data: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(data["profile"], PROFILE);
        assert_eq!(data["open"], 1);
        assert_eq!(
            data["replayed"].as_u64().unwrap() + 1,
            data["total"].as_u64().unwrap()
        );
        assert_eq!(
            data["unadmitted_definitions"][0]["definition"],
            "main::down"
        );
        assert!(data["definition_admission_error"]
            .as_str()
            .unwrap()
            .contains("main::down"));
        let mut open = vec![];
        for row in data["obligations"].as_array().unwrap() {
            if row["replayed"] == true {
                assert!(row["translation"].is_string());
                assert!(row["open_reason"].is_null());
            } else {
                assert!(row["translation"].is_null());
                let reason = row["open_reason"].as_str().unwrap();
                assert_eq!(data["open_reasons"][reason], 1);
                open.push(row["id"].as_str().unwrap());
            }
        }
        assert_eq!(
            open,
            if a {
                ["main::second#s0.assert.1"]
            } else {
                ["main::first#s0.assert.1"]
            }
        );
        data
    };
    let a = run(true, false);
    let b = run(false, true);
    assert_eq!(a["total"], b["total"]);
    assert_ne!(a["base"], b["base"]);
    assert_ne!(a["source_tree"], b["source_tree"]);
    assert!(!root.join("Kamotsu.lock").exists());
    assert_eq!(coverage(&ctx, Some(&source.parent().unwrap())), FAILURE);
    assert!(source.is_file());
}

#[test]
fn serialized_prefix_selections_cannot_mix_proof_formats_or_change_the_replay_identity() {
    let src = r#"
fn test(x:u8,y:u8,z:u8)
    requires z == 3 || z == 5
{ assert x as int + y as int >= 0; }
fn main() {}
"#;
    let (g, d) = generate(src);
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.class == Class::Assert)
        .unwrap();
    let mut cert = certificate(&g, &d, i, Translation::Direct);
    let prepared = abstraction::prepare(&g.obligations.list[i].goal, &d).unwrap();
    let (cuts, branches) = lower::find_cuts(&prepared).unwrap();
    assert!(!cuts.is_empty());
    cert.translation = Translation::Pruned;
    cert.cuts = cuts;
    cert.weights = branches
        .iter()
        .map(|m| search::refute(m).unwrap())
        .collect();
    let bytes = cert.encode().unwrap();
    assert!(replay(&d, &g, cert.base, i, &bytes).accepted());
    let expected = |input: &[u8]| {
        let out = replay(&d, &g, cert.base, i, input);
        assert!(
            matches!(
                out,
                Outcome::Open {
                    reason: OpenReason::Rejected,
                    ..
                }
            ),
            "{out:?}"
        );
    };
    expected(&[bytes.as_slice(), b"\n"].concat());
    for (field, value) in [
        ("profile", json!("saniwa/0.1")),
        ("id", json!("main::other#s0.assert.1")),
        ("base", json!(Digest([0; 32]))),
        ("goal", json!(Digest([0; 32]))),
        ("translation", json!("direct")),
        ("components", json!(["direct"])),
        ("steps", json!(["intro"])),
        ("cuts", json!([])),
        ("cuts", json!([u32::MAX])),
        ("unknown", json!(false)),
    ] {
        let mut candidate = serde_json::to_value(&cert).unwrap();
        candidate[field] = value;
        expected(to_canonical(&candidate).unwrap().as_bytes());
    }
}
