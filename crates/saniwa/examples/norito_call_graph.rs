//! Produce or replay the independent release Norito AArch64 call-rank certificates.
use saniwa::{Base, GeneratedGoals, Verdict, check_bytes, check_many, produce_many};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lift {
    image_sha256: String,
    definitions: String,
    checks: Vec<String>,
    routines: usize,
    instructions: usize,
    transfers: usize,
    max_rank: usize,
    probes: usize,
    imports: Vec<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    image_sha256: String,
    objects: Vec<String>,
}

fn run(mode: &str, image: &Path, work: &Path, file: &Path) -> Result<(), String> {
    let digest = format!(
        "{:x}",
        Sha256::digest(fs::read(image).map_err(|e| e.to_string())?)
    );
    let lifter = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../formal/native/release/call_graph.py");
    let output = Command::new("python3")
        .arg("-I")
        .arg(lifter)
        .arg("--emit")
        .arg(image)
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let lift: Lift = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
    if lift.image_sha256 != digest {
        return Err("image changed while deriving the call-graph goals".into());
    }
    if lift.checks.is_empty() || lift.routines == 0 {
        return Err("empty call-graph image".into());
    }
    let defs = format!(
        "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\n{}\n\nend\nend MakotoPkg\n",
        lift.definitions
    );
    let mut goals = String::from("import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\n");
    let ids = (1..=lift.checks.len())
        .map(|n| format!("graph_{digest}::batch{n}#s1.assert.1"))
        .collect::<Vec<_>>();
    for (i, prop) in lift.checks.iter().enumerate() {
        goals.push_str(&format!("def G{} : Prop :=\n  {prop}\n\n", i + 1));
    }
    goals.push_str("end MakotoPkg.Goals\n");
    let base = Base::build_generated(
        work,
        &defs,
        GeneratedGoals {
            text: &goals,
            ids: &ids,
        },
    )
    .map_err(|e| format!("invalid call graph goal base: {e:?}"))?;
    let bundle = if mode == "produce" {
        let jobs = ids
            .iter()
            .map(|id| (id.as_str(), "ukehi_compute"))
            .collect::<Vec<_>>();
        let results = produce_many(&base, &jobs);
        let mut objects = Vec::new();
        for (id, produced) in ids.iter().zip(results) {
            let bytes = produced
                .map_err(|e| format!("{id}: {e:?}"))?
                .evidence
                .encode()
                .map_err(|e| format!("{e:?}"))?;
            objects.push(String::from_utf8(bytes).map_err(|e| e.to_string())?);
        }
        Bundle {
            image_sha256: digest.clone(),
            objects,
        }
    } else {
        serde_json::from_slice(&fs::read(file).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?
    };
    if bundle.image_sha256 != digest || bundle.objects.len() != ids.len() {
        return Err("call-graph evidence belongs to another image or is incomplete".into());
    }
    let jobs = ids
        .iter()
        .zip(&bundle.objects)
        .map(|(id, obj)| (id.as_str(), obj.as_bytes()))
        .collect::<Vec<_>>();
    for (id, result) in ids.iter().zip(check_many(&base, &jobs)) {
        match result {
            Verdict::Accepted { axioms, .. }
                if axioms.iter().all(|a| {
                    matches!(a.as_str(), "propext" | "Quot.sound" | "Classical.choice")
                }) => {}
            other => return Err(format!("{id}: {}", other.to_json())),
        }
    }
    if bundle.objects.len() > 1 {
        let wrong_goal = check_bytes(&base, &ids[0], bundle.objects[1].as_bytes());
        if !matches!(wrong_goal, Verdict::Rejected { ref reason } if reason.code == "W0103") {
            return Err(format!(
                "unexpected result for swapped graph evidence: {}",
                wrong_goal.to_json()
            ));
        }
    }
    if mode == "produce" {
        fs::write(
            file,
            serde_json::to_vec_pretty(&bundle).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
    }
    println!(
        "{}",
        serde_json::json!({
            "image_sha256": digest, "objects": ids.len(), "routines": lift.routines,
            "instructions": lift.instructions, "transfers": lift.transfers, "max_rank": lift.max_rank,
            "imports": lift.imports, "probes": lift.probes,
            "rejected_swapped_object": bundle.objects.len() > 1
        })
    );
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [mode, image, work, file] = args.as_slice() else {
        return Err("usage: norito_call_graph produce|replay IMAGE PRIVATE_BASE BUNDLE".into());
    };
    let mode = mode
        .to_str()
        .filter(|m| matches!(*m, "produce" | "replay"))
        .ok_or("invalid mode")?;
    run(mode, image, work, file)
}
