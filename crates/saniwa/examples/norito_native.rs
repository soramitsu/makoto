//! Produce or independently replay A2 evidence for native Norito functions.
use makoto_base::{DigestKind, digest};
use saniwa::{Base, GeneratedGoals, Verdict, check_many, produce};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const DEFS: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n";

/// The verifier-owned lifter regenerates these solely from the Mach-O and Core.
#[derive(Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
enum Goal {
    SpanTransfer {
        address: u64,
        proposition: String,
    },
    Span {
        address: u64,
        proposition: String,
    },
    Tail {
        address: u64,
        proposition: String,
    },
    Padding {
        address: u64,
        proposition: String,
    },
    LengthLoop {
        address: u64,
        proposition: String,
        value: u8,
    },
    Guard {
        address: u64,
        proposition: String,
    },
    Unit {
        address: u64,
        offset: usize,
    },
    Equivalent {
        address: u64,
        binders: usize,
        proposition: String,
        rotate_width: Option<u8>,
    },
}

impl Goal {
    fn address(&self) -> u64 {
        match self {
            Self::SpanTransfer { address, .. }
            | Self::Span { address, .. }
            | Self::Tail { address, .. }
            | Self::Padding { address, .. }
            | Self::LengthLoop { address, .. }
            | Self::Guard { address, .. }
            | Self::Unit { address, .. }
            | Self::Equivalent { address, .. } => *address,
        }
    }

    fn statement_and_script(&self, name: &str, data: &[u8]) -> Result<(String, String), String> {
        match self {
            Self::SpanTransfer { proposition, .. } => Ok((
                proposition.clone(),
                include_str!("../../../formal/native/saniwa/span_transfer.lean.inc").into(),
            )),
            Self::Span { proposition, .. } => Ok((proposition.clone(), "decide +kernel".into())),
            Self::Tail { proposition, .. } => Ok((
                proposition.clone(),
                include_str!("../../../formal/native/saniwa/tail.lean.inc").into(),
            )),
            Self::Padding { proposition, .. } => Ok((
                proposition.clone(),
                include_str!("../../../formal/native/saniwa/padding.lean.inc").into(),
            )),
            Self::LengthLoop {
                proposition, value, ..
            } => Ok((
                proposition.clone(),
                include_str!("../../../formal/native/saniwa/length_loop.lean.inc")
                    .replace("@value", &value.to_string()),
            )),
            Self::Guard { proposition, .. } => Ok((
                proposition.clone(),
                "intro regs slide mem\ndsimp only\nsimp [BitVec.add_assoc]".into(),
            )),
            Self::Unit { offset, .. } => {
                let end = offset.checked_add(8).ok_or("invalid file offset")?;
                let code = data.get(*offset..end).ok_or("truncated routine")?;
                let mov = u32::from_le_bytes(code[..4].try_into().unwrap());
                let ret = u32::from_le_bytes(code[4..].try_into().unwrap());
                Ok((unit_statement(mov, ret), "intro regs sp mem\nrfl".into()))
            }
            Self::Equivalent {
                binders,
                proposition,
                rotate_width,
                ..
            } => {
                // Introduce the universally quantified ABI inputs while retaining
                // the let-bound SSA definitions for reduction and simplification.
                let inputs = (0..*binders)
                    .map(|i| format!("x{i}"))
                    .collect::<Vec<_>>()
                    .join(" ");
                let proof = match rotate_width {
                    Some(width @ (32 | 64)) => {
                        let (count, extended, inverse, shrink) = if *width == 32 {
                            (
                                "k",
                                "k",
                                "(32 : BitVec 32) - k",
                                ", BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq",
                            )
                        } else {
                            (
                                "x1",
                                "k.setWidth 64",
                                "((64 : BitVec 32) - k).setWidth 64",
                                "",
                            )
                        };
                        include_str!("../../../formal/native/saniwa/rotate.lean.inc")
                            .replace("@width", &width.to_string())
                            .replace("@mask", &(width - 1).to_string())
                            .replace("@power", &width.ilog2().to_string())
                            .replace("@count", count)
                            .replace("@extended", extended)
                            .replace("@inverse", inverse)
                            .replace("@shrink", shrink)
                    }
                    Some(_) => return Err("unsupported SHA rotation width".into()),
                    None if matches!(
                        name,
                        "payload::varint_width" | "payload::prefix_width" | "payload::length_size"
                    ) =>
                    {
                        width_script(name)
                    }
                    None if matches!(name, "frame::payload_start" | "encoder::start") => {
                        let projection = if name == "encoder::start" {
                            include_str!("../../../formal/native/saniwa/encoder_start.lean.inc")
                        } else {
                            "dsimp only\nsimp only [asBool]"
                        };
                        include_str!("../../../formal/native/saniwa/frame_offset.lean.inc")
                            .replace("@resultProjection", projection)
                    }
                    None if name == "frame::extend_crc" => {
                        include_str!("../../../formal/native/saniwa/crc_step.lean.inc").into()
                    }
                    None if name == "payload::read_bool" => {
                        include_str!("../../../formal/native/saniwa/read_bool.lean.inc").into()
                    }
                    None if name == "literal::digit" => {
                        include_str!("../../../formal/native/saniwa/digit.lean.inc").into()
                    }
                    None => "first | rfl | (simp +zetaDelta <;> grind)".into(),
                };
                Ok((proposition.clone(), format!("intro {inputs}\n{proof}")))
            }
        }
    }
}

fn width_script(name: &str) -> String {
    let mut proof = include_str!("../../../formal/native/saniwa/width.lean.inc").to_owned();
    let (value, prefix, invalid) = match name {
        "payload::varint_width" => ("x0", "", ""),
        "payload::prefix_width" => (
            "x1",
            r"by_cases typed : x0.setWidth 32 = (x0.setWidth 1).setWidth 32
· have bit : x0.setWidth 1 = 0 ∨ x0.setWidth 1 = 1 := by bv_omega
  rcases bit with h|h <;> rw [typed,h] <;> try rfl
  all_goals
",
            r"· have invalid : (x0.setWidth 32 == (x0.setWidth 1).setWidth 32) = false := beq_eq_false_iff_ne.mpr typed
  simp only [invalid] <;> rfl
",
        ),
        "payload::length_size" => (
            "x1",
            r"by_cases typed : x0.setWidth 32 < (3 : BitVec 32)
· have tag : x0.setWidth 32 = 0 ∨ x0.setWidth 32 = 1 ∨ x0.setWidth 32 = 2 := by bv_omega
  rcases tag with h|h|h <;> rw [h] <;> try rfl
  all_goals
",
            r"· simp only [typed,decide_false] <;> rfl
",
        ),
        _ => unreachable!("width proof selected for another entry"),
    };
    proof.push_str(prefix);
    let indent = if prefix.is_empty() { "" } else { "    " };
    proof.push_str(&format!(
        "{indent}simp only [mask7,mask14,rawTest,asBool]\n"
    ));
    let mut shifted = value.to_owned();
    // A 64-bit value has at most ten base-128 digits. Split at each of the
    // nine continuation predicates, preserving the source/native SSA shapes.
    for i in 0usize..9 {
        let nested = "  ".repeat(i.saturating_sub(1));
        let bullet = if i == 0 { "" } else { "· " };
        proof.push_str(&format!(
            "{indent}{nested}{bullet}by_cases h{i} : (128 : BitVec 64) ≤ {shifted}\n"
        ));
        shifted = format!("({shifted} >>> (7 : BitVec 64))");
    }
    // Close the last taken branch, then each exit from deepest to shallowest.
    for depth in std::iter::once(8).chain((0..9).rev()) {
        proof.push_str(&format!(
            "{indent}{}· simp only [*] <;> first | rfl | decide +kernel\n",
            "  ".repeat(depth)
        ));
    }
    proof.push_str(invalid);
    proof
}

fn unit_statement(mov: u32, ret: u32) -> String {
    // MOVZ into W0 zero-extends into X0. RET X30 preserves SP and memory.
    format!(
        "∀ (regs : Fin 31 → BitVec 64) (sp : BitVec 64) (mem : BitVec 64 → BitVec 8),\n  \
        let mov : BitVec 32 := {mov}\n  \
        let ret : BitVec 32 := {ret}\n  \
        let after := fun (i : Fin 31) => if i = 0 then (((mov >>> 5) &&& 65535).zeroExtend 64) else regs i\n  \
        (if mov &&& 0xffe0001f == 0x52800000 && ret == 0xd65f03c0 then some (after 30, after, sp, mem) else none) =\n  \
        some (regs 30, (fun i => if i = 0 then 0 else regs i), sp, mem)"
    )
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    image_sha256: String,
    core_sha256: String,
    source_certificate: String,
    /// Each value preserves the exact canonical bytes of a Saniwa A2 object.
    evidence: BTreeMap<String, String>,
}

fn read(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn run(
    mode: &str,
    image: &Path,
    core: &Path,
    ofuda: &Path,
    work: &Path,
    evidence: &Path,
) -> Result<(), String> {
    let data = read(image)?;
    let image_hash = format!("{:x}", Sha256::digest(&data));
    let core_hash = format!("{:x}", Sha256::digest(read(core)?));
    let certificate = digest(DigestKind::Ofuda, &read(ofuda)?);
    let ofuda_hash = certificate.to_hex();
    let source_certificate = certificate.to_string();

    let (mode, family) = mode.split_once('-').unwrap_or((mode, "scalar"));
    if !matches!(mode, "produce" | "replay") {
        return Err("invalid evidence operation".into());
    }
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/native/saniwa");
    let mut command = match family {
        "loops" | "tails" => {
            let mut launch = Command::new("sh");
            let script = if family == "loops" {
                "length_loop.sh"
            } else {
                "tail_goals.sh"
            };
            launch.arg(directory.join(script));
            launch
        }
        "spans" | "span-transfer" => {
            let mut launch = Command::new("bash");
            launch.arg(directory.join("span_goals.sh")).arg(family);
            launch
        }
        "padding" => {
            let mut launch = Command::new("sh");
            launch
                .arg(directory.join("../padding_effects/check.sh"))
                .arg("--emit");
            launch
        }
        "scalar" | "widths" | "crc-step" | "guards" => {
            // Makoto checks entry selection and guard observations. The independent
            // scalar interpreters supply only the requested symbolic terms.
            let mut launch = Command::new("sh");
            launch
                .arg(directory.join("verify.sh"))
                .args(["--emit", family]);
            launch
        }
        _ => return Err("unknown native evidence family".into()),
    };
    let output = command
        .args([image, core])
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let records: BTreeMap<String, Goal> =
        serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
    let mut records: Vec<_> = records.into_iter().collect();
    records.sort_unstable_by_key(|(_, g)| g.address());
    if records.is_empty()
        || records
            .windows(2)
            .any(|pair| pair[0].1.address() == pair[1].1.address())
    {
        return Err("missing or duplicate native locations".into());
    }
    let mut goals = String::from("import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\n");
    let mut ids = Vec::new();
    let mut scripts = Vec::new();
    for (i, (name, goal)) in records.iter().enumerate() {
        let (prop, script) = goal.statement_and_script(name, &data)?;
        let addr = goal.address();
        ids.push(format!(
            "native_{image_hash}_{core_hash}_{ofuda_hash}::pc{addr}#s1.assert.1"
        ));
        scripts.push(script);
        goals.push_str(&format!("def G{} : Prop :=\n  {prop}\n\n", i + 1));
    }
    goals.push_str("end MakotoPkg.Goals\n");
    let base = Base::build_generated(
        work,
        DEFS,
        GeneratedGoals {
            text: &goals,
            ids: &ids,
        },
    )
    .map_err(|e| format!("native goal generation failed: {e:?}"))?;

    let bundle: Bundle = if mode == "produce" {
        let mut objects = BTreeMap::new();
        for (((name, _), id), script) in records.iter().zip(&ids).zip(scripts) {
            println!("Producing {name}");
            let object = produce(&base, id, &script).map_err(|e| format!("{name}: {e:?}"))?;
            let bytes = object.evidence.encode().map_err(|e| format!("{e:?}"))?;
            objects.insert(
                name.clone(),
                String::from_utf8(bytes).map_err(|e| e.to_string())?,
            );
        }
        Bundle {
            image_sha256: image_hash,
            core_sha256: core_hash,
            source_certificate,
            evidence: objects,
        }
    } else {
        let bundle: Bundle = serde_json::from_slice(&read(evidence)?).map_err(|e| e.to_string())?;
        if bundle.image_sha256 != image_hash
            || bundle.core_sha256 != core_hash
            || bundle.source_certificate != source_certificate
            || bundle.evidence.len() != records.len()
        {
            return Err("native evidence bundle does not match the inputs".into());
        }
        bundle
    };
    let jobs = records
        .iter()
        .zip(&ids)
        .map(|((name, _), id)| {
            let object = bundle
                .evidence
                .get(name)
                .ok_or_else(|| format!("missing evidence for {name}"))?;
            Ok((id.as_str(), object.as_bytes()))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let verdicts = check_many(&base, &jobs);
    if verdicts.len() != records.len() {
        return Err("incomplete Saniwa replay".into());
    }
    for ((name, goal), verdict) in records.iter().zip(verdicts) {
        match verdict {
            Verdict::Accepted { axioms }
                if axioms.iter().all(|a| {
                    matches!(a.as_str(), "propext" | "Quot.sound" | "Classical.choice")
                }) =>
            {
                println!(
                    "Saniwa accepted {name} at {:#x}, axioms {axioms:?}",
                    goal.address()
                )
            }
            verdict => return Err(format!("{name}: {}", verdict.to_json())),
        }
    }
    if mode == "produce" {
        let bytes = serde_json::to_vec_pretty(&bundle).map_err(|e| e.to_string())?;
        fs::write(evidence, bytes).map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [mode, image, core, ofuda, work, evidence] = args.as_slice() else {
        return Err(
            "usage: norito_native {produce|replay}[-guards|-widths|-loops|-padding|-tails|-spans|-span-transfer|-crc-step] IMAGE CORE OFUDA PRIVATE_BASE BUNDLE".into(),
        );
    };
    let mode = mode.to_str().ok_or("invalid mode")?;
    run(mode, image, core, ofuda, work, evidence)
}
