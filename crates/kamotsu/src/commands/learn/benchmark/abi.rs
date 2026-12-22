//! Mutable selection times a standalone library from an independent caller.
use super::{benchmark_dir, fixture, report, run_command, state, StateCase, WorkDir, STATE_FLAGS};
use makoto_base::{digest, Digest, DigestKind};
use makoto_core::{FnId, Program};
use serde_json::{json, Value};
use std::{collections::BTreeSet, fs, process::Command};

pub(in crate::commands::learn) struct StateBench {
    dir: WorkDir,
    settings: [u128; 2],
    pub(in crate::commands::learn) artifact: Digest,
    callers: Vec<Caller>,
}

#[derive(Clone)]
struct Caller {
    rows: usize,
    source: String,
    identity: Digest,
}

// Only the library is tuned. The external caller always uses the defaults.
const DEFAULT: [u128; 2] = [0, 0];
const AGGRESSIVE: [u128; 2] = [2000, 10000];

fn flags(settings: [u128; 2]) -> Vec<String> {
    let mut flags: Vec<_> = ["-std=c11", "-O3"]
        .into_iter()
        .chain(STATE_FLAGS.iter().copied())
        .map(String::from)
        .collect();
    for (name, cost) in ["unroll", "inline"].into_iter().zip(settings) {
        if cost != 0 {
            flags.extend(["-mllvm".into(), format!("-{name}-threshold={cost}")]);
        }
    }
    flags
}

impl StateBench {
    pub(in crate::commands::learn) fn prepare(
        p: &Program,
        teacher: FnId,
        target: FnId,
        modules: &BTreeSet<String>,
        workloads: &[&[StateCase]],
        tuned: bool,
    ) -> Result<Self, String> {
        for cases in workloads {
            state::validate(p, teacher, cases)?;
            state::validate(p, target, cases)?;
        }
        Self::compile(p, teacher, target, modules, workloads, tuned)
    }

    pub(super) fn compile(
        p: &Program,
        teacher: FnId,
        target: FnId,
        modules: &BTreeSet<String>,
        workloads: &[&[StateCase]],
        tuned: bool,
    ) -> Result<Self, String> {
        if !cfg!(any(target_os = "macos", target_os = "linux")) {
            return Err("native selection requires macOS or Linux with Clang".into());
        }
        let (library, header) =
            makoto_cgen::emit_library_pair(p, makoto_cgen::Mode::Release, modules)
                .map_err(|d| d.render(&makoto_base::SourceMap::new()))?;
        let mut callers = Vec::new();
        for cases in workloads {
            let table = fixture::generate_state(p, teacher, target, cases)?;
            let caller = format!(
                "#define _POSIX_C_SOURCE 200809L\n#define LEARN_ABI 1\n{header}\n{}\n{}",
                makoto_cgen::qualify_library_types(&p.package, &table),
                include_str!("runner.c"),
            );
            callers.push(Caller {
                rows: cases.len(),
                identity: digest(DigestKind::GeneratedC, caller.as_bytes()),
                source: caller,
            });
        }
        Self::build(
            library.as_bytes(),
            callers,
            if tuned { AGGRESSIVE } else { DEFAULT },
        )
    }

    // Tuning varies only the library flags. Copy the original translation
    // unit and the initialized caller identities from the default build.
    pub(super) fn retune(&self, settings: [u128; 2]) -> Result<Self, String> {
        let source = fs::read(self.dir.path().join("library.c")).map_err(|e| e.to_string())?;
        Self::build(&source, self.callers.clone(), settings)
    }

    fn build(library: &[u8], callers: Vec<Caller>, settings: [u128; 2]) -> Result<Self, String> {
        let dir = benchmark_dir()?;
        let work = dir.path();
        fs::write(work.join("library.c"), library).map_err(|e| e.to_string())?;
        let link = if cfg!(target_os = "macos") {
            &["-dynamiclib", "-install_name", "@rpath/stock.dylib"][..]
        } else {
            &["-shared"][..]
        };
        run_command(
            work,
            Command::new("clang")
                .args(flags(settings))
                .args(link)
                .args(["library.c", "-o", "stock.dylib"]),
            "clang",
        )?;
        let bytes = fs::read(work.join("stock.dylib")).map_err(|e| e.to_string())?;
        Ok(Self {
            dir,
            settings,
            artifact: digest(DigestKind::Artifact, &bytes),
            callers,
        })
    }

    // Only the first proved library supplies a teacher and callers. Compile
    // those once. Every subsequent public header and fixture must agree.
    pub(in crate::commands::learn) fn setup(
        &mut self,
        reference: Option<&Self>,
    ) -> Result<(), String> {
        if reference.is_some_and(|r| r.settings != self.settings) {
            return Err("cannot pair libraries built with different settings".into());
        }
        let work = self.dir.path();
        for (i, caller) in self.callers.iter_mut().enumerate() {
            let source = std::mem::take(&mut caller.source);
            if let Some(reference) = reference {
                if reference.callers.get(i).map(|c| c.identity) != Some(caller.identity) {
                    return Err("native selection requires an identical caller and fixtures".into());
                }
                continue;
            }
            fs::write(work.join("caller.c"), source).map_err(|e| e.to_string())?;
            let mut clang = Command::new("clang");
            clang
                .args(flags(DEFAULT))
                .args(["caller.c", "-o"])
                .arg(format!("bench{i}"));
            if cfg!(target_os = "linux") {
                clang.arg("-ldl");
            }
            run_command(work, &mut clang, "clang")?;
        }
        Ok(())
    }

    pub(in crate::commands::learn) fn measure(&self, reference: &Self) -> Result<Value, String> {
        Ok(Self::summarize([
            self.sample(reference, false, false)?,
            self.sample(reference, true, false)?,
            self.sample(reference, false, false)?,
        ]))
    }

    pub(in crate::commands::learn) fn summarize<const N: usize>(trials: [Value; N]) -> Value {
        // Use the middle process, keeping its calibration and raw pairs
        // together. Retain every trial in execution order for auditing.
        let mut order: [usize; N] = std::array::from_fn(|i| i);
        order.sort_by(|&a, &b| {
            trials[a]["speedup"]
                .as_f64()
                .unwrap()
                .total_cmp(&trials[b]["speedup"].as_f64().unwrap())
        });
        let center = order[N / 2];
        let mut result = trials[center].clone();
        result["median_run"] = json!(center);
        // Use the lower tail of per-call latency to tolerate interruptions
        // without letting a single lucky batch decide the ranking. Normalize
        // each process separately because calibration can change its batch size.
        let mut ns = Vec::new();
        let mut ratios = Vec::new();
        for trial in &trials {
            let calls = trial["calls_per_batch"].as_u64().unwrap() as f64;
            for pair in trial["paired_batch_ns"].as_array().unwrap() {
                let candidate = pair[1].as_u64().unwrap() as f64;
                ns.push(candidate / calls);
                ratios.push(pair[0].as_u64().unwrap() as f64 / candidate);
            }
        }
        ns.sort_by(f64::total_cmp);
        result["p05_ns"] = json!(ns[(ns.len() - 1) / 20]);
        // Pairing controls for drift between processes. Give every measured
        // pair one vote, regardless of the number of calls after calibration.
        ratios.sort_by(f64::total_cmp);
        let mid = ratios.len() / 2;
        result["pooled_speedup"] = json!((ratios[mid - 1] + ratios[mid]) / 2.);
        result["runs"] = json!(&trials[..]);
        result
    }

    pub(in crate::commands::learn) fn sample(
        &self,
        reference: &Self,
        reverse: bool,
        tie: bool,
    ) -> Result<Value, String> {
        let i = usize::from(tie);
        let caller = &self.callers[i];
        if caller.identity != reference.callers[i].identity {
            return Err("native benchmark caller changed".into());
        }
        let work = reference.dir.path();
        let bytes = run_command(
            work,
            Command::new(work.join(format!("bench{i}")))
                .arg(work.join("stock.dylib"))
                .arg(self.dir.path().join("stock.dylib"))
                .arg(if reverse { "1" } else { "0" }),
            "native benchmark",
        )?;
        let mut result = report(&bytes, caller.rows)?;
        result["clock"] = json!("thread-cpu");
        result["flags"] = json!(flags(self.settings));
        result["measurement"] = json!("external-abi");
        result["timed_region"] = json!("public call and output store");
        result["layout"] = json!("repeated row tables with fresh inputs");
        result["caller_digest"] = json!(caller.identity);
        result["teacher_artifact"] = json!(reference.artifact);
        result["candidate_artifact"] = json!(self.artifact);
        result["candidate_loaded_first"] = json!(reverse);
        Ok(result)
    }
}
