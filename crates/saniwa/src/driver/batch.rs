//! Amortize import and snapshot costs across independent obligations.
//! Each item is still bound, decoded, screened, admitted and audited separately.
use super::*;

/// Bound the lifetime of a shared import and the number of pending evidence objects.
pub const BATCH_SIZE: usize = 16;

/// Replay canonical evidence in request order. The worker sees only private copies
/// of the bytes the verifier checked. It never imports any producer environment.
pub fn check_many(base: &Base, jobs: &[(&str, &[u8])]) -> Vec<Verdict> {
    jobs.chunks(BATCH_SIZE)
        .flat_map(|chunk| {
            if chunk.len() > 1 {
                if let Ok(verdicts) = replay_batch(base, chunk) {
                    return verdicts;
                }
            }
            // An invalid object, failed import or incomplete worker protocol must
            // never lend another goal its verdict. Recover per-item diagnostics.
            chunk
                .iter()
                .map(|(id, bytes)| check_bytes(base, id, bytes))
                .collect()
        })
        .collect()
}

fn replay_batch(base: &Base, jobs: &[(&str, &[u8])]) -> Result<Vec<Verdict>, Diagnostic> {
    let dir = Scratch::new(&std::env::temp_dir())?;
    let imports = dir.path().join("imports");
    let tc = base.toolchain();
    let mut cmd = command(tc.replay(), dir.path());
    cmd.arg("batch")
        .arg(tc.kernel_lib())
        .arg(tc.base_lib())
        .arg(&imports)
        .arg(base.digest().to_string());
    for (i, &(id, bytes)) in jobs.iter().enumerate() {
        let (ordinal, digest) = base.goal(id)?;
        Evidence::decode_bound(bytes, base.digest(), id, digest)?;
        fs::write(dir.path().join(i.to_string()), bytes).map_err(io_error)?;
        cmd.arg(ordinal.to_string()).arg(id).arg(digest.to_string());
    }
    base.snapshot(&imports)?;
    let out = run(cmd, None)?;
    let interrupted = || error("W0008", "incomplete replay batch");
    if !out.ok || !out.stderr.is_empty() {
        return Err(interrupted());
    }
    let lines = out.stdout.strip_suffix(b"\n").ok_or_else(interrupted)?;
    let verdicts: Vec<_> = lines.split(|b| *b == b'\n').map(parse_verdict).collect();
    if verdicts.len() != jobs.len() {
        return Err(interrupted());
    }
    Ok(verdicts)
}

// Only closed, tool-owned tactic bodies can share a process. In particular,
// arbitrary Lean commands and metaprograms retain separate scratch spaces,
// sandboxes, import caches and watchdogs even alongside stock plans.
fn fixed_script(script: &str) -> bool {
    matches!(
        script.trim_end_matches(['\r', '\n']),
        "ukehi_auto"
            | "ukehi_arith"
            | "ukehi_bits"
            | "ukehi_compute"
            | "ukehi_finite"
            | "intros\nomega"
            | "intros\ngrind"
            | "intros\nukehi_compute"
            | "intros\nsubst_vars\nsimp_all"
            | "intros\nsubst_vars\ngrind"
            | "intros\nfirst | omega | grind"
    )
}

/// Produce and independently replay each selected goal, preserving request order.
pub fn produce_many(base: &Base, jobs: &[(&str, &str)]) -> Vec<Result<Produced, ProduceError>> {
    let mut results = Vec::with_capacity(jobs.len());
    let mut pending = jobs;
    while let Some(&(id, script)) = pending.first() {
        let count = pending
            .iter()
            .take(BATCH_SIZE)
            .take_while(|(_, s)| fixed_script(s))
            .count();
        if count < 2 {
            results.push(produce(base, id, script));
            pending = &pending[1..];
        } else {
            stock(base, &pending[..count], &mut results);
            pending = &pending[count..];
        }
    }
    results
}

fn stock(base: &Base, jobs: &[(&str, &str)], results: &mut Vec<Result<Produced, ProduceError>>) {
    if let [(id, script)] = jobs {
        results.push(produce(base, id, script));
        return;
    }
    let Ok(objects) = export_batch(base, jobs) else {
        // Split interrupted groups so a stalled job cannot prevent its
        // neighbours from completing under their own watchdogs.
        let (left, right) = jobs.split_at(jobs.len() / 2);
        stock(base, left, results);
        stock(base, right, results);
        return;
    };
    let processed = objects.len();
    let selected: Vec<_> = jobs
        .iter()
        .zip(&objects)
        .filter_map(|(&(id, _), entry)| {
            entry.as_ref().ok().map(|(_, bytes)| (id, bytes.as_slice()))
        })
        .collect();
    let mut verdicts = check_many(base, &selected).into_iter();
    for object in objects {
        results.push(object.and_then(|(evidence, _)| {
            match verdicts.next().unwrap_or_else(incomplete) {
                Verdict::Accepted { axioms } => Ok(Produced { evidence, axioms }),
                Verdict::Rejected { reason } | Verdict::Inconclusive { reason } => {
                    Err(reason.into())
                }
            }
        }));
    }
    if processed < jobs.len() {
        stock(base, &jobs[processed..], results);
    }
}

type Export = Result<(Evidence, Vec<u8>), ProduceError>;

fn export_batch(base: &Base, jobs: &[(&str, &str)]) -> Result<Vec<Export>, Diagnostic> {
    let tc = base.toolchain();
    tc.authenticate_producer()?;
    let parent = Scratch::new(&std::env::temp_dir())?;
    let imports = parent.path().join("imports");
    base.snapshot(&imports)?;
    let scratch = Scratch::new(parent.path())?;
    let cwd = scratch.path();
    // This executable contains both the frontend and the stock exporter.
    let mut cmd = confined(
        base,
        tc.frontend(),
        cwd,
        &imports,
        b"invalid frontend arguments\n",
    )?;
    cmd.arg("stock")
        .arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(&imports)
        .arg(base.digest().to_string());
    for (i, &(id, script)) in jobs.iter().enumerate() {
        let (ordinal, digest) = base.goal(id)?;
        fs::write(cwd.join(format!("{i}.lean")), wrapper_text(ordinal, script))
            .map_err(io_error)?;
        cmd.arg(ordinal.to_string()).arg(id).arg(digest.to_string());
    }
    // The frontend opens the next job's log only after the previous job
    // finished. Each transition can renew the deadline at most once. This
    // progress signal never participates in accepting evidence.
    let mut next = 1;
    let output = crate::process::run_with_progress(cmd, Some(producer_watchdog()), || {
        let previous = next;
        while next < jobs.len() && cwd.join(format!("{next}.log")).is_file() {
            next += 1;
        }
        next != previous
    });
    read_exports(base, cwd, jobs, next, output)
}

fn read_exports(
    base: &Base,
    cwd: &Path,
    jobs: &[(&str, &str)],
    next: usize,
    output: Result<Output, Diagnostic>,
) -> Result<Vec<Export>, Diagnostic> {
    // A watchdog stop reaps the worker before we inspect any output. Opening
    // log n proves the fixed frontend finished jobs before n, including any
    // tactic failures. Keep their diagnostics and replay their evidence as
    // usual. The interrupted job stays inconclusive even if it wrote a marker.
    // The caller starts the untouched suffix in a fresh sandbox.
    let (completed, interrupted) = match output {
        Ok(out) if out.ok && out.stdout.is_empty() && out.stderr.is_empty() => (jobs.len(), None),
        Ok(out) => return Err(producer_failure(&out.stderr, true)),
        Err(e) if e.code == WATCHDOG => (next - 1, Some(e)),
        Err(e) => return Err(e),
    };
    Ok(jobs[..completed]
        .iter()
        .enumerate()
        .map(|(i, &(id, _))| {
            if !cwd.join(format!("{i}.ok")).is_file() {
                let log = read_regular(&cwd.join(format!("{i}.log")), 65536).unwrap_or_default();
                return Err(producer_failure(&log, true).into());
            }
            let bytes = read_regular(&cwd.join(format!("{i}.json")), MAX_EVIDENCE_BYTES)?;
            let evidence = Evidence::decode_bound(&bytes, base.digest(), id, base.goal(id)?.1)?;
            Ok((evidence, bytes))
        })
        .chain(interrupted.map(|e| Err(e.into())))
        .collect())
}

#[cfg(test)]
#[path = "../../tests/common/mod.rs"]
mod common;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GeneratedGoals, Toolchain};

    #[test]
    fn user_commands_keep_isolated_processes() {
        assert!(fixed_script("ukehi_auto\n"));
        assert!(fixed_script("intros\nfirst | omega | grind\n"));
        assert!(fixed_script("intros\nomega\n"));
        assert!(fixed_script("intros\nsubst_vars\ngrind"));
        assert!(!fixed_script("intros\nomega\nrun_tac pure ()"));
        assert!(!fixed_script("intros\nsubst_vars\nsimp_all [custom]"));
        assert!(!fixed_script("ukehi_auto\nrun_tac pure ()"));
        assert!(!fixed_script("run_tac pure ()\nukehi_auto"));
    }

    #[cfg(unix)]
    #[test]
    fn only_completed_exports_with_matching_goal_bytes_survive_a_worker_stop() {
        let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
        let cwd = tmp.path();
        let (base, [a, b], bytes) = crate::base::worker_tests::export_fixture(cwd);
        let jobs = [(a, "ukehi_auto"), (b, "ukehi_auto"), (a, "ukehi_auto")];
        // All three markers exist. The middle file contains bytes for the wrong goal.
        for i in 0..3 {
            fs::write(cwd.join(format!("{i}.ok")), b"").unwrap();
            fs::write(cwd.join(format!("{i}.json")), &bytes).unwrap();
        }
        let read = |out| read_exports(&base, cwd, &jobs, 2, out);
        let stopped = read(Err(error(WATCHDOG, "stopped"))).unwrap();
        assert_eq!(stopped.len(), 2);
        assert_eq!(stopped[0].as_ref().unwrap().1, bytes);
        assert_eq!(stopped[1].as_ref().unwrap_err().diagnostic().code, WATCHDOG);

        let clean = || Output {
            ok: true,
            code: Some(0),
            stdout: vec![],
            stderr: vec![],
        };
        let finished = read(Ok(clean())).unwrap();
        assert_eq!(finished.len(), 3);
        assert!(finished[0].is_ok() && finished[2].is_ok());
        let mismatch = finished[1].as_ref().unwrap_err().diagnostic();
        assert_eq!(mismatch.code, "W0103");
        fs::remove_file(cwd.join("1.ok")).unwrap();
        let missing = read(Ok(clean())).unwrap();
        assert_eq!(missing[1].as_ref().unwrap_err().diagnostic().code, "W0006");
        let noisy = Output {
            stderr: b"unexpected".to_vec(),
            ..clean()
        };
        assert_eq!(read(Ok(noisy)).unwrap_err().code, "W0006");
        assert_eq!(
            read(Err(error("W0008", "worker lost"))).unwrap_err().code,
            "W0008"
        );
    }

    #[test]
    fn stock_jobs_and_replay_start_from_fresh_environments() {
        match Toolchain::locate() {
            Ok(_) => (),
            Err(ds) if ds.iter().all(|d| d.code == "W0001") => return,
            Err(ds) => panic!("toolchain provisioning: {ds:?}"),
        }
        if !common::host_sandbox_available() {
            return;
        }
        let dir = Scratch::new(&std::env::temp_dir()).unwrap();
        let defs = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n";
        let text = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  ∀ (x : Int), x < 1 → x ≤ 0\n\ndef G2 : Prop :=\n  False\n\ndef G3 : Prop :=\n  True\n\nend MakotoPkg.Goals\n";
        let ids = [
            "main::test#s1.assert.1",
            "main::test#s2.assert.1",
            "main::test#s3.assert.1",
        ];
        let base = Base::build_generated(
            dir.path(),
            defs,
            GeneratedGoals {
                text,
                ids: &ids.map(str::to_owned),
            },
        )
        .unwrap();
        let jobs = [
            (ids[0], "intros\nfirst | omega | grind"),
            (ids[1], "ukehi_auto"),
            (ids[2], "ukehi_auto"),
        ];
        // Exercise the grouped path directly so sequential retries cannot mask a broken worker.
        let outputs = export_batch(&base, &jobs).unwrap();
        let (first, bytes) = outputs[0].as_ref().unwrap();
        assert_eq!(outputs[1].as_ref().unwrap_err().diagnostic().code, "W0006");
        let (_, last) = outputs[2].as_ref().unwrap();
        // Simulate a watchdog stop during the second job, even with a
        // misleading completion marker. Only the first export is eligible
        // for replay and the third job is left for a fresh process.
        let stopped = Scratch::new(dir.path()).unwrap();
        fs::write(stopped.path().join("0.ok"), "").unwrap();
        fs::write(stopped.path().join("0.json"), bytes).unwrap();
        fs::write(stopped.path().join("1.ok"), "").unwrap();
        let prefix = read_exports(
            &base,
            stopped.path(),
            &jobs,
            2,
            Err(error(WATCHDOG, "stopped")),
        )
        .unwrap();
        assert_eq!(prefix.len(), 2);
        assert_eq!(&prefix[0].as_ref().unwrap().1, bytes);
        assert_eq!(prefix[1].as_ref().unwrap_err().diagnostic().code, WATCHDOG);
        let single = produce(&base, ids[0], jobs[0].1).unwrap();
        assert_eq!(single.evidence.encode().unwrap(), *bytes);
        let mut wrong = first.clone();
        wrong.goal.id = ids[1].into();
        wrong.goal.digest = base.goal_digest(ids[1]).unwrap();
        let invalid = wrong.encode().unwrap();
        let inputs = [
            (ids[0], bytes.as_slice()),
            (ids[1], invalid.as_slice()),
            (ids[2], last.as_slice()),
            (ids[0], bytes),
        ];
        let verdicts = replay_batch(&base, &inputs).unwrap();
        assert!(matches!(verdicts[0], Verdict::Accepted { .. }));
        assert!(matches!(verdicts[1], Verdict::Rejected { .. }));
        assert!(matches!(verdicts[2], Verdict::Accepted { .. }));
        assert_eq!(verdicts[0], verdicts[3]);
        assert_eq!(
            verdicts[0],
            Verdict::Accepted {
                axioms: single.axioms
            }
        );
    }
}
