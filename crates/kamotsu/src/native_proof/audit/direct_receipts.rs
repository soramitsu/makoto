//! Observe all top-level direct receipts using the ordinary verifier and the released base.
use super::*;
use makoto_base::{digest, Digest, DigestKind};
use std::io::{BufWriter, Write};

pub(super) fn export() {
    let path = |key| PathBuf::from(std::env::var_os(key).expect("missing direct audit path"));
    let archive = path("MAKOTO_AUDIT_ARCHIVE");
    let input: Value = serde_json::from_slice(&fs::read(&archive).unwrap()).unwrap();
    let pkg = crate::package::load(&path("MAKOTO_AUDIT_PACKAGE"))
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = crate::prove::generate_goals(&pkg).unwrap();
    let defs = ukehi::DefinitionBodies::from_program(pkg.program()).unwrap();
    let kernel: Digest =
        serde_json::from_value(input["toolchain"]["kernel"]["build"].clone()).unwrap();
    let base = super::super::base(&generated, &kernel);
    assert_eq!(json!(base), input["base"]);
    let released = input["obligations"].as_array().unwrap();
    assert_eq!(released.len(), generated.obligations.list.len());
    let mut out = BufWriter::new(fs::File::create(path("MAKOTO_AUDIT_TRACE")).unwrap());
    for (i, (ob, original)) in released.iter().zip(&generated.obligations.list).enumerate() {
        assert_eq!(ob["id"], original.id);
        assert_eq!(ob["goal"], json!(generated.bundle.goal_names[i].digest));
        let evidence: Digest = serde_json::from_value(ob["evidence"].clone()).unwrap();
        let bytes = fs::read(archive.with_extension("evidence").join(evidence.to_hex())).unwrap();
        assert_eq!(digest(DigestKind::Evidence, &bytes), evidence);
        let cert: super::super::Certificate = serde_json::from_slice(&bytes).unwrap();
        if !matches!(cert.translation, super::super::Translation::Direct) {
            continue;
        }
        TRACE.set(Some(Trace::default()));
        assert!(
            super::super::replay(&defs, &generated, base, i, &bytes).accepted(),
            "{}",
            original.id
        );
        let mut trace = TRACE.take().unwrap();
        assert_eq!(trace.dags.len(), 1);
        assert_eq!(trace.matrices.len(), 1);
        assert_eq!(trace.calls.len(), cert.weights.len());
        let mut graph = trace.dags.pop().unwrap();
        graph.as_object_mut().unwrap().remove("goal");
        assert_eq!(graph["branches"], trace.matrices.pop().unwrap());
        serde_json::to_writer(
            &mut out,
            &json!({"id":cert.id, "evidence":evidence, "graph":graph}),
        )
        .unwrap();
        writeln!(out).unwrap();
    }
    out.flush().unwrap();
}
