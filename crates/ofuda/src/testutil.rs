//! Shared fixtures for the unit tests.

use crate::evidence::EvidenceBundle;
use crate::inventory::{tree_digest, Role, SourceRecord};
use crate::names::ObligationId;
use crate::ofuda::{
    ArtifactRecord, CapabilitySets, Codegen, NativeCodegen, EnvAssumption, ExampleRecord,
    ExampleUse, Exemption, InterfaceRecord, IntrinsicRecord, Kernel, ObligationRecord, Ofuda, PackageInfo,
    PackageKind, PolicyOutcome, PolicyRecord, RecipeRecord, RuntimeComponent, RuntimeRecord, Services, SourceMode,
    Sources, Status, Summary, ToolRecord, Tools, Toolchain,
};
use crate::{Capability, Stage};
use makoto_base::{digest, Digest, DigestKind};
use std::collections::BTreeSet;

/// The sample manifest of the outline (`docs/origin/2026-12-01-outline.md`), verbatim.
pub(crate) const OUTLINE: &str = r#"[package]
name = "ledger"
version = "0.1.0"
edition = "2027"

[dependencies]
norito = "1.0"
crypto = "1.0"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = true
allow_unproven_assumptions = false

[capabilities]
network = false
filesystem = false
threads = true
"#;

/// A deterministic digest standing for "some object number `n`".
pub(crate) fn d(n: u32) -> Digest {
    digest(DigestKind::Goal, &n.to_be_bytes())
}

pub(crate) fn toolchain() -> Toolchain {
    Toolchain {
        makoto: "0.1.0".into(),
        build: d(100),
        kernel: Kernel { name: "lean4".into(), version: "4.30.0".into(), build: d(101) },
        prelude: d(102),
        proof_library: d(103),
        portfolio: "ukehi_auto/1".into(),
        ukehi_rules: 1,
        saniwa_profile: "saniwa/0.1".into(),
    }
}

fn evidence_bytes(n: u32) -> Vec<u8> {
    format!("{{\"evidence\":1,\"n\":{n}}}").into_bytes()
}

/// The evidence objects the sample Ofuda references.
pub(crate) fn sample_bundle() -> EvidenceBundle {
    let mut b = EvidenceBundle::new();
    for n in 0..5 {
        b.insert(evidence_bytes(n));
    }
    b
}

fn ob(id: &str, span: &str, goal: u32, ev: u32, axioms: &[&str]) -> ObligationRecord {
    let id = ObligationId::parse(id).unwrap();
    ObligationRecord {
        class: id.class(),
        id,
        span: span.into(),
        goal: d(goal),
        status: Status::Proved,
        evidence: Some(digest(DigestKind::Evidence, &evidence_bytes(ev))),
        axioms: axioms.iter().map(|s| s.to_string()).collect(),
        depends_on: BTreeSet::new(),
    }
}

fn ex(name: &str, goals: &[&str]) -> ExampleUse {
    ExampleUse { example: name.into(), goals: goals.iter().map(|g| ObligationId::parse(g).unwrap()).collect() }
}

/// A complete, valid release certificate of a small package: `main::get` with one positive and
/// one negative example, and the exempt `main::log` with one positive example.
pub(crate) fn sample_ofuda() -> Ofuda {
    let files = vec![
        SourceRecord { path: "Kamotsu.toml".into(), role: Role::Manifest, digest: digest(DigestKind::Source, b"manifest") },
        SourceRecord { path: "src/main.mkt".into(), role: Role::Module, digest: digest(DigestKind::Source, b"main") },
        SourceRecord { path: "src/main.spec.mkt".into(), role: Role::Spec, digest: digest(DigestKind::Source, b"spec") },
    ];
    let obligations = vec![
        ob("main::main#s0.overflow.1", "src/main.mkt:3:13", 1, 0, &["propext"]),
        ob("main::get#s1.bounds.1", "src/main.mkt:7:5", 2, 1, &[]),
        ob("main::@example1#d.example.1", "src/main.spec.mkt:4:1", 3, 2, &[]),
        ob("main::@example1#d.example.2", "src/main.spec.mkt:4:1", 4, 2, &[]),
        ob("main::@example2#d.example.1", "src/main.spec.mkt:5:1", 5, 3, &["Classical.choice", "Quot.sound", "propext"]),
        ob("main::@example3#d.example.1", "src/main.spec.mkt:9:1", 6, 4, &[]),
    ];
    Ofuda {
        edition: "2027".into(),
        stage: Stage::S0,
        package: PackageInfo { name: "ledger".into(), version: "0.1.0".into(), kind: PackageKind::Bin },
        entry_points: vec!["main::main".into()],
        toolchain: toolchain(),
        sources: Sources { mode: SourceMode::Editable, tree: tree_digest(&files), files },
        interfaces: vec![InterfaceRecord { module: "main".into(), digest: d(9) }],
        core: d(10),
        definitions: d(11),
        base: d(12),
        capabilities: CapabilitySets {
            granted: BTreeSet::from([Capability::Io]),
            used: BTreeSet::from([Capability::Io]),
            reachable: BTreeSet::from([Capability::Io]),
        },
        summary: Summary::of(&obligations),
        obligations,
        assumptions: vec![],
        examples: vec![
            ExampleRecord {
                function: "main::get".into(),
                positive: vec![ex("main::@example1", &["main::@example1#d.example.1", "main::@example1#d.example.2"])],
                negative: vec![ex("main::@example2", &["main::@example2#d.example.1"])],
                exempt: None,
            },
            ExampleRecord {
                function: "main::log".into(),
                positive: vec![ex("main::@example3", &["main::@example3#d.example.1"])],
                negative: vec![],
                exempt: Some(Exemption::SingletonOutcome),
            },
        ],
        environment: EnvAssumption::BINARY_DEFAULTS.into_iter().collect(),
        codegen: Codegen {
            native: Some(NativeCodegen {
                target: "arm64-apple-macos".into(),
                generated_c: d(20),
                recipe: RecipeRecord { id: "cc-macos-arm64/1".into(), digest: d(21) },
                tools: Tools {
                    cc: ToolRecord { version: "Apple clang 21.0.0".into(), digest: d(30) },
                    linker: ToolRecord { version: "ld-1167".into(), digest: d(31) },
                    sdk: ToolRecord { version: "MacOSX26.1.sdk".into(), digest: d(32) },
                },
            }),
            reproducible: true,
        },
        artifact: ArtifactRecord { name: "ledger".into(), size: 33608, digest: d(22) },
        package_policy: PolicyRecord { digest: d(23), verdict: PolicyOutcome::Pass },
        services: None,
    }
}

/// [0.2] The sample certificate as a 0.2 service: language 0.2.0, rules version 2, the
/// grants `alloc io net thread`, a 0.2 obligation, two reachable intrinsics, two partial
/// functions and the host runtime record.
pub(crate) fn sample_ofuda_02() -> Ofuda {
    let mut o = sample_ofuda();
    o.toolchain.makoto = "0.2.0".into();
    o.toolchain.ukehi_rules = 2;
    o.toolchain.saniwa_profile = "saniwa/0.2".into();
    let caps = BTreeSet::from([Capability::Alloc, Capability::Io, Capability::Net, Capability::Thread]);
    o.capabilities = CapabilitySets { granted: caps.clone(), used: caps.clone(), reachable: caps };
    o.obligations.push(ob("main::swap<u64>#s0.disjoint.1", "src/main.mkt:9:5", 7, 1, &[]));
    o.summary = Summary::of(&o.obligations);
    o.services = Some(Services {
        std: d(200),
        intrinsic_contracts: d(201),
        intrinsics: vec![
            IntrinsicRecord { name: "os_recv".into(), contract: d(202) },
            IntrinsicRecord { name: "vec_try_reserve<u8>".into(), contract: d(203) },
        ],
        partial: vec!["main::main".into(), "main::serve".into()],
        runtime: Some(RuntimeRecord {
            workers: 0,
            task_stack_kib: 256,
            max_handles: 65536,
            components: vec![
                RuntimeComponent { id: "allocator".into(), digest: d(210) },
                RuntimeComponent { id: "host-runtime/2".into(), digest: d(211) },
                RuntimeComponent { id: "scheduler/1".into(), digest: d(212) },
            ],
        }),
    });
    o
}
