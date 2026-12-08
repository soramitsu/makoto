use super::compatibility_tests::{lock, manifest, object};
use super::*;
use crate::native::WorkDir;
use crate::report::Reporter;
use objects::Pin;
use std::path::PathBuf;

fn index_entry(name: &str, version: &str, pin: &Pin) -> String {
    format!(
        "[[packages]]\nname = {name:?}\nversion = {version:?}\nurl = {:?}\nrevision = {:?}\nsha256 = {:?}\n",
        pin.url, pin.revision, pin.sha256
    )
}

fn write_index(path: &Path, entries: &[&str]) -> Digest {
    let mut text = String::from("format = 1\nregistry = 'example'\n");
    for entry in entries {
        text.push_str(entry);
    }
    fs::write(path, text).unwrap();
    Index::read(path).unwrap().digest
}

fn write_editable(root: &Path, name: &str, declarations: &str) {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        format!("{}{declarations}", manifest(name, "1.0.0", &[])),
    )
    .unwrap();
    fs::write(root.join(format!("src/{name}.mkt")), "").unwrap();
}

struct EditableRegistry {
    root: WorkDir,
    index: PathBuf,
    starting: SourceLock,
    held_record: String,
}

impl EditableRegistry {
    fn new(unselected: &[&str]) -> Self {
        let root = WorkDir::create(&std::env::temp_dir()).unwrap();
        write_editable(
            root.path(),
            "app",
            "leaf = { registry = 'example', version = '^1' }\n",
        );
        let leaf = object(&store(root.path()), "leaf", "1.0.0", &[], &[]);
        let index = root.path().join("starting.toml");
        let held_record = index_entry("leaf", "1.0.0", &leaf);
        let mut records = vec![held_record.as_str()];
        records.extend_from_slice(unselected);
        let index_digest = write_index(&index, &records);
        let editable = graph::editable_for_fetch(root.path(), None)
            .unwrap_or_else(|error| panic!("{}", error.diagnostics.render(&error.map)));
        let starting = SourceLock::new_editable(
            "app",
            vec!["app".to_owned()],
            BTreeMap::from([("leaf".to_owned(), leaf)]),
            BTreeMap::from([
                (
                    "app".to_owned(),
                    graph::source_requests(&editable.nodes["app"].manifest),
                ),
                ("leaf".to_owned(), BTreeMap::new()),
            ]),
            RegistrySelection {
                name: "example".to_owned(),
                index_digest,
                root_requirement: String::new(),
                versions: BTreeMap::from([("leaf".to_owned(), "1.0.0".to_owned())]),
            },
        )
        .unwrap();
        install(root.path(), None, &starting).unwrap();
        Self {
            root,
            index,
            starting,
            held_record,
        }
    }

    fn lock_bytes(&self) -> Vec<u8> {
        fs::read(self.root.path().join(LOCK_FILE)).unwrap()
    }
}

fn update_error(ctx: &Ctx, source: SourceFile<'_>, reviewed: &str) -> String {
    match update_pin(
        ctx,
        &BTreeSet::new(),
        source,
        Some(reviewed),
        &ctx.root.join(CERT_DIR),
        false,
    ) {
        Err(Stop::Message(message)) => message,
        Err(Stop::Diagnostics(diagnostics, map)) => {
            panic!(
                "unexpected update diagnostic: {}",
                diagnostics[0].render(&map)
            )
        }
        Ok(()) => panic!("update unexpectedly accepted proposal {reviewed}"),
    }
}

fn current_proposal(message: &str) -> &str {
    message
        .split_once("; current proposal is ")
        .and_then(|(_, after)| after.strip_suffix("; run --preview again"))
        .unwrap_or_else(|| panic!("expected a proposal mismatch, found {message}"))
}

#[test]
fn replay_distinguishes_locked_pins_from_the_full_registry_history() {
    let mut unselected = Pin {
        url: "https://github.com/example/leaf.git".to_owned(),
        revision: "b".repeat(40),
        sha256: "b".repeat(64),
    };
    let original = index_entry("leaf", "1.1.0", &unselected);
    let fixture = EditableRegistry::new(&[&original]);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(fixture.root.path().to_path_buf(), &reporter);
    let starting = fixture.lock_bytes();
    let index = ctx.root.join("next.toml");
    let pins = BTreeMap::new();
    let source = |expected, previous| SourceFile::Index {
        path: &index,
        expected,
        previous,
        pins: &pins,
    };

    unselected.revision = "c".repeat(40);
    let rewritten = index_entry("leaf", "1.1.0", &unselected);
    let digest = write_index(&index, &[&fixture.held_record, &rewritten]);
    let error = fetch_pins(
        &ctx,
        Some(source(Some(digest), Some(&fixture.index))),
        None,
        None,
        false,
    )
    .unwrap_err();
    assert!(error.contains("rewrites the previous snapshot"), "{error}");
    assert_eq!(fixture.lock_bytes(), starting);

    // Checking only the locked record succeeds against the same snapshot, but
    // an operator pin cannot turn replay into a fresh selection.
    fetch_pins(&ctx, Some(source(Some(digest), None)), None, None, false).unwrap();
    let move_leaf = BTreeMap::from([("leaf".to_owned(), "1.1.0".to_owned())]);
    let error = fetch_pins(
        &ctx,
        Some(SourceFile::Index {
            path: &index,
            expected: Some(digest),
            previous: None,
            pins: &move_leaf,
        }),
        None,
        None,
        false,
    )
    .unwrap_err();
    assert!(
        error.contains("operator --pin leaf=1.1.0, held version 1.0.0"),
        "{error}"
    );
    assert!(
        error.contains("app/Kamotsu.toml [dependencies.leaf] requires version \"^1\""),
        "{error}"
    );
    assert!(!store(&ctx.root).join(&unselected.sha256).exists());
    assert_eq!(fixture.lock_bytes(), starting);
}

#[test]
fn an_editable_update_requires_fresh_review_when_a_held_releases_advisory_changes() {
    let fixture = EditableRegistry::new(&[]);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(fixture.root.path().to_path_buf(), &reporter);
    let starting = fixture.lock_bytes();
    write_editable(
        &ctx.root,
        "app",
        "leaf = { registry = 'example', version = '~1.0' }\nlocal = { path = 'local' }\n",
    );
    write_editable(&ctx.root.join("local"), "local", "");

    let index = ctx.root.join("next.toml");
    let pins = BTreeMap::new();
    let source = |expected| SourceFile::Index {
        path: &index,
        expected: Some(expected),
        previous: Some(&fixture.index),
        pins: &pins,
    };
    let write_notice = |notice| {
        let held = format!(
            "{}yanked = true\nadvisory = {notice:?}\n",
            fixture.held_record
        );
        write_index(&index, &[&held])
    };
    let reviewed = source(write_notice("Known issue"));
    assert_eq!(
        update_from(&ctx, &BTreeSet::new(), reviewed, None, None, false),
        SUCCESS
    );
    let mismatch = update_error(&ctx, reviewed, "unreviewed");
    let previous_proposal = current_proposal(&mismatch);
    assert_eq!(fixture.lock_bytes(), starting);

    let new_digest = write_notice("Known issue with new mitigation");
    let changed = source(new_digest);
    let mismatch = update_error(&ctx, changed, previous_proposal);
    let new_proposal = current_proposal(&mismatch);
    assert_ne!(new_proposal, previous_proposal);
    assert_eq!(fixture.lock_bytes(), starting);
    assert_eq!(
        update_from(&ctx, &BTreeSet::new(), changed, None, None, false),
        SUCCESS
    );
    assert_eq!(fixture.lock_bytes(), starting);
    assert_eq!(
        update_from(
            &ctx,
            &BTreeSet::new(),
            changed,
            Some(new_proposal),
            None,
            false
        ),
        SUCCESS,
    );

    let applied = SourceLock::read(&ctx.root).unwrap();
    assert_eq!(applied.editable, ["app", "local"]);
    assert_eq!(applied.packages, fixture.starting.packages);
    assert_eq!(
        applied.edges["app"]["local"],
        graph::DependencyRequest::Path("local".to_owned())
    );
    assert_eq!(
        applied.edges["app"]["leaf"],
        graph::DependencyRequest::Registry(graph::RegistryRequest {
            registry: "example".to_owned(),
            version: "~1.0".to_owned(),
        }),
    );
    let selected = applied.registry.as_ref().unwrap();
    assert_eq!(selected.index_digest, new_digest);
    assert_eq!(
        selected.versions,
        fixture.starting.registry.as_ref().unwrap().versions
    );
    fetch_pins(&ctx, None, None, None, false).unwrap();
    assert_eq!(fixture.lock_bytes(), applied.bytes().unwrap());
}

#[test]
fn a_stale_install_cannot_overwrite_the_published_source_lock() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let location = store(root.path());
    let original = object(&location, "app", "1.0.0", &[], &[]);
    let winner = object(&location, "app", "1.1.0", &[], &[]);
    let stale = object(&location, "app", "1.2.0", &[], &[]);
    let starting = lock(&[("app", &original, &[])]);
    let winner = lock(&[("app", &winner, &[])]);
    let stale = lock(&[("app", &stale, &[])]);

    install(root.path(), None, &starting).unwrap();
    install(root.path(), Some(&starting), &winner).unwrap();
    let error = install(root.path(), Some(&starting), &stale).unwrap_err();
    assert!(error.contains("changed during acquisition"), "{error}");
    assert_eq!(
        fs::read(root.path().join(LOCK_FILE)).unwrap(),
        winner.bytes().unwrap()
    );
}

#[test]
fn auditing_exact_pins_uses_verified_manifest_versions_and_full_pin_identity() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let location = store(root.path());
    let app = object(&location, "app", "1.0.0", &["leaf"], &[]);
    let leaf = object(&location, "leaf", "1.2.3", &[], &[]);
    let starting = lock(&[("app", &app, &["leaf"]), ("leaf", &leaf, &[])]);
    install(root.path(), None, &starting).unwrap();

    let other_app = Pin {
        revision: "b".repeat(40),
        ..app
    };
    let index = root.path().join("known.toml");
    let digest = write_index(
        &index,
        &[
            &index_entry("app", "1.0.0", &other_app),
            &format!(
                "{}yanked = true\nadvisory = 'Use a newer release'\n",
                index_entry("leaf", "1.2.3", &leaf)
            ),
        ],
    );
    let (audit, unchanged) = audit_index(root.path(), &index, Some(digest)).unwrap();
    assert_eq!(audit.name, "example");
    assert_eq!(audit.index_digest, digest);
    assert_eq!(
        json!(audit.findings),
        json!([
            {"package":"app", "version":"1.0.0", "unknown":true, "yanked":false, "advisory":null},
            {"package":"leaf", "version":"1.2.3", "unknown":false, "yanked":true, "advisory":"Use a newer release"},
        ]),
    );
    assert_eq!(unchanged, starting);

    fs::write(
        location.join(&leaf.sha256).join("src/leaf.mkt"),
        "// modified",
    )
    .unwrap();
    let Err(error) = audit_index(root.path(), &index, Some(digest)) else {
        panic!("audit unexpectedly used a modified object");
    };
    assert!(
        error.contains("cannot load pinned leaf") && error.contains("SHA-256"),
        "{error}"
    );
    assert_eq!(
        fs::read(root.path().join(LOCK_FILE)).unwrap(),
        starting.bytes().unwrap()
    );
}

#[test]
fn bounds_cases_reuse_only_identical_locks_and_never_replace_the_active_selection() {
    use crate::bounds::{run, Options};
    let fixture = EditableRegistry::new(&[]);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(fixture.root.path().to_path_buf(), &reporter);
    let active = fixture.lock_bytes();
    let mut options = Options {
        index: Some(fixture.index.clone()),
        expect_index: Some(fixture.starting.registry.as_ref().unwrap().index_digest),
        ..Options::default()
    };
    assert_eq!(run(&ctx, &Options::default()), crate::commands::USAGE);
    assert_eq!(run(&ctx, &options), SUCCESS);
    let runs = ctx.target().join("kamotsu/bounds/v1");
    let directory = fs::read_dir(runs).unwrap().next().unwrap().unwrap().path();
    let joint = directory.join("joint").join(LOCK_FILE);
    let single = fs::read_dir(directory.join("one"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path()
        .join(LOCK_FILE);
    let selected = fs::read(&joint).unwrap();
    assert_eq!(fs::read(single).unwrap(), selected);
    let lock = SourceLock::parse(&selected).unwrap();
    assert_eq!(lock.registry.unwrap().versions["leaf"], "1.0.0");
    assert_eq!(run(&ctx, &options), SUCCESS);
    fs::write(&joint, b"foreign bytes").unwrap();
    assert_eq!(run(&ctx, &options), FAILURE);
    assert_eq!(fs::read(&joint).unwrap(), b"foreign bytes");
    for name in ["app", "leaf"] {
        options.pins = BTreeMap::from([(name.to_owned(), "1.1.0".to_owned())]);
        assert_eq!(run(&ctx, &options), FAILURE);
    }
    assert_eq!(fixture.lock_bytes(), active);
    assert!(!ctx.root.join("Kamotsu.lock").exists());
}

#[test]
fn relocated_bundle_replays_exact_pins_and_detects_an_edit_to_an_unused_file() {
    use crate::sources::bundle;
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let control = tmp.path().join("control");
    let objects = store(&control);
    let app = object(&objects, "app", "1.0.0", &["leaf"], &[]);
    let leaf = object(&objects, "leaf", "1.0.0", &[], &[("README", "original")]);
    let selection = lock(&[("app", &app, &["leaf"]), ("leaf", &leaf, &[])]);
    install(&control, None, &selection).unwrap();
    let reporter = Reporter::silent();
    let ctx = Ctx::new(control.clone(), &reporter);
    assert_eq!(fetch(&ctx, None, None, false), SUCCESS);
    let dest = tmp.path().join("bundle");
    assert_eq!(bundle::export(&ctx, &dest), SUCCESS);
    assert_eq!(bundle::export(&ctx, &dest), FAILURE);
    let relocated = tmp.path().join("relocated");
    fs::rename(&dest, &relocated).unwrap();
    fs::remove_dir_all(control).unwrap();
    let expected = selection.digest().unwrap();
    assert_eq!(bundle::verify(&ctx, &relocated, Some(expected)), SUCCESS);
    assert_eq!(
        bundle::verify(&ctx, &relocated, Some(digest(DigestKind::Source, b"other"))),
        FAILURE
    );
    fs::write(store(&relocated).join(leaf.sha256).join("README"), "edited").unwrap();
    assert_eq!(bundle::verify(&ctx, &relocated, Some(expected)), FAILURE);
}

/// A reviewed, entirely local registry selection. Replaying a held pin uses the
/// stored object, so these cases need neither Git nor a network connection.
fn pinned_registry(root: &Path) -> (SourceLock, PathBuf) {
    let objects = store(root);
    let app = object(&objects, "app", "1.0.0", &["leaf"], &[]);
    let leaf = object(&objects, "leaf", "1.0.0", &[], &[]);
    let index = root.join("index.toml");
    let index_digest = write_index(
        &index,
        &[
            &index_entry("app", "1.0.0", &app),
            &index_entry("leaf", "1.0.0", &leaf),
        ],
    );
    let registry = RegistrySelection {
        name: "example".into(),
        index_digest,
        root_requirement: "^1".into(),
        versions: BTreeMap::from([
            ("app".into(), "1.0.0".into()),
            ("leaf".into(), "1.0.0".into()),
        ]),
    };
    let exact = lock(&[("app", &app, &["leaf"]), ("leaf", &leaf, &[])]);
    let selected = SourceLock::new("app", exact.packages, exact.edges, Some(registry)).unwrap();
    install(root, None, &selected).unwrap();
    (selected, index)
}

#[test]
fn reviewing_a_new_registry_notice_changes_the_lock_only_after_approval() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let reporter = Reporter::silent();
    let ctx = Ctx::new(tmp.path().to_path_buf(), &reporter);
    let (old, index) = pinned_registry(&ctx.root);
    let next = ctx.root.join("next.toml");
    let notice = format!(
        "{}advisory = 'upgrade recommended'\n",
        index_entry("leaf", "1.0.0", &old.packages["leaf"])
    );
    let digest = write_index(
        &next,
        &[&index_entry("app", "1.0.0", &old.packages["app"]), &notice],
    );
    assert_eq!(index_digest(&ctx, &next), SUCCESS);
    assert_eq!(index_diff(&ctx, &index, &next), SUCCESS);
    let pins = BTreeMap::from([("leaf".into(), "1.0.0".into())]);
    let source = SourceFile::Index {
        path: &next,
        expected: Some(digest),
        previous: Some(&index),
        pins: &pins,
    };
    let packages = BTreeSet::from(["leaf".to_owned()]);
    assert_eq!(
        update_from(&ctx, &packages, source, None, None, false),
        SUCCESS
    );
    let message = match update_pin(
        &ctx,
        &packages,
        source,
        Some("stale"),
        &ctx.root.join(CERT_DIR),
        false,
    ) {
        Err(Stop::Message(message)) => message,
        _ => panic!("expected refusal with the current proposal digest"),
    };
    assert_eq!(SourceLock::read(&ctx.root).unwrap(), old);
    assert_eq!(
        update_from(
            &ctx,
            &packages,
            source,
            Some(current_proposal(&message)),
            None,
            false
        ),
        SUCCESS
    );
    let reviewed = SourceLock::read(&ctx.root).unwrap();
    assert_eq!(reviewed.packages, old.packages);
    assert_ne!(reviewed.digest().unwrap(), old.digest().unwrap());
    assert_eq!(reviewed.registry.unwrap().index_digest, digest);
}

#[test]
fn only_a_fully_pinned_release_can_be_verified_away_from_the_original_root() {
    use crate::{release, verify};
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let pinned = tmp.path().join("pinned");
    let (selection, _) = pinned_registry(&pinned);
    let editable = EditableRegistry::new(&[]);
    let reporter = Reporter::silent();
    let outside = Ctx::new(tmp.path().to_path_buf(), &reporter);
    for (root, lock, portable) in [
        (pinned.as_path(), &selection, true),
        (editable.root.path(), &editable.starting, false),
    ] {
        let ctx = Ctx::new(root.to_path_buf(), &reporter);
        let mut options = release::ReleaseOptions {
            locked: false,
            prove: crate::prove::ProveOptions {
                cache: None,
                jobs: 1,
                replay_produced: true,
            },
        };
        let built = release::release(&ctx, &options).unwrap();
        options.locked = true;
        assert_eq!(
            release::release(&ctx, &options).unwrap().ofuda_digest,
            built.ofuda_digest
        );
        let check = |context: &Ctx, expected| {
            verify::verify_expected(
                context,
                &built.ofuda,
                &built.artifact,
                None,
                &verify::VerifyOptions::default(),
                Some(expected),
            )
        };
        let bound = lock.digest().unwrap();
        assert!(
            matches!(check(&ctx, bound), verify::Outcome3::Accepted { ofuda, artifact, .. }
            if ofuda == built.ofuda_digest && artifact == built.artifact_digest)
        );
        assert!(matches!(
            check(&ctx, digest(DigestKind::Source, b"wrong lock")),
            verify::Outcome3::Refused { .. }
        ));
        if portable {
            assert!(matches!(
                check(&outside, bound),
                verify::Outcome3::Accepted { .. }
            ));
        } else {
            assert!(matches!(
                check(&outside, bound),
                verify::Outcome3::Refused { .. }
            ));
        }
    }
}

#[test]
fn pinned_replacements_must_preserve_the_catalog_layout_and_reach_every_override() {
    use crate::commands::plan;
    use crate::package::Replacement;
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let reporter = Reporter::silent();
    let (original, _) = pinned_registry(tmp.path());
    let local = tmp.path().join("local");
    let extra = tmp.path().join("extra");
    write_editable(&extra, "extra", "");
    let replacement = |name: &str, path: &Path| {
        Replacement::parse(&format!("{name}={}", path.display())).unwrap()
    };
    let mut ctx = Ctx::new(tmp.path().to_path_buf(), &reporter);
    ctx.request.replace.push(replacement("leaf", &local));
    assert_eq!(plan::run(&ctx, false), FAILURE);
    write_editable(&local, "wrong", "");
    assert_eq!(plan::run(&ctx, false), FAILURE);
    fs::remove_file(local.join("src/wrong.mkt")).unwrap();
    write_editable(&local, "leaf", "extra={path='../elsewhere'}\n");
    assert_eq!(plan::run(&ctx, false), FAILURE);
    write_editable(&local, "leaf", "extra={path='../extra'}\n");
    assert_eq!(plan::run(&ctx, false), FAILURE);
    ctx.request.replace.push(replacement("extra", &extra));
    assert_eq!(plan::run(&ctx, false), SUCCESS);
    assert_eq!(plan::why(&ctx, "extra", false), SUCCESS);
    write_editable(&local, "leaf", "");
    assert_eq!(plan::run(&ctx, false), FAILURE);
    assert_eq!(SourceLock::read(&ctx.root).unwrap(), original);
}
