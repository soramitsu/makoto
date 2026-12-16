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
    let mut outside = Ctx::new(tmp.path().to_path_buf(), &reporter);
    outside.request.unreviewed = true;
    for (root, lock, portable) in [
        (pinned.as_path(), &selection, true),
        (editable.root.path(), &editable.starting, false),
    ] {
        let mut ctx = Ctx::new(root.to_path_buf(), &reporter);
        ctx.request.unreviewed = true;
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

#[test]
fn fetching_an_index_checks_both_reviewed_digests_and_the_registry_identity() {
    let fixture = EditableRegistry::new(&[]);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(fixture.root.path().to_owned(), &reporter);
    let before = fixture.lock_bytes();
    let next = ctx.root.join("next.toml");
    let old_digest = Index::read(&fixture.index).unwrap().digest;
    let updated = format!(
        "{}advisory='review before upgrading'\n",
        fixture.held_record
    );
    let new_digest = write_index(&next, &[&updated]);
    assert_ne!(old_digest, new_digest);
    assert_eq!(index_digest(&ctx, &next), SUCCESS);
    assert_eq!(index_diff(&ctx, &fixture.index, &next), SUCCESS);
    let pins = BTreeMap::new();
    let source = |expected, previous| SourceFile::Index {
        path: &next,
        expected,
        previous,
        pins: &pins,
    };
    let locked = Some(&fixture.starting);
    for (expected, previous, lock, reason) in [
        (None, None, None, "supply --expect-index"),
        (
            Some(new_digest),
            Some(&fixture.index as &Path),
            None,
            "--previous-index requires",
        ),
        (
            Some(old_digest),
            None,
            locked,
            "registry index digest differs: expected",
        ),
        (None, None, locked, "supply --expect-index after review"),
        (
            Some(new_digest),
            Some(&next),
            locked,
            "is not the snapshot this lock was resolved against",
        ),
    ] {
        let error = source(expected, previous)
            .read_snapshot(&ctx, lock)
            .err()
            .expect("unreviewed index accepted");
        assert!(error.contains(reason), "{error}");
    }
    source(Some(new_digest), None)
        .read_snapshot(&ctx, None)
        .unwrap();
    source(Some(new_digest), Some(&fixture.index))
        .read_snapshot(&ctx, locked)
        .unwrap();
    let renamed = fs::read_to_string(&next)
        .unwrap()
        .replace("registry = 'example'", "registry = 'other'");
    fs::write(&next, renamed).unwrap();
    assert_eq!(index_diff(&ctx, &fixture.index, &next), FAILURE);
    let error = source(None, None)
        .read_snapshot(&ctx, locked)
        .err()
        .unwrap();
    assert!(error.contains("supplied index is `other`"), "{error}");
    assert_eq!(fixture.lock_bytes(), before);
}

#[test]
fn a_registry_replay_refuses_root_changes_and_reports_every_replaced_pin() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.path().to_owned(), &reporter);
    let (lock, index) = pinned_registry(root.path());
    let before = fs::read(ctx.root.join(LOCK_FILE)).unwrap();
    for (name, range, reason) in [
        (Some("other"), None, "selects root `app`"),
        (None, Some("*"), "root version requirement differs"),
    ] {
        let error = fetch_pins(&ctx, None, name, range, false).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let replay = |name: &str, version: &str| {
        let pins = BTreeMap::from([(name.to_owned(), version.to_owned())]);
        let source = SourceFile::Index {
            path: &index,
            expected: None,
            previous: None,
            pins: &pins,
        };
        fetch_pins(&ctx, Some(source), Some("app"), Some("^1"), false)
    };
    replay("app", "1.0.0").unwrap();
    assert!(replay("app", "2.0.0")
        .unwrap_err()
        .contains("requested root app ^1"));
    assert!(replay("extra", "1.0.0")
        .unwrap_err()
        .contains("outside the locked selection"));

    let mut app = lock.packages["app"].clone();
    app.revision = "b".repeat(40);
    let mut leaf = lock.packages["leaf"].clone();
    leaf.url = "https://github.com/another/leaf.git".into();
    let digest = write_index(
        &index,
        &[
            &index_entry("app", "1.0.0", &app),
            &index_entry("leaf", "2.0.0", &leaf),
        ],
    );
    let pins = BTreeMap::new();
    let source = SourceFile::Index {
        path: &index,
        expected: Some(digest),
        previous: None,
        pins: &pins,
    };
    let error = fetch_pins(&ctx, Some(source), None, None, false).unwrap_err();
    assert!(
        error.contains("registry record app@1.0.0 differs") && error.contains(&app.revision),
        "{error}"
    );
    assert!(
        error.contains("registry record leaf@1.0.0 differs")
            && error.contains(&format!(
                "absent; registry origin for leaf is now {}",
                leaf.url
            )),
        "{error}"
    );
    assert_eq!(fs::read(ctx.root.join(LOCK_FILE)).unwrap(), before);
}

#[test]
fn a_first_fetch_distinguishes_catalog_roots_from_editable_and_registry_requests() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.path().to_owned(), &reporter);
    let missing = Ctx::new(ctx.root.join("missing"), &reporter);
    assert!(fetch_pins(&missing, None, None, None, false)
        .unwrap_err()
        .contains("does not exist"));
    assert!(fetch_pins(&ctx, None, None, None, false)
        .unwrap_err()
        .contains("initial fetch requires --root"));
    let app = object(&store(root.path()), "app", "1.0.0", &[], &[]);
    let catalog = ctx.root.join("catalog.toml");
    let write = |pin: &Pin| {
        fs::write(
            &catalog,
            toml::to_string(&BTreeMap::from([(
                "libraries",
                BTreeMap::from([("app", pin)]),
            )]))
            .unwrap(),
        )
        .unwrap()
    };
    write(&app);
    let source = Some(SourceFile::Catalog(&catalog));
    for (name, range, reason) in [
        ("app", Some("^1"), "root version ranges require --index"),
        ("other", None, "catalog lacks required package"),
    ] {
        let error = fetch_pins(&ctx, source, Some(name), range, false).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    write_editable(root.path(), "app", "");
    for (file, name, reason) in [
        (None, Some("app"), "omit --root and --version"),
        (None, None, "use `kamotsu fetch --index"),
        (
            source,
            Some("app"),
            "choose a separate directory for pinned sources",
        ),
    ] {
        let error = fetch_pins(&ctx, file, name, None, false).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    assert!(!ctx.root.join(LOCK_FILE).exists());
    fs::remove_file(ctx.root.join("Kamotsu.toml")).unwrap();
    // A new selection requires a checkout even if its content is already in the store.
    let error = fetch_pins(&ctx, source, Some("app"), None, false).unwrap_err();
    assert!(
        error.contains("is missing offline and must be acquired"),
        "{error}"
    );
    install(root.path(), None, &lock(&[("app", &app, &[])])).unwrap();
    fetch_pins(&ctx, source, Some("app"), None, false).unwrap();
    let held = SourceLock::read(root.path()).unwrap();
    assert_eq!(held.packages["app"], app);
    let mut alternate = app;
    alternate.revision = "c".repeat(40);
    write(&alternate);
    let error = fetch_pins(&ctx, source, None, None, false).unwrap_err();
    assert!(error.contains("catalog pin for `app` differs"), "{error}");
    assert_eq!(SourceLock::read(root.path()).unwrap(), held);
}

#[test]
fn replay_validates_the_manifest_graph_and_overlays_only_the_root_proof_lock() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let (lock, _) = pinned_registry(root.path());
    let objects = store(root.path());
    let frozen: &[u8] = b"captured proof lock";
    fs::write(root.path().join("Kamotsu.lock"), b"later edit").unwrap();
    let graph = lock
        .checked_pinned_graph(&objects, Some(frozen))
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    assert_eq!(graph.nodes["app"].snapshot.lock(), Some(frozen));
    assert_eq!(graph.nodes["leaf"].snapshot.lock(), None);
    let from_disk = lock.graph(&objects, root.path()).unwrap();
    assert_eq!(
        from_disk.nodes["app"].snapshot.lock().unwrap(),
        b"later edit"
    );

    // The lock is structurally valid in both cases. Re-reading the exact
    // manifests is what detects stale edges and pins outside the closure.
    let mut stale = lock.clone();
    stale.edges.get_mut("app").unwrap().clear();
    let surplus = SourceLock::new("leaf", lock.packages, lock.edges, None).unwrap();
    for (edited, reason) in [
        (stale, "edges for `app` differ"),
        (surplus, "packages unreachable from `leaf`"),
    ] {
        let parsed = SourceLock::parse(&edited.bytes().unwrap()).unwrap();
        let error = parsed.graph(&objects, root.path()).err().unwrap();
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn format_three_rejects_malformed_source_boundaries_before_loading_objects() {
    let fixture = EditableRegistry::new(&[]);
    let held = &fixture.starting;
    let rejected = |change: fn(&mut SourceLock), reason: &str| {
        let mut edited = held.clone();
        change(&mut edited);
        let error = SourceLock::parse(&edited.bytes().unwrap()).unwrap_err();
        assert!(error.contains(reason), "{error}");
    };
    rejected(
        |l| l.registry.as_mut().unwrap().root_requirement = "*".into(),
        "format 3 has no root_requirement",
    );
    rejected(
        |l| l.editable.push("app".into()),
        "sorted unique editable names",
    );
    rejected(|l| l.editable.push("leaf".into()), "disjoint from its pins");
    rejected(
        |l| {
            l.edges.remove("leaf");
        },
        "one edge table per editable and pinned package",
    );
    rejected(
        |l| {
            l.edges.get_mut("app").unwrap().clear();
        },
        "package `leaf` unreachable from `app`",
    );
    rejected(
        |l| {
            l.edges.get_mut("app").unwrap().insert(
                "leaf".into(),
                graph::DependencyRequest::Path("../leaf".into()),
            );
        },
        "invalid path edge `app -> leaf`",
    );
    rejected(
        |l| {
            let edges = l.edges.get_mut("app").unwrap();
            let request = edges.remove("leaf").unwrap();
            edges.insert("missing".into(), request);
        },
        "no pin for `app -> missing`",
    );

    let error = held
        .checked_pinned_graph(&store(fixture.root.path()), None)
        .err()
        .unwrap();
    assert!(error
        .diagnostics
        .render(&error.map)
        .contains("requires an editable root directory"));
    assert_eq!(SourceLock::parse(&fixture.lock_bytes()).unwrap(), *held);
}

#[test]
fn registry_selection_and_editable_names_cannot_be_grafted_onto_exact_locks() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let (mut selected, _) = pinned_registry(root.path());
    selected.editable.push("app".into());
    assert!(SourceLock::parse(&selected.bytes().unwrap())
        .unwrap_err()
        .contains("format 2 cannot contain editable packages"));
    selected.editable.clear();
    selected.registry = None;
    assert!(SourceLock::parse(&selected.bytes().unwrap())
        .unwrap_err()
        .contains("invalid registry fields"));

    let mut exact = SourceLock::new("app", selected.packages, selected.edges, None).unwrap();
    let registry_edge = graph::DependencyRequest::Registry(graph::RegistryRequest {
        registry: "example".into(),
        version: "^1".into(),
    });
    exact
        .edges
        .get_mut("app")
        .unwrap()
        .insert("leaf".into(), registry_edge);
    assert!(SourceLock::parse(&exact.bytes().unwrap())
        .unwrap_err()
        .contains("registry edge without a registry selection"));
    exact.edges.remove("leaf");
    assert!(SourceLock::parse(&exact.bytes().unwrap())
        .unwrap_err()
        .contains("edge table for each package"));
}

#[test]
fn editable_fetch_reports_the_conflicting_declarations_before_acquisition() {
    let root = WorkDir::create(&std::env::temp_dir()).unwrap();
    let reporter = Reporter::silent();
    let app = root.path().join("app");
    let ctx = Ctx::new(app.clone(), &reporter);
    let index = root.path().join("index.toml");
    let leaf = object(&store(root.path()), "leaf", "1.0.0", &[], &[]);
    let expected = Some(write_index(&index, &[&index_entry("leaf", "1.0.0", &leaf)]));
    let pins = BTreeMap::new();
    let source = Some(SourceFile::Index {
        path: &index,
        expected,
        previous: None,
        pins: &pins,
    });
    let refusal = || {
        let error = fetch_pins(&ctx, source, None, None, false).unwrap_err();
        assert!(!app.join(LOCK_FILE).exists());
        error
    };
    write_editable(
        &app,
        "app",
        "left={path='../left'}\nleaf={path='../leaf'}\n",
    );
    write_editable(&root.path().join("left"), "left", "");
    write_editable(&root.path().join("leaf"), "leaf", "");
    assert!(refusal().contains("has only path declarations and needs no source lock"));
    write_editable(
        &root.path().join("left"),
        "left",
        "leaf={registry='foreign',version='^1'}\n",
    );
    let error = refusal();
    for expected in [
        "must name the supplied index `example`",
        "both editable and registry-selected",
        "app -> left -> leaf",
        "[dependencies.leaf] path \"../leaf\"",
        "registry \"foreign\", version \"^1\"",
    ] {
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn editing_a_registry_request_requires_reconciliation_in_the_original_registry() {
    let fixture = EditableRegistry::new(&[]);
    let reporter = Reporter::silent();
    let ctx = Ctx::new(fixture.root.path().to_owned(), &reporter);
    let before = fixture.lock_bytes();
    let pins = BTreeMap::new();
    let source = SourceFile::Index {
        path: &fixture.index,
        expected: None,
        previous: None,
        pins: &pins,
    };
    let refuse = |names: &[&str], file, expected: &str| {
        let targets = names.iter().map(|n| n.to_string()).collect();
        let Err(Stop::Message(error)) =
            update_pin(&ctx, &targets, file, None, &ctx.root.join(CERT_DIR), false)
        else {
            panic!("expected update refusal: {expected}");
        };
        assert!(error.contains(expected), "{error}");
        assert_eq!(fixture.lock_bytes(), before);
    };
    refuse(&[], source, "nothing to reconcile");
    refuse(&["app"], source, "has no pin to update");
    refuse(&["other"], source, "outside the source closure");
    refuse(
        &["leaf"],
        SourceFile::Catalog(&fixture.index),
        "update the editable root with --index",
    );
    write_editable(&ctx.root, "app", "leaf={registry='another',version='^1'}\n");
    refuse(&[], source, "changing registry needs a fresh selection");
    write_editable(&ctx.root, "app", "leaf={path='leaf'}\n");
    write_editable(&ctx.root.join("leaf"), "leaf", "");
    refuse(&["leaf"], source, "update target `leaf` is editable at");
}

#[test]
fn applying_an_editable_review_requires_the_original_objects_and_manifest_claims() {
    let fixture = EditableRegistry::new(&[]);
    let root = fixture.root.path();
    let load =
        |lock: &SourceLock| starting_pins(lock, root, &fixture.index, false, Some("reviewed"));
    let lock = &fixture.starting;
    assert!(load(lock).unwrap().contains_key("leaf"));
    let mut stale = lock.clone();
    stale
        .registry
        .as_mut()
        .unwrap()
        .versions
        .insert("leaf".into(), "1.1.0".into());
    assert!(load(&stale)
        .err()
        .unwrap()
        .contains("registry selected leaf 1.1.0 but its pinned Kamotsu.toml declares 1.0.0"));
    let mut stale = lock.clone();
    stale.edges.insert("leaf".into(), lock.edges["app"].clone());
    assert!(load(&stale)
        .err()
        .unwrap()
        .contains("edges for `leaf` differ"));
    let object = store(root).join(&lock.packages["leaf"].sha256);
    fs::rename(&object, root.join("held-aside")).unwrap();
    let error = load(lock).err().unwrap();
    assert!(
        error.contains("cannot apply reviewed proposal reviewed")
            && error.contains("run --preview again"),
        "{error}"
    );
    assert!(!object.exists());
}
