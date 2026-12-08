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
