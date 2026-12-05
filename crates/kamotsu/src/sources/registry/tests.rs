use super::*;
use makoto_base::FileId;

struct Package<'a> {
    name: &'a str,
    version: &'a str,
    deps: &'a [(&'a str, &'a str)],
    yanked: bool,
}

impl<'a> Package<'a> {
    fn new(name: &'a str, version: &'a str, deps: &'a [(&'a str, &'a str)]) -> Self {
        Self {
            name,
            version,
            deps,
            yanked: false,
        }
    }

    fn pin(&self) -> Pin {
        let sha256 = digest(
            DigestKind::Source,
            format!("{}@{}", self.name, self.version).as_bytes(),
        )
        .to_hex();
        Pin {
            url: format!("https://github.com/fixtures/{}", self.name),
            revision: sha256[..40].into(),
            sha256,
        }
    }

    fn manifest(&self) -> Manifest {
        let mut text = format!(
            "[package]\nname={:?}\nversion={:?}\nedition=\"2027\"\n[toolchain]\nmakoto=\"0.1.0\"\n[library]\nmodules=[{:?}]\n[dependencies]\n", self.name, self.version, self.name);
        for (name, range) in self.deps {
            text.push_str(&format!(
                "{name}={{ registry=\"examples\", version={range:?} }}\n"
            ));
        }
        ofuda::parse_manifest(&text, FileId(0)).unwrap()
    }

    fn entry(&self) -> String {
        let pin = self.pin();
        format!("[[packages]]\nname={:?}\nversion={:?}\nurl={:?}\nrevision={:?}\nsha256={:?}\nyanked={}\n",
            self.name,self.version,pin.url,pin.revision,pin.sha256,self.yanked)
    }
}

fn index(entries: &[Package<'_>]) -> Index {
    Index::parse(&format!(
        "format=1\nregistry=\"examples\"\n{}",
        entries.iter().map(Package::entry).collect::<String>()
    ))
    .unwrap()
}

fn read(entries: &[Package<'_>], name: &str, pin: &Pin) -> Result<CandidateManifest> {
    entries
        .iter()
        .find(|e| e.name == name && &e.pin() == pin)
        .map(|p| CandidateManifest {
            manifest: p.manifest(),
            binary_modules: BTreeSet::new(),
        })
        .ok_or_else(|| format!("unexpected acquisition of {name} at {}", pin.revision))
}

#[test]
fn backtracks_to_a_compatible_release_and_ignores_index_order() {
    let mut entries = [
        Package::new("app", "1.0.0", &[("left", "*"), ("right", "*")]),
        Package::new("left", "1.0.0", &[("leaf", "^2")]),
        Package::new("left", "2.0.0", &[("leaf", "^1")]),
        Package::new("right", "1.0.0", &[("leaf", "^2")]),
        Package::new("leaf", "1.10.0", &[]),
        Package::new("leaf", "2.9.0", &[]),
        Package::new("leaf", "2.10.0", &[]),
    ];
    let solve = |entries: &[Package]| {
        let index = index(entries);
        let mut calls = std::collections::BTreeSet::new();
        let result = index
            .resolve(
                "app",
                "*",
                &BTreeMap::new(),
                None,
                &BTreeMap::new(),
                |name, pin| {
                    assert!(
                        calls.insert((name.to_owned(), pin.revision.clone())),
                        "duplicate candidate acquisition"
                    );
                    read(entries, name, pin)
                },
            )
            .unwrap();
        (index.digest, result)
    };
    let forward = solve(&entries);
    entries.reverse();
    assert_eq!(forward, solve(&entries));
    assert_eq!(forward.1.selected["left"].0, "1.0.0");
    assert_eq!(forward.1.selected["leaf"].0, "2.10.0");
}

#[test]
fn conflict_identifies_both_declaring_manifests_and_paths() {
    let entries = [
        Package::new("app", "1.0.0", &[("a", "*"), ("b", "*")]),
        Package::new("a", "1.0.0", &[("leaf", "^1")]),
        Package::new("b", "1.0.0", &[("leaf", "^2")]),
        Package::new("leaf", "1.2.0", &[]),
        Package::new("leaf", "2.3.0", &[]),
    ];
    let err = index(&entries)
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            None,
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap_err();
    for expected in [
        "[2.3.0, 1.2.0]",
        "app@1.0.0 -> a@1.0.0: a/Kamotsu.toml [dependencies.leaf] requires version \"^1\"",
        "app@1.0.0 -> b@1.0.0: b/Kamotsu.toml [dependencies.leaf] requires version \"^2\"",
    ] {
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn a_cyclic_latest_version_can_backtrack_and_a_mismatched_pin_cannot() {
    let entries = [
        Package::new("app", "1.0.0", &[("a", "*"), ("b", "*")]),
        Package::new("a", "1.0.0", &[("b", "*")]),
        Package::new("b", "2.0.0", &[("a", "*")]),
        Package::new("b", "1.0.0", &[]),
    ];
    let registry = index(&entries);
    let result = registry
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            None,
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap();
    assert_eq!(result.selected["b"].0, "1.0.0");
    let err = registry
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            None,
            &BTreeMap::new(),
            |name, pin| {
                let mut candidate = read(&entries, name, pin)?;
                if name == "b" {
                    candidate.manifest.version = "4.0.0".into();
                }
                Ok(candidate)
            },
        )
        .unwrap_err();
    assert!(
        err.contains("selected b@2.0.0") && err.contains("declares b@4.0.0"),
        "{err}"
    );
}

#[test]
fn a_yank_is_available_at_its_locked_pin_but_a_removed_pin_is_refused() {
    let entries = [
        Package::new("app", "1.0.0", &[("legacy", "*"), ("upgrade", "*")]),
        Package::new("upgrade", "1.0.0", &[]),
        Package::new("upgrade", "2.0.0", &[]),
        Package {
            yanked: true,
            ..Package::new("legacy", "1.1.0", &[])
        },
    ];
    let locked = entries
        .iter()
        .filter(|e| e.version != "2.0.0")
        .map(|e| (e.name.to_owned(), (e.version.to_owned(), e.pin())))
        .collect();
    let mut registry = index(&entries);
    // An unrelated update reproduces the held (name, version), even when a
    // newly added record claims that the old Git commit supplies a new version.
    let legacy = registry.packages.get_mut("legacy").unwrap();
    let mut mislabeled = legacy[0].clone();
    mislabeled.version = "9.0.0".into();
    mislabeled.yanked = false;
    legacy.insert(0, mislabeled);
    let result = registry
        .resolve(
            "app",
            "*",
            &locked,
            Some("upgrade"),
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap();
    assert_eq!(result.selected["legacy"].0, "1.1.0");
    assert_eq!(result.selected["upgrade"].0, "2.0.0");
    assert!(index(&entries[..3])
        .resolve(
            "app",
            "*",
            &locked,
            Some("upgrade"),
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin)
        )
        .unwrap_err()
        .contains("lacks the reviewed Git pin for legacy"));
    assert!(index(&entries)
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            None,
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin)
        )
        .unwrap_err()
        .contains("no compatible registry version of legacy"));
}

#[test]
fn targeted_update_explains_a_held_dependency_before_returning_a_noop() {
    let mut entries = vec![
        Package::new("app", "1.0.0", &[("target", "*")]),
        Package::new("target", "1.0.0", &[("support", "^1")]),
        Package::new("support", "1.0.0", &[]),
        Package::new("target", "2.0.0", &[("support", "^2")]),
        Package::new("support", "2.0.0", &[]),
    ];
    let locked = entries[..3]
        .iter()
        .map(|e| (e.name.to_owned(), (e.version.to_owned(), e.pin())))
        .collect();
    let solve = |entries: &[Package]| {
        index(entries).resolve(
            "app",
            "*",
            &locked,
            Some("target"),
            &BTreeMap::new(),
            |name, pin| read(entries, name, pin),
        )
    };
    let err = solve(&entries).unwrap_err();
    assert!(
        err.contains("support is held") && err.contains("target@2.0.0"),
        "{err}"
    );
    entries.push(Package::new("target", "1.1.0", &[("support", "^1")]));
    assert_eq!(solve(&entries).unwrap().selected["target"].0, "1.1.0");
}
