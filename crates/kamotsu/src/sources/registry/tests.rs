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
            "[package]\nname={:?}\nversion={:?}\nedition=\"2027\"\n[toolchain]\nmakoto=\"0.1.0\"\n[library]\nmodules=[\"libmod\"]\n[dependencies]\n", self.name, self.version);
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

fn read(entries: &[Package<'_>], name: &str, pin: &Pin) -> Result<Manifest> {
    entries
        .iter()
        .find(|e| e.name == name && &e.pin() == pin)
        .map(Package::manifest)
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
            .resolve("app", "*", &BTreeMap::new(), None, |name, pin| {
                assert!(
                    calls.insert((name.to_owned(), pin.revision.clone())),
                    "duplicate candidate acquisition"
                );
                read(entries, name, pin)
            })
            .unwrap();
        (index.digest, result)
    };
    let forward = solve(&entries);
    entries.reverse();
    assert_eq!(forward, solve(&entries));
    assert_eq!(forward.1["left"].0, "1.0.0");
    assert_eq!(forward.1["leaf"].0, "2.10.0");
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
        .resolve("app", "*", &BTreeMap::new(), None, |name, pin| {
            read(&entries, name, pin)
        })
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
        .resolve("app", "*", &BTreeMap::new(), None, |name, pin| {
            read(&entries, name, pin)
        })
        .unwrap();
    assert_eq!(result["b"].0, "1.0.0");
    let err = registry
        .resolve("app", "*", &BTreeMap::new(), None, |name, pin| {
            let mut manifest = read(&entries, name, pin)?;
            if name == "b" {
                manifest.version = "4.0.0".into();
            }
            Ok(manifest)
        })
        .unwrap_err();
    assert!(
        err.contains("selected b@2.0.0") && err.contains("declares b@4.0.0"),
        "{err}"
    );
}

#[test]
fn unrelated_historical_pins_are_available_after_removal_or_yanking() {
    let old = Package::new("legacy", "1.1.0", &[]);
    let entries = [
        Package::new("app", "1.0.0", &[("legacy", "*"), ("upgrade", "*")]),
        Package::new("upgrade", "1.0.0", &[]),
        Package::new("upgrade", "2.0.0", &[]),
        Package {
            yanked: true,
            ..Package::new("legacy", "1.2.0", &[])
        },
    ];
    let locked = BTreeMap::from([
        ("legacy".into(), old.pin()),
        ("upgrade".into(), entries[1].pin()),
        ("app".into(), entries[0].pin()),
    ]);
    let index = index(&entries);
    let result = index
        .resolve("app", "*", &locked, Some("upgrade"), |name, pin| {
            if name == old.name && pin == &old.pin() {
                Ok(old.manifest())
            } else {
                read(&entries, name, pin)
            }
        })
        .unwrap();
    assert_eq!(result["legacy"].0, "1.1.0");
    assert_eq!(result["upgrade"].0, "2.0.0");
    assert!(index
        .resolve("app", "*", &BTreeMap::new(), None, |name, pin| read(
            &entries, name, pin
        ))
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
        .map(|e| (e.name.to_owned(), e.pin()))
        .collect();
    let solve = |entries: &[Package]| {
        index(entries).resolve("app", "*", &locked, Some("target"), |name, pin| {
            read(entries, name, pin)
        })
    };
    let err = solve(&entries).unwrap_err();
    assert!(
        err.contains("support is held") && err.contains("target@2.0.0"),
        "{err}"
    );
    entries.push(Package::new("target", "1.1.0", &[("support", "^1")]));
    assert_eq!(solve(&entries).unwrap()["target"].0, "1.1.0");
}
