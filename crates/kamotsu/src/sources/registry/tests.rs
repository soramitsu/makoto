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

    /// A range may name its registry as `registry:range`, and `path` declares a sibling path.
    fn text(&self) -> String {
        let mut text = format!(
            "[package]\nname={:?}\nversion={:?}\nedition=\"2027\"\n[toolchain]\nmakoto=\"0.1.0\"\n[library]\nmodules=[{:?}]\n[dependencies]\n", self.name, self.version, self.name);
        for (name, range) in self.deps {
            let (registry, range) = range.split_once(':').unwrap_or(("examples", range));
            if *range == *"path" {
                text.push_str(&format!("{name}={{ path=\"../{name}\" }}\n"));
            } else {
                text.push_str(&format!(
                    "{name}={{ registry={registry:?}, version={range:?} }}\n"
                ));
            }
        }
        text
    }

    fn manifest(&self) -> Manifest {
        ofuda::parse_manifest(&self.text(), FileId(0)).unwrap()
    }

    fn entry(&self) -> String {
        let pin = self.pin();
        format!("[[packages]]\nname={:?}\nversion={:?}\nurl={:?}\nrevision={:?}\nsha256={:?}\nyanked={}\n",
            self.name,self.version,pin.url,pin.revision,pin.sha256,self.yanked)
    }
}

fn targets(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|name| name.to_string()).collect()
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
            locations: declaration_lines(&p.text(), &p.manifest()),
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
                &BTreeSet::new(),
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
            &BTreeSet::new(),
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
            &BTreeSet::new(),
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
            &BTreeSet::new(),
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
            &targets(&["upgrade"]),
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
            &targets(&["upgrade"]),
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
            &BTreeSet::new(),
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
            &targets(&["target"]),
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

fn lock(entries: &[Package<'_>], versions: &[(&str, &str)]) -> Solution {
    versions
        .iter()
        .map(|(name, version)| {
            let entry = entries
                .iter()
                .find(|e| e.name == *name && e.version == *version)
                .unwrap();
            (name.to_string(), (version.to_string(), entry.pin()))
        })
        .collect()
}

fn passed<'a>(result: &'a Resolution, name: &str, version: &str) -> &'a Bypass {
    result
        .bypassed
        .iter()
        .find(|b| b.name == name && b.version == version)
        .unwrap_or_else(|| panic!("no record for {name}@{version}: {:?}", result.bypassed))
}

#[test]
fn packages_that_need_each_other_move_together_and_every_other_pin_is_held() {
    let mut entries = vec![
        Package::new("app", "1.0.0", &[("a", "*"), ("b", "*"), ("c", "*")]),
        Package::new("a", "1.0.0", &[("b", "^1")]),
        Package::new("a", "2.0.0", &[("b", "^2")]),
        Package::new("b", "1.0.0", &[]),
        Package::new("b", "2.0.0", &[]),
        Package::new("c", "1.0.0", &[]),
        Package::new("c", "1.1.0", &[]),
    ];
    let start = [
        ("app", "1.0.0"),
        ("a", "1.0.0"),
        ("b", "1.0.0"),
        ("c", "1.0.0"),
    ];
    let locked = lock(&entries, &start);
    let solve = |entries: &[Package], names: &[&str]| {
        index(entries).resolve(
            "app",
            "*",
            &locked,
            &targets(names),
            &BTreeMap::new(),
            |name, pin| read(entries, name, pin),
        )
    };
    let err = solve(&entries, &["a"]).unwrap_err();
    for expected in [
        "update target a can only stay at 1.0.0",
        "a@2.0.0 is not taken: held b@1.0.0 would have to move",
        "app@1.0.0 -> a@2.0.0: a/Kamotsu.toml [dependencies.b] requires version \"^2\"",
        "name b in the update as well",
    ] {
        assert!(err.contains(expected), "{expected}: {err}");
    }
    assert!(err.starts_with("update target a"), "{err}");
    let err = solve(&entries, &["b"]).unwrap_err();
    for expected in [
        "update target b can only stay at 1.0.0",
        "b@2.0.0 is not taken: held a@1.0.0 would have to move",
        "app@1.0.0 -> a@1.0.0: a/Kamotsu.toml [dependencies.b] requires version \"^1\"",
        "name a in the update as well",
    ] {
        assert!(err.contains(expected), "{expected}: {err}");
    }
    let joint = solve(&entries, &["a", "b"]).unwrap();
    assert_eq!(joint.selected["a"].0, "2.0.0");
    assert_eq!(joint.selected["b"].0, "2.0.0");
    assert_eq!(joint.selected["c"], locked["c"]);
    assert_eq!(joint, solve(&entries, &["b", "a"]).unwrap());
    // c is held, so its newer release is never a candidate and never reported.
    assert!(!joint.bypassed.iter().any(|b| b.name == "c"), "{joint:?}");

    // An intermediate release admissible beside the held pin is selected, and both
    // directions report the release not taken with the held release that blocks it.
    entries.push(Package::new("a", "1.5.0", &[("b", "^1")]));
    entries.push(Package::new("b", "1.5.0", &[]));
    for (target, version, other) in [("a", "1.5.0", "b"), ("b", "1.5.0", "a")] {
        let result = solve(&entries, &[target]).unwrap();
        assert_eq!(result.selected[target].0, version);
        assert_eq!(result.selected[other], locked[other]);
        let newest = passed(&result, target, "2.0.0");
        assert_eq!(newest.kind, Skip::Excluded, "{newest:?}");
        let held: Vec<_> = newest
            .held
            .iter()
            .map(|h| (h.package.as_str(), h.version.as_str()))
            .collect();
        assert_eq!(held, [(other, "1.0.0")], "{newest:?}");
        assert!(
            newest.held.iter().all(|h| !h.declarations.is_empty()),
            "{newest:?}"
        );
    }
}

#[test]
fn a_range_in_the_root_manifest_excludes_without_refusing_the_update() {
    let entries = [
        Package::new("app", "1.0.0", &[("a", "^1")]),
        Package::new("a", "1.0.0", &[]),
        Package::new("a", "2.0.0", &[]),
    ];
    let locked = lock(&entries, &[("app", "1.0.0"), ("a", "1.0.0")]);
    let result = index(&entries)
        .resolve(
            "app",
            "*",
            &locked,
            &targets(&["a"]),
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap();
    assert_eq!(result.selected, locked);
    let newest = passed(&result, "a", "2.0.0");
    assert_eq!(newest.kind, Skip::Excluded);
    assert!(newest.held.is_empty());
    assert!(
        newest
            .reason
            .contains("app/Kamotsu.toml [dependencies.a] requires version \"^1\""),
        "{newest:?}"
    );
}

#[test]
fn an_update_target_the_selection_drops_is_refused() {
    let entries = [
        Package::new("app", "1.0.0", &[("a", "*")]),
        Package::new("a", "1.0.0", &[("x", "*")]),
        Package::new("a", "2.0.0", &[]),
        Package::new("x", "1.0.0", &[]),
    ];
    let locked = lock(
        &entries,
        &[("app", "1.0.0"), ("a", "1.0.0"), ("x", "1.0.0")],
    );
    let solve = |names: &[&str]| {
        index(&entries).resolve(
            "app",
            "*",
            &locked,
            &targets(names),
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
    };
    let err = solve(&["a", "x"]).unwrap_err();
    assert!(err.contains("update target x is not reached"), "{err}");
    let alone = solve(&["a"]).unwrap();
    assert_eq!(alone.selected["a"].0, "2.0.0");
    assert!(!alone.selected.contains_key("x"));
}

#[test]
fn releasing_a_path_target_in_a_set_still_needs_a_root_range_or_a_pin() {
    let entries = [
        Package::new("app", "1.0.0", &[("a", "*"), ("b", "*")]),
        Package::new("a", "1.0.0", &[("leaf", "path")]),
        Package::new("b", "1.0.0", &[("leaf", "^1")]),
        Package::new("b", "2.0.0", &[("leaf", "^2")]),
        Package::new("leaf", "1.0.0", &[]),
        Package::new("leaf", "2.0.0", &[]),
    ];
    let start = [
        ("app", "1.0.0"),
        ("a", "1.0.0"),
        ("b", "1.0.0"),
        ("leaf", "1.0.0"),
    ];
    let locked = lock(&entries, &start);
    let solve = |pins: &BTreeMap<String, String>| {
        index(&entries).resolve(
            "app",
            "*",
            &locked,
            &targets(&["leaf", "b"]),
            pins,
            |name, pin| read(&entries, name, pin),
        )
    };
    let err = solve(&BTreeMap::new()).unwrap_err();
    for expected in [
        "unranged path dependency leaf",
        "a/Kamotsu.toml [dependencies.leaf] requires path \"../leaf\"",
        "--pin leaf=VERSION",
    ] {
        assert!(err.contains(expected), "{expected}: {err}");
    }
    let pinned = solve(&BTreeMap::from([("leaf".into(), "2.0.0".into())])).unwrap();
    assert_eq!(pinned.selected["leaf"].0, "2.0.0");
    assert_eq!(pinned.selected["b"].0, "2.0.0");
    assert_eq!(pinned.selected["a"], locked["a"]);
}

#[test]
fn a_registry_conflict_names_every_request_in_either_parent_order() {
    for (home, away) in [("p", "q"), ("q", "p")] {
        let entries = [
            Package::new("app", "1.0.0", &[("p", "*"), ("q", "*")]),
            Package::new(home, "1.0.0", &[("leaf", "^1")]),
            Package::new(away, "1.0.0", &[("leaf", "away:^1")]),
            Package::new("leaf", "1.0.0", &[]),
        ];
        let err = index(&entries)
            .resolve(
                "app",
                "*",
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                |name, pin| read(&entries, name, pin),
            )
            .unwrap_err();
        for expected in [
            "conflicting registries for leaf: the supplied index is registry \"examples\"".to_owned(),
            format!("app@1.0.0 -> {home}@1.0.0: {home}/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"examples\""),
            format!("app@1.0.0 -> {away}@1.0.0: {away}/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"away\""),
            format!("rejected {away}@1.0.0:"),
        ] {
            assert!(err.contains(&expected), "{expected}: {err}");
        }
    }
}

#[test]
fn a_candidate_asking_for_another_registry_is_bypassed_and_the_root_or_a_held_release_refuses() {
    let entries = [
        Package::new("app", "1.0.0", &[("p", "*"), ("q", "*")]),
        Package::new("p", "1.0.0", &[("leaf", "^1")]),
        Package::new("q", "2.0.0", &[("leaf", "away:^1")]),
        Package::new("q", "1.0.0", &[("leaf", "^1")]),
        Package::new("leaf", "1.0.0", &[]),
    ];
    let result = index(&entries)
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap();
    assert_eq!(result.selected["q"].0, "1.0.0");
    let newest = passed(&result, "q", "2.0.0");
    assert_eq!(newest.kind, Skip::Bypassed);
    for expected in [
        "p/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"examples\"",
        "q/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"away\"",
    ] {
        assert!(newest.reason.contains(expected), "{expected}: {newest:?}");
    }

    let root = [
        Package::new("app", "1.0.0", &[("leaf", "away:^1")]),
        Package::new("app", "0.9.0", &[("leaf", "^1")]),
        Package::new("leaf", "1.0.0", &[]),
    ];
    let err = index(&root)
        .resolve(
            "app",
            "*",
            &BTreeMap::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            |name, pin| read(&root, name, pin),
        )
        .unwrap_err();
    assert!(
        err.contains("app@1.0.0: app/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"away\"")
            && err.contains("must name registry \"examples\""),
        "{err}"
    );

    let held = [
        Package::new("app", "1.0.0", &[("h", "*")]),
        Package::new("h", "1.0.0", &[("leaf", "away:^1")]),
        Package::new("h", "2.0.0", &[]),
        Package::new("leaf", "1.0.0", &[]),
    ];
    let locked = lock(
        &held,
        &[("app", "1.0.0"), ("h", "1.0.0"), ("leaf", "1.0.0")],
    );
    let err = index(&held)
        .resolve(
            "app",
            "*",
            &locked,
            &targets(&["leaf"]),
            &BTreeMap::new(),
            |name, pin| read(&held, name, pin),
        )
        .unwrap_err();
    assert!(
        err.contains("conflicting registries for leaf") && err.contains("must name registry"),
        "{err}"
    );
}

/// Read a candidate, giving `name@version` another toolchain.
fn foreign_toolchain(
    entries: &[Package<'_>],
    foreign: (&str, &str),
    name: &str,
    pin: &Pin,
) -> Result<CandidateManifest> {
    let mut candidate = read(entries, name, pin)?;
    if (name, candidate.manifest.version.as_str()) == foreign {
        candidate.manifest.toolchain = "9.0.0".into();
    }
    Ok(candidate)
}

#[test]
fn a_release_is_bypassed_only_when_every_cause_on_its_branch_is_an_r8_rejection() {
    // a@2 needs x ^2 and the only x@2 needs another toolchain. No range, pin or
    // named package can admit a@2, so it is bypassed, and the reason names x@2.
    let chain = [
        Package::new("app", "1.0.0", &[("a", "*")]),
        Package::new("a", "1.0.0", &[("x", "^1")]),
        Package::new("a", "2.0.0", &[("x", "^2")]),
        Package::new("x", "1.0.0", &[]),
        Package::new("x", "2.0.0", &[]),
    ];
    let locked = lock(&chain, &[("app", "1.0.0"), ("a", "1.0.0"), ("x", "1.0.0")]);
    for (locked, names) in [(BTreeMap::new(), &[][..]), (locked, &["a", "x"][..])] {
        let result = index(&chain)
            .resolve(
                "app",
                "*",
                &locked,
                &targets(names),
                &BTreeMap::new(),
                |name, pin| foreign_toolchain(&chain, ("x", "2.0.0"), name, pin),
            )
            .unwrap();
        assert_eq!(result.selected["a"].0, "1.0.0");
        let newest = passed(&result, "a", "2.0.0");
        assert_eq!(newest.kind, Skip::Bypassed, "{newest:?}");
        assert!(newest.held.is_empty(), "{newest:?}");
        assert!(
            newest.reason.contains("rejected x@2.0.0") && newest.reason.contains("toolchain 9.0.0"),
            "{newest:?}"
        );
    }

    // x@2.1 needs another toolchain and x@2.0 needs the held y to move. Naming y could
    // admit a@2, so it is excluded and names the held release.
    let mixed = [
        Package::new("app", "1.0.0", &[("a", "*"), ("y", "*")]),
        Package::new("a", "1.0.0", &[("x", "^1")]),
        Package::new("a", "1.5.0", &[("x", "^1")]),
        Package::new("a", "2.0.0", &[("x", "^2")]),
        Package::new("x", "1.0.0", &[("y", "^1")]),
        Package::new("x", "2.0.0", &[("y", "^2")]),
        Package::new("x", "2.1.0", &[("y", "^1")]),
        Package::new("y", "1.0.0", &[]),
        Package::new("y", "2.0.0", &[]),
    ];
    let start = [
        ("app", "1.0.0"),
        ("a", "1.0.0"),
        ("x", "1.0.0"),
        ("y", "1.0.0"),
    ];
    let locked = lock(&mixed, &start);
    let result = index(&mixed)
        .resolve(
            "app",
            "*",
            &locked,
            &targets(&["a", "x"]),
            &BTreeMap::new(),
            |name, pin| foreign_toolchain(&mixed, ("x", "2.1.0"), name, pin),
        )
        .unwrap();
    assert_eq!(result.selected["a"].0, "1.5.0");
    assert_eq!(result.selected["y"], locked["y"]);
    let newest = passed(&result, "a", "2.0.0");
    assert_eq!(newest.kind, Skip::Excluded, "{newest:?}");
    let held: Vec<_> = newest
        .held
        .iter()
        .map(|h| (h.package.as_str(), h.version.as_str()))
        .collect();
    assert_eq!(held, [("y", "1.0.0")], "{newest:?}");
    assert!(
        newest.reason.contains("rejected x@2.1.0") && newest.reason.contains("y is held at 1.0.0"),
        "{newest:?}"
    );
}

fn bounds(
    entries: &[Package<'_>],
    locked: &Solution,
    pins: &[(&str, &str)],
) -> Result<Resolution> {
    let pins = pins
        .iter()
        .map(|(name, version)| (name.to_string(), version.to_string()))
        .collect();
    index(entries).solve(
        "app",
        "*",
        locked,
        Release::Bounds,
        &pins,
        |name, pin| read(entries, name, pin),
    )
}

#[test]
fn a_bounds_case_holds_only_the_pinned_root_and_path_only_bindings() {
    let mut entries = vec![
        Package::new("app", "1.0.0", &[("a", "^1"), ("b", "^1")]),
        Package::new("app", "1.1.0", &[("a", "^1"), ("b", "^1")]),
        Package::new("a", "1.0.0", &[("leaf", "path")]),
        Package::new("a", "1.1.0", &[("leaf", "path")]),
        Package::new("b", "1.0.0", &[]),
        Package::new("b", "1.2.0", &[]),
        Package::new("b", "1.3.0", &[]),
        Package::new("leaf", "1.0.0", &[]),
        Package::new("leaf", "2.0.0", &[]),
    ];
    entries[6].yanked = true;
    let start = [
        ("app", "1.0.0"),
        ("a", "1.0.0"),
        ("b", "1.0.0"),
        ("leaf", "1.0.0"),
    ];
    let locked = lock(&entries, &start);
    let versions = |result: &Resolution| {
        result
            .selected
            .iter()
            .map(|(name, (version, _))| format!("{name} {version}"))
            .collect::<Vec<_>>()
    };
    // The root stays, a pinned floor is forced, every other range is chosen afresh with
    // yanked releases skipped, and the path-only leaf keeps its starting binding.
    let floor = bounds(&entries, &locked, &[("a", "1.0.0")]).unwrap();
    assert_eq!(versions(&floor), ["a 1.0.0", "app 1.0.0", "b 1.2.0", "leaf 1.0.0"]);
    assert_eq!(floor.selected["leaf"], locked["leaf"]);
    let fresh = bounds(&entries, &locked, &[]).unwrap();
    assert_eq!(versions(&fresh), ["a 1.1.0", "app 1.0.0", "b 1.2.0", "leaf 1.0.0"]);
    // A pin releases the path-only binding, and a pin the case never reaches imposes nothing.
    let pinned = bounds(&entries, &locked, &[("leaf", "2.0.0"), ("unused", "1.0.0")]).unwrap();
    assert_eq!(pinned.selected["leaf"].0, "2.0.0");
    let err = index(&entries)
        .resolve(
            "app",
            "*",
            &locked,
            &targets(&["b"]),
            &BTreeMap::from([("unused".into(), "1.0.0".into())]),
            |name, pin| read(&entries, name, pin),
        )
        .unwrap_err();
    assert!(err.contains("outside the selected graph"), "{err}");

    // Without a starting binding the path-only package needs a pin.
    let unbound = lock(&entries, &start[..3]);
    let err = bounds(&entries, &unbound, &[]).unwrap_err();
    for expected in [
        "unranged path dependency leaf",
        "a/Kamotsu.toml [dependencies.leaf] requires path \"../leaf\"",
        "--pin leaf=VERSION",
    ] {
        assert!(err.contains(expected), "{expected}: {err}");
    }
    assert_eq!(
        bounds(&entries, &unbound, &[("leaf", "1.0.0")]).unwrap().selected["leaf"].0,
        "1.0.0"
    );

    // A pin outside the starting root's release cannot move the held root.
    let err = bounds(&entries, &locked, &[("app", "1.1.0")]).unwrap_err();
    assert!(err.contains("no compatible registry version of app"), "{err}");
}

#[test]
fn a_path_edge_found_after_a_fresh_choice_restores_the_starting_binding() {
    // `c` is chosen at depth 2 before `n`, whose path declaration reaches it.
    let entries = [
        Package::new("app", "1.0.0", &[("a", "^1"), ("m", "^1")]),
        Package::new("a", "1.0.0", &[("c", "^1")]),
        Package::new("m", "1.0.0", &[("n", "^1")]),
        Package::new("n", "1.0.0", &[("c", "path")]),
        Package::new("c", "1.0.0", &[]),
        Package::new("c", "1.5.0", &[]),
    ];
    let start = [
        ("app", "1.0.0"),
        ("a", "1.0.0"),
        ("m", "1.0.0"),
        ("n", "1.0.0"),
        ("c", "1.0.0"),
    ];
    let locked = lock(&entries, &start);
    let result = bounds(&entries, &locked, &[]).unwrap();
    assert_eq!(result.selected, locked);
    let passed_over = passed(&result, "c", "1.5.0");
    assert!(
        passed_over.reason.contains("a path declaration reaches c and neither a root range nor a pin does"),
        "{passed_over:?}"
    );
    assert_eq!(bounds(&entries, &locked, &[("c", "1.5.0")]).unwrap().selected["c"].0, "1.5.0");
    let err = bounds(&entries, &lock(&entries, &start[..4]), &[]).unwrap_err();
    assert!(err.contains("unranged path dependency c"), "{err}");
}

#[test]
fn a_yanked_starting_release_survives_a_bounds_case_exactly_where_a_path_holds_it() {
    // `left` ranges over `helper` and over a parent whose path declaration reaches `helper`.
    // The search meets `helper` before `zparent` and after `aparent`; both must keep the
    // yanked starting release, which only the path declaration holds.
    for parent in ["zparent", "aparent"] {
        let left = [("helper", "^1"), (parent, "^1")];
        let mut entries = vec![
            Package::new("app", "1.0.0", &[("left", "^1")]),
            Package::new("left", "1.0.0", &left),
            Package::new(parent, "1.0.0", &[("helper", "path")]),
            Package::new("helper", "1.0.0", &[]),
            Package::new("helper", "1.1.0", &[]),
        ];
        entries[3].yanked = true;
        let start = [("app", "1.0.0"), ("left", "1.0.0"), (parent, "1.0.0"), ("helper", "1.0.0")];
        let locked = lock(&entries, &start);
        let result = bounds(&entries, &locked, &[]).unwrap_or_else(|e| panic!("{parent}: {e}"));
        assert_eq!(result.selected, locked, "{parent}");
        // An update that holds the lock is unchanged: it keeps the yanked release at its pin.
        let held = index(&entries)
            .resolve("app", "*", &locked, &targets(&[]), &BTreeMap::new(), |name, pin| read(&entries, name, pin))
            .unwrap();
        assert_eq!(held.selected, locked, "{parent}");
    }

    // Without the path declaration nothing holds `helper`: the case chooses a release that
    // is not yanked and, when there is none, refuses the yanked starting release.
    let left = [("helper", "^1"), ("zparent", "^1")];
    let mut entries = vec![
        Package::new("app", "1.0.0", &[("left", "^1")]),
        Package::new("left", "1.0.0", &left),
        Package::new("zparent", "1.0.0", &[]),
        Package::new("helper", "1.0.0", &[]),
        Package::new("helper", "1.1.0", &[]),
    ];
    entries[3].yanked = true;
    let start = [("app", "1.0.0"), ("left", "1.0.0"), ("zparent", "1.0.0"), ("helper", "1.0.0")];
    let locked = lock(&entries, &start);
    assert_eq!(bounds(&entries, &locked, &[]).unwrap().selected["helper"].0, "1.1.0");
    entries.pop();
    let err = bounds(&entries, &locked, &[]).unwrap_err();
    assert!(err.contains("selected helper@1.0.0 is yanked in the supplied index and this case does not hold it"), "{err}");
}

#[test]
fn index_validates_records_before_canonicalizing_their_order() {
    let header = "format=1\nregistry='examples'\n";
    let first = Package::new("leaf", "1.0.0", &[]).entry();
    let second = Package::new("leaf", "2.0.0", &[]).entry();
    let valid = format!("{header}{first}{second}");
    assert_eq!(
        Index::parse(&valid).unwrap().digest,
        Index::parse(&format!("{header}{second}{first}"))
            .unwrap()
            .digest
    );
    let moved = second.replace("/fixtures/", "/other/");
    for (text, reason) in [
        (valid.replace("format=1", "format=2"), "unsupported registry index format 2"),
        (valid.replace("examples", "two words"), "valid registry name"),
        (valid.replace("1.0.0", "latest"), "invalid package version leaf@latest"),
        (format!("{valid}advisory='   '\n"), "empty advisory for leaf@2.0.0"),
        (format!("{valid}{first}"), "duplicate registry entry leaf@1.0.0"),
        (format!("{header}{moved}{first}"), "registry package leaf has multiple Git origins: leaf@1.0.0 uses https://github.com/fixtures/leaf, leaf@2.0.0 uses https://github.com/other/leaf"),
    ] {
        let error = Index::parse(&text).err().expect("invalid registry accepted");
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn a_new_version_at_a_different_origin_is_a_rewrite_even_after_removal() {
    let old = index(&[
        Package::new("leaf", "1.0.0", &[]),
        Package::new("other", "1.0.0", &[]),
    ]);
    let moved = Package::new("leaf", "2.0.0", &[])
        .entry()
        .replace("/fixtures/", "/other/");
    let notice = Package::new("other", "1.0.0", &[]).entry();
    let extra = Package::new("extra", "1.0.0", &[]).entry();
    let text = format!("format=1\nregistry='examples'\n{notice}advisory='review'\n{moved}{extra}");
    let next = Index::parse(&text).unwrap();
    let changes = old.diff(&next).unwrap();
    let labels: Vec<_> = changes
        .iter()
        .map(|c| {
            (
                c.to_string().lines().next().unwrap().to_owned(),
                c.rewritten(),
            )
        })
        .collect();
    assert_eq!(labels, [
        ("added extra@1.0.0".into(), false),
        ("removed leaf@1.0.0".into(), true),
        ("moved origin for leaf@2.0.0 from https://github.com/fixtures/leaf to https://github.com/other/leaf".into(), true),
        ("changed metadata for other@1.0.0".into(), false),
    ]);
    let wire = serde_json::to_value(&changes).unwrap();
    assert_eq!(wire[2]["kind"], "moved");
    assert_eq!(wire[2]["old_origin"], "https://github.com/fixtures/leaf");
    assert!(wire[2]["old"].is_null());
    assert_eq!(
        wire[2]["new"]["pin"]["url"],
        "https://github.com/other/leaf"
    );
    let foreign = Index::parse(&text.replace("examples", "another")).unwrap();
    assert!(old
        .diff(&foreign)
        .err()
        .unwrap()
        .contains("registry name changed"));
}
