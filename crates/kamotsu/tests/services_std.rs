//! The carried modules behind S2-18b and S2-25, including changes to the
//! observations and control flow that distinguish the two sides of each rule.
mod common;
#[path = "services_std/generators.rs"]
mod generators;
#[cfg(unix)]
#[path = "services_std/graph_bench.rs"]
mod graph_bench;
mod services_common;

use common::*;
use services_common::*;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const SNAPSHOT: &str = "s2_18b_env_snapshot";
const STREAM: &str = "s2_25_stream_dropped_on_error_path";
const MAIN: &str = "src/main.mkt";

#[test]
fn carried_uint_distinguishes_a_carry_from_overflow() {
    // An ordinary binary with no dependencies or capability grants.
    let d = package_copy(&acceptance("settlement"), "uint-carry");
    let path = d.path().join(MAIN);
    fs::write(
        &path,
        r#"use std::uint::U256;
use std::uint::checked_add;
use std::uint::from_u128;

fn main() {
    let one = from_u128(1);
    let max = U256 { hi: u128::MAX, lo: u128::MAX };
    let overflow = checked_add(max, one);
    assert overflow == None;
    match checked_add(from_u128(u128::MAX), one) {
        Some(n) => {
            assert n.hi == 1;
            assert n.lo == 0;
        }
        None => { assert false; }
    }
}
"#,
    )
    .unwrap();
    let run = kamotsu_without_lean(d.path(), &["run"]);
    assert_eq!(run.code, 0, "{}", run.summary());

    edit(&path, "overflow == None", "overflow != None");
    let line = line_of(&path, "assert overflow");
    open_exactly(d.path(), &[open(Item::Is("main"), "assert", MAIN, line)]);
}

/// Check the real function or lemma before changing one operation or premise.
/// A failed parse or a different unproved contract cannot pass this control.
fn check_chain_mutation(
    item: &str,
    count: usize,
    file: &str,
    from: &str,
    to: &str,
    class: &str,
    expected: &[&str],
) {
    let d = package_copy(&repo().join("std/collections"), "chain-mutation");
    let args = ["prove", "--native-proofs", "--item", item];
    let run = kamotsu_without_lean(d.path(), &args);
    assert_eq!(run.code, 0, "{}", run.summary());
    let proved = goals(&run);
    assert_eq!(proved.len(), count, "{item}: {proved:?}");
    assert!(proved.iter().all(|g| g.status == "proved"), "{proved:?}");

    let file = format!("src/{file}");
    let path = d.path().join(&file);
    edit(&path, from, to);
    let bad = kamotsu_without_lean(d.path(), &args);
    assert_eq!(bad.code, 1, "{from}: {}", bad.summary());
    let all = goals(&bad);
    let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
    assert_eq!(open.len(), expected.len(), "{from}: {all:?}");
    let source = fs::read_to_string(path).unwrap();
    let mut clauses = Vec::new();
    for goal in open {
        assert_eq!(goal.status, "open", "{goal:?}");
        assert_eq!(goal.class, class, "{goal:?}");
        assert_eq!(goal.file, file, "{goal:?}");
        assert_eq!(goal.item, item_of(item), "{goal:?}");
        clauses.push(source.lines().nth(goal.line - 1).unwrap().trim());
    }
    for clause in expected {
        assert!(clauses.contains(clause), "{clause}: {clauses:?}");
    }
}

#[test]
fn appending_an_owned_entry_requires_room_in_the_selected_chain() {
    check_chain_mutation(
        "collections::append_entry",
        5,
        "collections.mkt",
        "let room = vec_try_reserve(&mut chain, 1);",
        "let room = true;",
        "precondition",
        &["vec_push(&mut chain, entry);"],
    );
}

#[test]
fn failed_growth_preserves_all_four_entry_sequences() {
    // Reporting failure after a successful push violates the original-chain
    // guarantee and every fixed-index guarantee for a possible selected bucket.
    check_chain_mutation(
        "collections::append_selected",
        71,
        "collections.mkt",
        "return true;",
        "return false;",
        "postcondition",
        &[
            "ensures !result ==> chain@ == old(chain)@",
            "ensures !result ==> xs.update(i, chain)[0]@ == xs[0]@",
            "ensures !result ==> xs.update(i, chain)[1]@ == xs[1]@",
            "ensures !result ==> xs.update(i, chain)[2]@ == xs[2]@",
            "ensures !result ==> xs.update(i, chain)[3]@ == xs[3]@",
        ],
    );
}

#[test]
fn appending_a_duplicate_key_cannot_establish_chain_validity() {
    // The map fold can still equal an insertion even if the new key was already present.
    check_chain_mutation(
        "collections::pushed_chain",
        20,
        "collections.proof.mkt",
        "requires !include_entries(a, a.len(), Map::empty()).contains_key(e.0@)",
        "requires true",
        "lemma",
        &["ensures chain_valid(c, c.len(), b)"],
    );
}

#[test]
fn replacement_must_store_the_supplied_bytes() {
    check_chain_mutation(
        "collections::set_value",
        9,
        "collections.mkt",
        "let previous = mem_replace(&mut entry.1, value);",
        "let empty: Vec<u8> = vec_new();\n    let previous = mem_replace(&mut entry.1, empty);",
        "postcondition",
        &["ensures entry.1@ == value@"],
    );
}

#[test]
fn removal_must_return_and_splice_out_the_selected_entry() {
    // The supplied index is in bounds, so zero is safe but can select the
    // wrong key in a collision chain. Both the result and the suffix matter.
    check_chain_mutation(
        "collections::erase_selected",
        11,
        "collections.mkt",
        "vec_remove(&mut chain, i)",
        "vec_remove(&mut chain, 0)",
        "postcondition",
        &[
            "ensures result == old(chain)[i]",
            "ensures chain@ == old(chain)@.subrange(0, i).concat(old(chain)@.subrange(i + 1, old(chain).len()))",
        ],
    );
}

#[test]
fn replacing_and_removing_a_middle_collision_keeps_both_neighbors() {
    use makoto_interp::{AllocFailure, Interpreter};

    // A, E and I share a bucket. Always removing entry zero would pass a test
    // that only removes the first key in a chain.
    let d = Dir::new("chain-middle");
    fs::copy(
        acceptance("kvstore").join("Kamotsu.toml"),
        d.path().join("Kamotsu.toml"),
    )
    .unwrap();
    fs::create_dir(d.path().join("src")).unwrap();
    fs::write(
        d.path().join(MAIN),
        r#"use std::collections::HashMap;

fn byte(x: u8) -> Result<Vec<u8>, AllocError> uses alloc {
    let mut v: Vec<u8> = vec_new();
    let reserved = vec_try_reserve(&mut v, 1);
    if !reserved {
        return Err(AllocError {});
    }
    vec_push(&mut v, x);
    Ok(v)
}

fn exercise() -> Result<(), AllocError> uses alloc {
    let mut t: HashMap<String, Vec<u8>> = HashMap::new();
    let a = t.try_insert(String::try_from("A")?, byte(1)?)?;
    let e = t.try_insert(String::try_from("E")?, byte(2)?)?;
    let i = t.try_insert(String::try_from("I")?, byte(3)?)?;
    assert a == None && e == None && i == None;
    // Preparing the arguments can fail. Replacing a present key does
    // not grow the chain, so an error from try_insert itself is a bug.
    let updated = t.try_insert(String::try_from("E")?, byte(4)?);
    assert match updated { Ok(Some(v)) => v@ == [2], _ => false };
    let key = String::try_from("E")?;
    let copy = t.try_get_clone(&key)?;
    match copy {
        Some(bytes) => {
            let mut owned = bytes;
            assert owned@ == [4];
            owned[0] = 5;
            assert owned@ == [5] && t@.get(b"E") == Some([4]);
        }
        None => { assert false; }
    }
    let removed = t.remove(&key);
    assert match removed { Some(v) => v@ == [4], None => false };
    // A miss has no bytes to copy and must not need an allocation.
    let miss = t.try_get_clone(&key);
    assert miss == Ok(None);
    assert !t@.contains_key(b"E") && t@.dom().len() == 2;
    assert t@.get(b"A") == Some([1]) && t@.get(b"I") == Some([3]);
    Ok(())
}

fn main() -> u8 uses alloc {
    match exercise() { Ok(_) => 0, Err(_) => 42 }
}
"#,
    )
    .unwrap();
    let pkg = kamotsu::load(d.path()).unwrap();
    let run = |failure| {
        Interpreter::new(pkg.program())
            .unwrap()
            .with_alloc_failure(failure)
            .run_entry(&mut std::io::sink())
            .unwrap()
    };
    let ok = run(AllocFailure::Never);
    assert_eq!(ok.exit_status, Some(0));
    assert!(ok.run.contracts_ok() && ok.run.unknown.is_empty(), "{ok:?}");
    assert!(ok.run.allocations > 0);
    for index in 0..ok.run.allocations {
        let failed = run(AllocFailure::At(index));
        assert_eq!(failed.exit_status, Some(42), "allocation {index}");
        assert!(
            failed.run.contracts_ok() && failed.run.unknown.is_empty(),
            "allocation {index}: {failed:?}"
        );
    }
}

#[test]
fn chain_lookup_rejects_a_missed_key_and_a_dropped_copy() {
    let src = repo().join("std/collections");
    let item = "collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone";
    let args = ["prove", "--native-proofs", "--item", item];
    let d = package_copy(&src, "chain-lookup");
    let run = kamotsu_without_lean(d.path(), &args);
    assert_eq!(run.code, 0, "{}", run.summary());
    let proved = goals(&run);
    assert_eq!(proved.len(), 14, "{proved:?}");
    assert!(proved.iter().all(|g| g.status == "proved"), "{proved:?}");
    let returns: Vec<_> = proved
        .iter()
        .filter(|g| g.class == "postcondition")
        .collect();
    assert_eq!(returns.len(), 2, "{proved:?}");

    for (from, to) in [
        ("Ok(Some(copy))", "Ok(None)"),
        (
            "vec_extend_from_slice(&mut copy, &self.buckets[b][i].1);",
            "",
        ),
    ] {
        let mutant = package_copy(&src, "chain-lookup-mutant");
        edit(&mutant.path().join("src/collections.mkt"), from, to);
        let bad = kamotsu_without_lean(mutant.path(), &args);
        assert_eq!(bad.code, 1, "{from}: {}", bad.summary());
        let all = goals(&bad);
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{from}: {all:?}");
        let goal = open[0];
        assert_eq!(goal.status, "open");
        assert_eq!(goal.class, "postcondition");
        assert_eq!(goal.item, returns[0].item);
        assert_eq!(goal.file, returns[0].file);
        assert_eq!(goal.line, returns[0].line);
    }
}

#[test]
fn owned_string_examples_and_copy_contracts_replay() {
    let d = Dir::new("string-coverage");
    copy_package(&repo().join("std/text"), d.path());
    let run = kamotsu_without_lean(d.path(), &["proof-coverage", "--report", "text.json"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(d.path().join("text.json")).unwrap()).unwrap();
    assert_eq!(report["unadmitted_definitions"], serde_json::json!([]));
    let all = report["obligations"].as_array().unwrap();
    assert_eq!(all.iter().filter(|g| g["class"] == "example").count(), 30);
    assert_eq!(all.len(), 206);
    for goal in all {
        assert_eq!(goal["replayed"], true, "{goal}");
    }
}

#[test]
fn owned_string_release_verifies_and_rebuilds_every_witness() {
    check_library_release("text", "makoto_text", 206, &["alloc"]);
}

// Coverage alone cannot catch missing examples on a public method. Build
// the standalone library so its own specification policy is enforced.
#[test]
fn owned_table_release_verifies_and_rebuilds_every_witness() {
    check_library_release("collections", "makoto_collections", 1617, &["alloc"]);
}

#[test]
fn uint_release_verifies_and_rebuilds_every_witness_without_capabilities() {
    check_library_release("uint", "makoto_uint", 974, &[]);
}

#[test]
fn bigint_release_verifies_and_rebuilds_every_witness() {
    check_library_release("bigint", "makoto_bigint", 194, &["alloc"]);
}

#[test]
fn owned_table_examples_distinguish_collisions_and_previous_values() {
    // A and E hash to the same bucket. Only A is in the table. The second
    // claim returns the new value of A instead of its previous value.
    for (index, count, wrong_outcome) in [
        (4, 5, "from_bytes([69])) != Ok(Some([1]));"),
        (7, 6, ") != Ok(Some([2]));"),
    ] {
        let d = package_copy(&repo().join("std/collections"), "table-example");
        let item = format!("collections::@example{index}");
        let args = ["prove", "--native-proofs", "--item", item.as_str()];
        let good = kamotsu_without_lean(d.path(), &args);
        assert_eq!(good.code, 0, "{}", good.summary());
        let all = goals(&good);
        assert_eq!(all.len(), count, "{all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");

        let file = d.path().join("src/collections.spec.mkt");
        edit(&file, wrong_outcome, &wrong_outcome.replace("!=", "=="));
        let bad = kamotsu_without_lean(d.path(), &args);
        assert_eq!(bad.code, 1, "{}", bad.summary());
        let changed = goals(&bad);
        assert_eq!(changed.len(), count, "{changed:?}");
        let open: Vec<_> = changed.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{changed:?}");
        assert_eq!(open[0].status, "open");
        assert_eq!(open[0].id, format!("{item}#d.example.3"));
    }
}

fn check_library_release(module: &str, name: &str, expected: usize, capabilities: &[&str]) {
    let source = Dir::new("std-release");
    let pkg = source.path();
    copy_package(&repo().join("std").join(module), pkg);
    let policy = write_policy(pkg, capabilities, None);
    let (ofuda, library) = released_and_verified(pkg, name, policy);
    if !capabilities.is_empty() {
        let denied = kamotsu_without_lean(pkg, &["verify", "--unreviewed", ofuda.to_str().unwrap(), library.to_str().unwrap()]);
        assert_eq!(denied.code, 1, "{}", denied.summary());
        assert!(denied.has_error("O0916"), "{}", denied.summary());
    }

    // Rebuild from sources and the lock alone. No previous release or evidence cache.
    let clean = Dir::new("std-locked");
    copy_package(pkg, clean.path());
    let run = kamotsu_without_lean(clean.path(), &["build", "--locked", "--release", "--unreviewed"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), fs::read(clean.path().join("Kamotsu.lock")).unwrap());
    let rebuilt = release_directory(clean.path());
    let compare = |path: &Path| {
        let relative = path.strip_prefix(ofuda.parent().unwrap()).unwrap();
        assert_eq!(fs::read(rebuilt.join(relative)).unwrap(), fs::read(path).unwrap(), "{path:?}");
    };
    compare(&ofuda);
    compare(&library);
    let cert: serde_json::Value = serde_json::from_slice(&fs::read(&ofuda).unwrap()).unwrap();
    assert_eq!(cert["assumptions"], serde_json::json!([]));
    let goals = cert["obligations"].as_array().unwrap();
    assert_eq!(goals.len(), expected);
    let bundle = ofuda.with_extension("evidence");
    for goal in goals {
        assert_eq!(goal["status"], "proved");
        assert_eq!(goal["axioms"], serde_json::json!([]));
        let key = goal["evidence"].as_str().unwrap().parse::<makoto_base::Digest>().unwrap();
        compare(&bundle.join(key.to_hex()));
    }
}

#[test]
fn owned_string_append_requires_every_byte_and_the_actual_copy() {
    for (file, fragment, item, expected) in [
        (
            "string.proof.mkt",
            " && s[i + 3] == t[j + 3]",
            "string::width_4",
            "string::width_4#d.lemma.1",
        ),
        (
            "string.mkt",
            "vec_extend_from_slice(&mut self.storage, &text);",
            "string::string::String::try_push_str",
            "string::string::String::try_push_str#s10.postcondition.2",
        ),
    ] {
        let d = Dir::new("string-append");
        copy_package(&repo().join("std/text"), d.path());
        edit(&d.path().join("src").join(file), fragment, "");
        let run = kamotsu_without_lean(d.path(), &["prove", "--native-proofs", "--item", item]);
        assert_eq!(run.code, 1, "{}", run.summary());
        let all = goals(&run);
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{all:?}");
        assert_eq!(open[0].status, "open");
        assert_eq!(open[0].id, expected);
    }
}

#[test]
fn owned_string_copies_prove_each_exit_and_reject_a_dropped_copy() {
    for (method, copy, failure) in [
        (
            "try_clone",
            "vec_extend_from_slice(&mut copy, &self.storage);",
            "assert",
        ),
        (
            "try_from",
            "vec_extend_from_slice(&mut v, &text);",
            "postcondition",
        ),
    ] {
        let item = format!("string::string::String::{method}");
        let args = ["prove", "--native-proofs", "--item", &item];
        let d = Dir::new(method);
        copy_package(&repo().join("std/text"), d.path());
        let run = kamotsu_without_lean(d.path(), &args);
        assert_eq!(run.code, 0, "{}", run.summary());
        let proved = goals(&run);
        assert_eq!(proved.len(), 4, "{proved:?}");
        assert!(proved.iter().all(|g| g.status == "proved"), "{proved:?}");

        edit(&d.path().join("src/string.mkt"), copy, "");
        let bad = kamotsu_without_lean(d.path(), &args);
        assert_eq!(bad.code, 1, "{}", bad.summary());
        let all = goals(&bad);
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{all:?}");
        assert_eq!(open[0].status, "open");
        assert_eq!(open[0].class, failure);
        assert!(open[0].id.starts_with(&format!("{item}#")));
    }
}

#[test]
fn a_live_read_cannot_reuse_a_snapshot_result() {
    let d = fixture_copy(SNAPSHOT);
    let path = d.path().join(MAIN);
    edit(
        &path,
        r#"s.get(b"HOME", &mut b)"#,
        r#"os_env_get(b"HOME", &mut b)"#,
    );
    let line = line_of(&path, "assert n1 == n2");
    open_exactly(d.path(), &[open(Item::Is("main"), "assert", MAIN, line)]);
}

#[test]
fn a_mutated_key_is_a_new_observation() {
    let d = fixture_copy(SNAPSHOT);
    let path = d.path().join(MAIN);
    edit(
        &path,
        r#"let n1: i64 = s.get(b"HOME", &mut a);"#,
        "let mut name: [u8; 1] = [1u8; 1]; let n1: i64 = s.get(&name, &mut a);",
    );
    edit(
        &path,
        r#"let n2: i64 = s.get(b"HOME", &mut b);"#,
        "name[0] = 2; let n2: i64 = s.get(&name, &mut b);",
    );
    let line = line_of(&path, "assert n1 == n2");
    open_exactly(d.path(), &[open(Item::Is("main"), "assert", MAIN, line)]);
}

// Even the result of connect is linear. A wildcard must not release an
// unexamined stream on a successful connection.
#[test]
fn connect_cannot_discard_a_successful_stream() {
    let d = fixture_copy(STREAM);
    let path = d.path().join(MAIN);
    fs::write(
        &path,
        r#"use std::net;
fn main() uses net {
    match net::connect(b"127.0.0.1", 1321, 5000) {
        Ok(_) => {}
        Err(_) => {}
    }
}
"#,
    )
    .unwrap();
    refused_by_front_end(d.path(), "E0665", line_of(&path, "match net::connect"));
}

// Borrow the stream for recv and close it before propagating a possible
// error. A byte sent by the peer must arrive before a successful return.
fn receiver(port: u16) -> Dir {
    let d = fixture_copy(STREAM);
    fs::write(
        d.path().join(MAIN),
        r#"use std::net;
fn first_byte(s: net::TcpStream) -> Result<u8, i64> uses net {
    let mut buf: [u8; 1] = [0u8; 1];
    let received = s.recv(&mut buf, u64::MAX);
    let status = s.close();
    let count = received?;
    if count == 1 && status == 0 { Ok(buf[0]) } else { Err(status) }
}
fn main() -> u8 uses net {
    match net::connect(b"127.0.0.1", PORT, 5000) {
        Ok(s) => match first_byte(s) { Ok(byte) => byte, Err(e) => 252 },
        Err(e) => 253,
    }
}
"#
        .replace("PORT", &port.to_string()),
    )
    .unwrap();
    d
}

#[test]
fn close_before_propagation_consumes_the_stream_on_both_paths() {
    let d = receiver(1321);
    accepted(d.path());
    let path = d.path().join(MAIN);
    edit(
        &path,
        "let count = received?;",
        "let count = received?; s.close();",
    );
    refused_by_front_end(d.path(), "E0650", line_of(&path, "received?"));
}

/// Qualify the selected standard library alongside its caller. Reachable
/// intrinsics must contribute their own contracts to the verified receipt.
fn release(pkg: &Path, name: &str, capabilities: &[&str], intrinsics: &[&str]) -> PathBuf {
    let policy = write_policy(pkg, capabilities, None);
    let (ofuda, exe) = released_and_verified(pkg, name, policy);
    let bytes = fs::read(&ofuda).unwrap();
    let receipt: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let operations = receipt["intrinsics"].as_array().unwrap();
    for &intrinsic in intrinsics {
        assert!(
            operations.iter().any(|record| record["name"] == intrinsic),
            "missing {intrinsic}: {operations:?}"
        );
    }
    let program = fs::read(&exe).unwrap();
    let locked = k(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(locked.code, 0, "{}", locked.summary());
    let (ofuda, exe) = released_executable(pkg, name);
    assert_eq!(fs::read(ofuda).unwrap(), bytes);
    assert_eq!(fs::read(&exe).unwrap(), program);
    exe
}

#[test]
#[ignore = "requires the native release toolchain"]
fn verified_snapshot_replays_the_capture_and_lookup_contracts() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = fixture_copy(SNAPSHOT);
    let exe = release(
        d.path(),
        SNAPSHOT,
        &["env", "alloc"],
        &["vec_env_copy", "env_lookup"],
    );
    for home in ["", "/home/test", "longer than the sixteen byte window"] {
        let status = Command::new(&exe)
            .env_clear()
            .env("HOME", home)
            .status()
            .unwrap();
        assert!(status.success(), "{status}");
    }
}

#[test]
#[ignore = "requires the native release toolchain and loopback"]
fn a_verified_stream_receives_and_closes_on_loopback() {
    use std::{
        io::{Read, Write},
        net::TcpListener,
        time::{Duration, Instant},
    };
    require(&[&NATIVE_RELEASE_TOOLS]);
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let d = receiver(listener.local_addr().unwrap().port());
    let exe = release(
        d.path(),
        STREAM,
        &["net"],
        &["os_connect", "os_recv", "os_net_close"],
    );
    let mut child = Command::new(exe).spawn().unwrap();
    listener.set_nonblocking(true).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut peer = loop {
        match listener.accept() {
            Ok((peer, _)) => break peer,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                assert!(
                    child.try_wait().unwrap().is_none(),
                    "early exit before connect"
                );
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("accept failed: {e}");
            }
        }
    };
    // On macOS the accepted stream inherits the nonblocking listener mode.
    peer.set_nonblocking(false).unwrap();
    peer.set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    peer.write_all(&[73]).unwrap();
    assert_eq!(peer.read(&mut [0]).unwrap(), 0);
    assert_eq!(child.wait().unwrap().code(), Some(73));
}
