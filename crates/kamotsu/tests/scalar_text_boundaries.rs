//! Exercise the shipped scalar-text validator with additional runtime inputs.

mod common;

use common::{copy_package, kamotsu_without_lean, repo, Dir};
use std::fs;

#[test]
fn scalar_text_checks_and_observes_utf8_boundaries_without_lean() {
    let scratch = Dir::new("scalar-text-boundaries");
    let package = scratch.path();
    copy_package(&repo().join("examples/scalar-text"), package);
    fs::remove_file(package.join("Kamotsu.lock")).unwrap();

    // The validator stays byte-for-byte identical to the published example.
    // Replace only the entry's name so the fixture can print the test outcomes.
    let entry = package.join("src/main.mkt");
    let shipped = fs::read_to_string(&entry).unwrap();
    let signature = "\nfn main() -> u8 {";
    assert_eq!(shipped.matches(signature).count(), 1);
    let before_entry = shipped.split_once(signature).unwrap().0;
    let with_fixture = format!(
        "{}\n{}",
        shipped.replacen(signature, "\nfn sample_main() -> u8 {", 1),
        include_str!("fixtures/scalar_text_boundaries.mkt"),
    );
    fs::write(entry, with_fixture).unwrap();

    let checked = kamotsu_without_lean(package, &["test", "--coverage"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    assert!(checked.messages.iter().any(|record| {
        record["message"].as_str().is_some_and(|message| {
            message.starts_with("proof replay accepted all ")
                && message.ends_with(" obligations (makoto-linear/3)")
        })
    }));
    let tests: Vec<_> = checked
        .messages
        .iter()
        .filter(|record| record["kind"] == "test")
        .collect();
    assert_eq!(tests.len(), 2, "{}", checked.summary());
    for (record, name) in tests.into_iter().zip([
        "main::checks_utf8_range_and_lead_contracts",
        "main::observes_utf8_block_boundaries",
    ]) {
        assert_eq!(record["name"], name);
        assert_eq!(record["mode"], "interpreter");
        assert_eq!(record["passed"], true);
    }

    let coverage = fs::read_to_string(package.join("target/coverage/lcov.info")).unwrap();
    let main_rows = coverage
        .split("end_of_record")
        .find_map(|record| record.trim_start().strip_prefix("SF:src/main.mkt\n"))
        .expect("coverage record for the scalar-text source");
    let accepts_start = before_entry
        .lines()
        .position(|line| line.starts_with("fn accepts("))
        .expect("shipped UTF-8 validator");
    let accepts_lines = (accepts_start + 1)..=before_entry.lines().count();
    let accepts_rows: Vec<_> = main_rows
        .lines()
        .filter_map(|row| row.strip_prefix("DA:"))
        .map(|row| {
            let (line, hits) = row.split_once(',').unwrap();
            (line.parse::<usize>().unwrap(), hits.parse::<u64>().unwrap())
        })
        .filter(|(line, _)| accepts_lines.contains(line))
        .collect();
    assert!(!accepts_rows.is_empty(), "no coverage rows for accepts");
    for (line, hits) in &accepts_rows {
        assert!(*hits > 0, "untested line in accepts: {line}");
    }
    // An incomplete report must not pass by silently dropping a return path.
    for (index, text) in before_entry.lines().enumerate().skip(accepts_start) {
        if matches!(text.trim(), "return false;" | "true") {
            let line = index + 1;
            assert!(
                accepts_rows.iter().any(|(covered, _)| *covered == line),
                "missing coverage row for accepts return at line {line}",
            );
        }
    }

    // The shipped contracts don't determine the result for arbitrary multibyte
    // input. Check these concrete outcomes through the ordinary CLI entry.
    let observed = kamotsu_without_lean(package, &["run"]);
    assert_eq!(observed.code, 0, "{}", observed.summary());
    assert_eq!(observed.stdout, b"true\nfalse\nfalse\nfalse\n");
}
