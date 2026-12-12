//! [0.2] The commands of ch. 05 §11.1 and §11.3 at the command line: the `O0920` refusal
//! before any build step (ch. 09 §4) and the interpreter options.
use super::*;

/// A binary package written in Makoto 0.2.0 that asks for the 0.1 proof profile `profile`.
fn asks_for(root: &Path, profile: &str) {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        format!("[package]\nname = \"svc\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"{profile}\"\n\n[dependencies]\n\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\n\n[capabilities]\nio = true\n"),
    )
    .unwrap();
    fs::write(root.join("src/main.mkt"), "fn main() uses io { print_int(1); }\n").unwrap();
}

#[test]
fn a_02_package_asking_for_a_01_profile_is_refused_before_any_build_step() {
    for profile in ["makoto-linear/3", "saniwa/0.1"] {
        let tmp = Scratch::new();
        let root = &tmp.0;
        asks_for(root, profile);
        for args in [&["check"][..], &["build"], &["build", "--release", "--unreviewed"], &["test"], &["run"], &["plan"]] {
            let output = invoke(root, args, 1);
            assert!(output.contains("O0920"), "{args:?}: {output}");
            assert!(!root.join("target").exists(), "{args:?} wrote target/");
        }
        assert!(!root.join("Kamotsu.lock").exists());
    }
    // The same profile in a 0.1 package is not refused by the preflight.
    let tmp = Scratch::new();
    asks_for(&tmp.0, "makoto-linear/3");
    let manifest = fs::read_to_string(tmp.0.join("Kamotsu.toml")).unwrap().replace("makoto = \"0.2.0\"", "makoto = \"0.1.0\"");
    fs::write(tmp.0.join("Kamotsu.toml"), manifest).unwrap();
    let (stdout, stderr) = streams(&tmp.0, &["check"], 0);
    assert!(!format!("{stdout}{stderr}").contains("O0920"));
}

#[test]
fn interpreter_options_are_checked_before_loading_a_package() {
    let tmp = Scratch::new();
    for args in [
        "run --sched-seed",
        "run --sched-seed -1",
        "run --sched-seed 1 --sched-seed 2",
        "run --alloc-fail-at 0",
        "run --alloc-fail-at 1 --alloc-fail-seed 2",
        "run --world missing.json",
        "run --verbose",
        "test --sanitize",
        "test --alloc-fail-seed x",
    ] {
        let args: Vec<_> = args.split_whitespace().collect();
        let message = invoke(&tmp.0, &args, super::super::USAGE);
        assert!(message.contains("error[K000"), "{args:?}: {message}");
    }
    // Well-formed options must reach the interpreter, even on a program with no tasks.
    asks_for(&tmp.0, "makoto-linear/4");
    fs::write(tmp.0.join("world.json"), r#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":""}"#).unwrap();
    for args in ["run --sched-seed 7", "test --alloc-fail-at 2", "run --alloc-fail-seed 1", "test --world world.json"] {
        let args: Vec<_> = args.split_whitespace().collect();
        let messages = run(&tmp.0, &args, 0);
        let opts = messages.get("interpreter-options");
        assert!(opts["sched_seed"].is_number(), "{opts}");
    }
    let message = invoke(&tmp.0, &["run", "--sched-seed", "0"], 0);
    assert!(!message.contains("K0507"), "{message}");
    fs::write(tmp.0.join("bad.json"), r#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[]}"#).unwrap();
    let message = invoke(&tmp.0, &["run", "--world", "bad.json"], super::super::USAGE);
    assert!(message.contains("missing key `random_hex`"), "{message}");
}

#[test]
fn clock_world_is_used_and_exhaustion_is_inconclusive() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    asks_for(root, "makoto-linear/4");
    let manifest = root.join("Kamotsu.toml");
    let text = fs::read_to_string(&manifest).unwrap().replace("io = true", "time = true");
    fs::write(manifest, text).unwrap();
    fs::write(root.join("src/main.mkt"), r#"
fn main() -> u8 uses time {
    let t = os_unix_ms();
    if t == 1234 { 0 } else { 9 }
}
#[test]
fn now() uses time { let t = os_unix_ms(); }
"#).unwrap();
    fs::write(root.join("world.json"), r#"{"env":{},"args":[],"steady_ms":[],"unix_ms":[1234],"random_hex":""}"#).unwrap();
    for command in ["run", "test"] {
        let output = invoke(root, &[command], kamotsu::commands::INFRASTRUCTURE);
        assert!(output.contains("inconclusive"), "{output}");
        let messages = run(root, &[command, "--world", "world.json"], 0);
        let result = messages.get(command);
        assert_eq!(result["allocations"], 0);
        assert_eq!(result["tasks_spawned"], 0);
    }
}
