//! Checked backend coverage for native host calls and compiler rejection of unmodeled calls.
mod common;
use common::{build_checked_component, kamotsu, kamotsu_without_lean, require_native_tools, Dir, Prerequisite, NATIVE_TOOLS};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

fn package(source: &str) -> Dir {
    package_with_capability(source, "0.1.0", "io")
}

fn package_with_capability(source: &str, language: &str, capability: &str) -> Dir {
    let dir = Dir::new("native-host");
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Kamotsu.toml"),
        format!(r#"[package]
name = "host"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "{language}"
[capabilities]
{capability} = true
"#),
    )
    .unwrap();
    fs::write(dir.path().join("src/main.mkt"), source).unwrap();
    dir
}

fn build(dir: &Dir) -> Command {
    let mut cmd = Command::new(build_checked_component(dir.path(), true));
    cmd.current_dir(dir.path());
    cmd
}

/// The tests that build a checked host executable or a release are reported as ignored or
/// as failed on a host without what they compile with and link, and never as passed.
#[test]
fn native_qualifications_never_pass_without_their_prerequisites() {
    common::assert_native_qualifications(&[
        "scratch_loans_are_large_zeroed_disjoint_and_call_scoped",
        "a_release_with_scratch_loans_certifies_its_workspace_condition",
        "a_byte_wipe_release_runs_and_verifies",
        "file_handles_bounds_and_durable_links",
        "file_snapshot_agrees_with_descriptor_metadata_and_preserves_failed_outputs",
        "services_host_additions_run_natively_on_real_files",
        "a_loop_left_only_by_return_builds_and_runs",
        "sanitizers_run_every_harnessed_case_before_refusing_a_skipped_one",
        "a_constant_extends_a_vector_natively",
        "wide_integer_examples_run_natively_and_agree",
    ]);
    common::assert_qualifications(
        &["tls13_alpn_leaf_and_failure_closes_socket", "silent_tls_peer_obeys_deadline"],
        &[&NATIVE_TOOLS, &OPENSSL_3],
    );
    common::assert_qualifications(
        &["native_crypto_matches_vectors_and_independent_openssl_cli"],
        &[&NATIVE_TOOLS, &OPENSSL_3, &BLST],
    );
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn scratch_loans_are_large_zeroed_disjoint_and_call_scoped() {
    require_native_tools();
    let dir = package(r#"
fn use_buffers(left:&mut [u8],right:&mut [u8],n:usize)->u8 {
    if left.len()!=1048576 || right.len()!=1048576 || left[n]!=0 || right[n]!=0 {return 1;}
    left[n]=171;
    if right[n]!=0 {return 2;}
    right[n]=93;
    if left[n]==171 && right[n]==93 {0}else{3}
}
fn main()->u8 uses io {
    let mut i:usize=0;
    while i<16 decreases 16-i {
        let code=use_buffers(&mut scratch_bytes(1024*1024),&mut scratch_bytes(1048576),1048575);
        if code!=0 {return code;}
        i+=1;
    }
    0
}"#);
    assert!(build(&dir).status().unwrap().success());
}

#[test]
fn the_compiler_refuses_misused_scratch_loans() {
    for source in [
        "fn f(b:&mut[u8]) {} fn main(){f(&mut scratch_bytes(8));}",
        "fn f(b:&mut[u8]) {} fn main() uses io {f(&mut scratch_bytes(0));}",
        "fn f(b:&mut[u8]) {} fn main() uses io {f(&mut scratch_bytes(67108865));}",
        "fn f(b:&mut[u32]) {} fn main() uses io {f(&mut scratch_bytes(8));}",
        "fn f(b:&[u8]) {} fn main() uses io {f(&scratch_bytes(8));}",
        "fn main() uses io {let n=os_read(1,&mut scratch_bytes(8),0,8);}",
        "fn scratch_bytes(n:usize)->u8{0} fn main() {}",
    ] {
        let check = kamotsu(package(source).path(), &["check"]);
        assert_eq!(check.code, 1, "{source}: {}", check.summary());
        assert!(check.errors().iter().any(|error| error.starts_with('E')), "{source}: {}", check.summary());
    }
}

// The call relates its result to scratch's final value as well as the ordinary
// caller-owned buffer. Forgetting either write-back or freshness changes the answer.
const FRESH_SCRATCH: &str = r#"
fn put(a: &mut [u8], b: &mut [u8], out: &mut [u8]) -> u8
    requires a.len() == 4 && b.len() == 3 && out.len() == 1
    requires a[1] == 0 && b[2] == 0
    ensures out[0] == 7 && result == 9 && b[2] == result
{
    a[1] = 7;
    out[0] = a[1];
    b[2] = 9;
    b[2]
}
fn main() uses io {
    let mut out = [0u8; 1];
    let x = put(&mut scratch_bytes(4), &mut scratch_bytes(3), &mut out);
    assert x == 9 && out[0] == 7;
}
"#;

#[test]
fn compiler_proves_fresh_scratch_inputs_and_discards_only_their_writes() {
    let dir = package(FRESH_SCRATCH);
    for args in [&["check"][..], &["run"]] {
        let result = kamotsu_without_lean(dir.path(), args);
        assert_eq!(result.code, 0, "{args:?}: {}", result.summary());
    }
    fs::write(dir.path().join("src/main.mkt"), FRESH_SCRATCH.replace("requires a[1] == 0", "requires a[1] == 1")).unwrap();
    let refused = kamotsu_without_lean(dir.path(), &["check"]);
    assert!(refused.has_error("K0201"), "{}", refused.summary());
}

#[test]
fn services_scratch_loans_need_only_the_allocation_capability() {
    let source = FRESH_SCRATCH.replace("uses io", "uses alloc");
    let dir = package_with_capability(&source, "0.2.0", "alloc");
    let run = kamotsu_without_lean(dir.path(), &["run"]);
    assert_eq!(run.code, 0, "{}", run.summary());

    let denied = package_with_capability(&source, "0.2.0", "io");
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0701").iter().any(|m| m.contains("`alloc`")), "{}", refused.summary());

    let legacy = package_with_capability(FRESH_SCRATCH, "0.2.0", "io");
    let refused = kamotsu_without_lean(legacy.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`alloc`")), "{}", refused.summary());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_release_with_scratch_loans_certifies_its_workspace_condition() {
    require_native_tools();
    let dir = package(FRESH_SCRATCH);
    let k = |args: &[&str]| kamotsu_without_lean(dir.path(), args);
    let release = k(&["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    let executable = dir.path().join("target/release/host");
    assert!(Command::new(executable).status().unwrap().success());
    let path = "target/release/host.ofuda";
    let mut certificate: serde_json::Value = serde_json::from_slice(&fs::read(dir.path().join(path)).unwrap()).unwrap();
    assert!(certificate["environment"].as_array().unwrap().iter().any(|e| e == "E-WORKSPACE"));
    let verified = k(&["verify", "--unreviewed", path, "target/release/host"]);
    assert_eq!(verified.code, 0, "{}", verified.summary());
    certificate["environment"].as_array_mut().unwrap().retain(|e| e != "E-WORKSPACE");
    fs::write(dir.path().join(path), makoto_base::to_canonical(&certificate).unwrap()).unwrap();
    let refused = k(&["verify", "--unreviewed", path, "target/release/host"]);
    assert!(refused.messages_of("O0701").iter().any(|m| m.contains("environment")), "{}", refused.summary());
}

#[test]
fn interpreter_workspace_budget_counts_only_simultaneously_live_loans() {
    let dir = package(r#"
fn leaf(a: &mut [u8]) {}
fn nested(a: &mut [u8]) uses io { leaf(&mut scratch_bytes(4)); }
fn main() uses io { nested(&mut scratch_bytes(4)); leaf(&mut scratch_bytes(8)); }
"#);
    let pkg = kamotsu::load(dir.path()).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    for budget in [7, 8] {
        let interp = makoto_interp::Interpreter::new(pkg.program()).unwrap()
            .with_limits(makoto_interp::Limits { max_workspace_bytes: budget, ..Default::default() });
        let entry = interp.run_entry(&mut std::io::sink()).unwrap();
        if budget == 8 {
            assert_eq!(entry.exit_status, Some(0));
        } else {
            assert_eq!(entry.run.outcome, makoto_interp::Outcome::ResourceLimit(makoto_interp::ResourceLimit::Workspace(budget)));
        }
    }
}

const BYTE_WIPE: &str = r#"
fn wipe(buf: &mut [u8]) ensures forall |i in 0..buf.len()| buf[i] == 0 uses io {
    let status = os_wipe(&mut buf);
    assert status == 0;
}
fn main() uses io {
    let mut bytes = [19u8, 23u8];
    wipe(&mut bytes);
    assert bytes[0] == 0 && bytes[1] == 0;
}
"#;

#[test]
fn byte_wipe_proves_each_store_and_returns_zero() {
    let dir = package(BYTE_WIPE);
    let result = kamotsu(dir.path(), &["run"]);
    assert_eq!(result.code, 0, "{}", result.summary());
    fs::write(dir.path().join("src/main.mkt"), BYTE_WIPE.replace("buf[i] == 0", "buf[i] == 1")).unwrap();
    let refused = kamotsu(dir.path(), &["check"]);
    assert!(refused.has_error("K0201"), "{}", refused.summary());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_byte_wipe_release_runs_and_verifies() {
    require_native_tools();
    let dir = package(BYTE_WIPE);
    let release = kamotsu(dir.path(), &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    assert!(Command::new(dir.path().join("target/release/host")).status().unwrap().success());
    let verify = kamotsu(dir.path(), &["verify", "--unreviewed", "target/release/host.ofuda", "target/release/host"]);
    assert_eq!(verify.code, 0, "{}", verify.summary());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn file_handles_bounds_and_durable_links() {
    require_native_tools();
    let dir = package(
        r#"
fn main() uses io {
    let mut name = [0u8; 32];
    let len = os_arg(1, &mut name);
    assert len == 1;
    let temp = [116u8];
    let sub = [115u8];
    let dest = [115u8, 47u8, 120u8];
    let dir = os_mkdir(&sub, 1);
    assert dir == 0;
    let writer = os_open(&name, 1, 3);
    assert writer > 0;
    let denied = os_open(&name, 1, 3);
    assert denied < 0;
    let file = os_open(&temp, 1, 5);
    assert file > 0;
    let bad_write = os_write(file, &name, 31, 2);
    assert bad_write < 0;
    let w = os_write(file, &name, 0, 1);
    assert w == 1;
    let mut window = [0u8; 2];
    let positioned = os_read_at(file, &mut window, 1, 1, 0);
    assert positioned == 1 && window[1] == name[0];
    let beyond = os_read_at(file, &mut window, 0, 1, 1);
    assert beyond == 0;
    let invalid = os_read_at(file, &mut window, 0, 1, usize::MAX);
    assert invalid < 0;
    let short = os_read_at(file, &mut window, 2, 1, 0);
    assert short < 0;
    let untouched = os_read(file, &mut window, 0, 1);
    assert untouched == 0;
    let flush = os_sync(file);
    assert flush == 0;
    let closed = os_close(file);
    assert closed == 0;
    let linked = os_link(&temp, 1, &dest, 3);
    assert linked == 0;
    let again = os_link(&temp, 1, &dest, 3);
    assert again == -17;
    let unlink = os_unlink(&temp, 1);
    assert unlink == 0;
    let d = os_open(&sub, 1, 2);
    let synced = os_sync(d);
    assert synced == 0;
    let entry = os_dir_next(d, &mut name);
    assert entry == 1;
    assert name[0] == 120;
    let done = os_dir_next(d, &mut name);
    assert done == 0;
    let private_file = os_open(&dest, 3, 4);
    assert private_file > 0;
    let done_private = os_close(private_file);
    assert done_private == 0;
    let public_name = b"public";
    let public_file = os_open(&public_name, 6, 4);
    assert public_file < 0;
    let reader = os_open(&dest, 3, 0);
    assert reader > 0;
    let stale = os_read(file, &mut name, 0, 1);
    assert stale < 0;
    let read = os_read(reader, &mut name, 4, 1);
    assert read == 1;
    assert name[4] == 108;
    let eof = os_read(reader, &mut name, 0, 1);
    assert eof == 0;
    let wiped = os_wipe(&mut name);
    assert wiped == 0;
    assert name[4] == 0;
    let nonce = os_random(&mut name, 32);
    assert nonce == 0;
    let overflow = os_random(&mut name, 33);
    assert overflow < 0;
    let now = os_unix_seconds();
    assert now > 0;
    let slept = os_sleep_ms(0);
    assert slept == 0;
    let sym = [121u8];
    let refuse = os_open(&sym, 1, 0);
    assert refuse < 0;
}
"#,
    );
    #[cfg(unix)]
    std::os::unix::fs::symlink("s/x", dir.path().join("y")).unwrap();
    let public_path = dir.path().join("public");
    fs::write(&public_path, b"public fixture").unwrap();
    fs::set_permissions(
        &public_path,
        std::os::unix::fs::PermissionsExt::from_mode(0o644),
    )
    .unwrap();
    let output = build(&dir).arg("l").output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(fs::read(dir.path().join("s/x")).unwrap(), b"l");
}

#[test]
fn io_effect_and_native_boundary() {
    let dir = package("fn main() { let n = os_unix_seconds(); }");
    let check = kamotsu(dir.path(), &["check"]);
    assert!(check.has_error("E0700"), "{}", check.summary());
    fs::write(
        dir.path().join("src/main.mkt"),
        "fn main() uses io { let n = os_unix_seconds(); }",
    )
    .unwrap();
    for args in [&["check"][..], &["run"], &["build"], &["build", "--release", "--unreviewed"]] {
        let result = kamotsu(dir.path(), args);
        assert_eq!(result.code, 1, "{args:?}: {}", result.summary());
        assert!(result.has_error("U0006"), "{args:?}: {}", result.summary());
    }
}

const OPENSSL: &str = "/opt/homebrew/opt/openssl@3/bin/openssl";

/// The OpenSSL 3 that a checked host build with a TLS or cryptographic operation compiles
/// against and links, and whose `openssl` program these tests use as the other party.
const OPENSSL_3: Prerequisite = Prerequisite {
    named: "Homebrew OpenSSL 3",
    absent: "OpenSSL 3 (its `openssl` program, headers and static archives) is not installed in /opt/homebrew/opt/openssl@3",
    hide: "KAMOTSU_TEST_WITHOUT_OPENSSL",
    refusal: || {
        let files = ["bin/openssl", "include/openssl/evp.h", "lib/libssl.a", "lib/libcrypto.a"];
        let installed = files.iter().all(|file| Path::new("/opt/homebrew/opt/openssl@3").join(file).is_file());
        (!installed).then(String::new)
    },
};

/// The static blst archive that BLS signing links, looked for where a checked host build
/// looks: under `MAKOTO_BLST_PREFIX` alone when it is set, else under the fixed candidates.
const BLST: Prerequisite = Prerequisite {
    named: "a static blst archive",
    absent: "no static blst archive (`lib/libblst.a` with `include/blst.h`) was found; name its prefix in MAKOTO_BLST_PREFIX or install it under `target/host-libs/blst` of the repository",
    hide: "KAMOTSU_TEST_WITHOUT_BLST",
    refusal: || {
        let prefixes = makoto_cgen::HostPrefixes::from_environment().blst;
        let found = prefixes.iter().any(|prefix| prefix.join("lib/libblst.a").is_file() && prefix.join("include/blst.h").is_file());
        (!found).then(String::new)
    },
};

/// A test that builds a host executable with a TLS operation starts here.
fn require_native_tools_and_openssl() {
    common::require(&[&NATIVE_TOOLS, &OPENSSL_3]);
}

/// A test that builds a host executable with every cryptographic operation starts here.
fn require_native_tools_openssl_and_blst() {
    common::require(&[&NATIVE_TOOLS, &OPENSSL_3, &BLST]);
}

fn openssl(dir: &Dir, args: &[&str]) -> Vec<u8> {
    let output = Command::new(OPENSSL)
        .args(args)
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "openssl {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

/// The `openssl` command with `configuration` as its configuration file.
fn openssl_configured(dir: &Dir, configuration: &Path, args: &[&str]) -> std::process::Output {
    Command::new(OPENSSL).args(args).env("OPENSSL_CONF", configuration).current_dir(dir.path()).output().unwrap()
}

/// An OpenSSL configuration file that activates the null provider alone, so a process
/// whose OpenSSL loads it can fetch no algorithm, and the check that this OpenSSL does
/// load it.
fn null_provider_configuration(dir: &Dir) -> std::path::PathBuf {
    let path = dir.path().join("null-provider.cnf");
    fs::write(&path, "openssl_conf = init\n[init]\nproviders = provs\n[provs]\nnull = null_sect\n[null_sect]\nactivate = 1\n").unwrap();
    assert!(!openssl_configured(dir, &path, &["dgst", "-sha256", "null-provider.cnf"]).status.success(), "the null provider configuration was not loaded");
    path
}

/// An OpenSSL configuration file that restricts every TLS 1.3 client whose OpenSSL
/// loads it to a ciphersuite the test server does not offer, and the check that this
/// OpenSSL does load it.
fn ciphersuite_configuration(dir: &Dir) -> std::path::PathBuf {
    let path = dir.path().join("ciphersuites.cnf");
    fs::write(&path, "openssl_conf = init\n[init]\nssl_conf = ssl_sect\n[ssl_sect]\nsystem_default = sys\n[sys]\nCiphersuites = TLS_AES_128_CCM_SHA256\n").unwrap();
    assert_eq!(openssl_configured(dir, &path, &["ciphers", "-s", "-tls1_3"]).stdout, b"TLS_AES_128_CCM_SHA256\n", "the ciphersuite configuration was not loaded");
    path
}

/// The environment of a process whose OpenSSL would load `configuration`, and would
/// look for provider modules and engines where there are none.
fn hostile_openssl_environment(command: &mut Command, configuration: &Path) {
    command
        .env("OPENSSL_CONF", configuration)
        .env("OPENSSL_CONF_INCLUDE", configuration.parent().unwrap())
        .env("OPENSSL_MODULES", "/nonexistent/ossl-modules")
        .env("OPENSSL_ENGINES", "/nonexistent/engines");
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS and Homebrew OpenSSL 3; run with `-- --ignored`"]
fn tls13_alpn_leaf_and_failure_closes_socket() {
    require_native_tools_and_openssl();
    let port = std::net::TcpListener::bind(("127.0.0.1", 0))
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let dir = package(
        &r#"
fn main() -> u8 uses io {
    let host = [49u8,50u8,55u8,46u8,48u8,46u8,48u8,46u8,49u8];
    let fd = os_connect(&host, 9, PORTu16, 1000);
    if fd < 0 { return 2; }
    let mut alpn = [0u8; 1];
    let n = os_arg(1, &mut alpn);
    assert n == 1;
    if alpn[0] == 118 || alpn[0] == 100 || alpn[0] == 110 || alpn[0] == 117 {
        let protocol = b"x";
        let dns = b"localhost";
        let other = b"wrong.invalid";
        let mut rc: i64 = 0;
        if alpn[0] == 110 {
            rc = os_tls_verified(fd, &other, other.len(), &protocol, 1);
        } else if alpn[0] == 100 {
            rc = os_tls_verified(fd, &dns, dns.len(), &protocol, 1);
        } else {
            rc = os_tls_verified(fd, &host, 9, &protocol, 1);
        }
        // D-211: the test certificate is in no store `os_tls_verified` reads (one fixed
        // file compiled into libcrypto), whatever SSL_CERT_FILE or SSL_CERT_DIR name, so
        // every mode is refused; a refusal closes the socket.
        if rc >= 0 { return 3; }
        return 0;
    }
    let upgrade = os_tls_connect(fd, &host, 9, &alpn, 1);
    if alpn[0] != 120 {
        assert upgrade < 0;
        let refuse = os_write(fd, &alpn, 0, 1);
        assert refuse < 0;
        return 0;
    }
    assert upgrade == 0;
    let mut der = [0u8; 2048];
    let derlen = os_tls_peer_der(fd, &mut der);
    assert derlen > 0;
    let path = [100u8];
    let cert = os_open(&path, 1, 1);
    let w = os_write(cert, &der, 0, derlen as usize);
    assert w == derlen;
    let close = os_close(fd);
    assert close == 0;
    return 0;
}
"#
        .replace("PORT", &port.to_string()),
    );
    let mut cmd = build(&dir);
    openssl(
        &dir,
        &[
            "req",
            "-x509",
            "-newkey",
            "ec",
            "-pkeyopt",
            "ec_paramgen_curve:P-256",
            "-nodes",
            "-subj",
            "/CN=test",
            "-addext",
            "subjectAltName=DNS:localhost,IP:127.0.0.1",
            "-days",
            "1",
            "-out",
            "crt",
            "-keyout",
            "key",
        ],
    );
    let want = openssl(&dir, &["x509", "-in", "crt", "-outform", "DER"]);
    let server = Command::new(OPENSSL)
        .current_dir(dir.path())
        .args([
            "s_server",
            "-accept",
            &format!("127.0.0.1:{port}"),
            "-cert",
            "crt",
            "-key",
            "key",
            "-tls1_3",
            "-alpn",
            "x",
            "-www",
            "-naccept",
            "11",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let until = Instant::now() + Duration::from_secs(5);
    cmd.arg("x");
    let result = loop {
        let output = cmd.output().unwrap();
        if output.status.code() != Some(2) || Instant::now() >= until {
            break output;
        }
        std::thread::sleep(Duration::from_millis(25));
    };
    let wrong = Command::new(cmd.get_program())
        .current_dir(dir.path())
        .arg("y")
        .output()
        .unwrap();
    // `os_tls_verified` never trusts what the environment names (D-211): by IP address and
    // by DNS name with SSL_CERT_FILE naming the server's own certificate, a wrong name, and
    // no environment at all, each is refused.
    for mode in ["v", "d", "n", "u"] {
        let mut verified = Command::new(cmd.get_program());
        verified.current_dir(dir.path()).arg(mode);
        if mode != "u" {
            verified.env("SSL_CERT_FILE", dir.path().join("crt"));
        }
        let output = verified.output().unwrap();
        assert!(output.status.success(), "verified TLS mode {mode} must be refused: {output:?}");
    }
    // The certificate the first, unverified handshake wrote, before the runs below
    // replace the file.
    let peer = fs::read(dir.path().join("d"));
    // The host runtime loads no OpenSSL configuration file (D-159). A configuration that
    // would leave the client without algorithms, or with a ciphersuite the server does
    // not offer, does not change an unverified handshake (mode `x`); the verified mode
    // `v` stays refused (D-211), so since D-211 only mode `x` tests D-159 here.
    for configuration in [null_provider_configuration(&dir), ciphersuite_configuration(&dir)] {
        for mode in ["v", "x"] {
            // Mode `x` creates the file it writes the peer's certificate to.
            let _ = fs::remove_file(dir.path().join("d"));
            let mut hostile = Command::new(cmd.get_program());
            hostile.current_dir(dir.path()).arg(mode).env("SSL_CERT_FILE", dir.path().join("crt"));
            hostile_openssl_environment(&mut hostile, &configuration);
            let output = hostile.output().unwrap();
            assert!(output.status.success(), "TLS mode {mode} under {}: {output:?}", configuration.display());
        }
        assert_eq!(fs::read(dir.path().join("d")).unwrap(), want, "under {}", configuration.display());
    }
    // Nor through a hashed directory that `SSL_CERT_DIR` names (D-211; before it, D-160
    // trusted this directory).
    let hash = String::from_utf8(openssl(&dir, &["x509", "-in", "crt", "-noout", "-subject_hash"])).unwrap();
    fs::create_dir(dir.path().join("roots")).unwrap();
    fs::copy(dir.path().join("crt"), dir.path().join("roots").join(format!("{}.0", hash.trim()))).unwrap();
    let mut directory = Command::new(cmd.get_program());
    directory.current_dir(dir.path()).arg("v").env("SSL_CERT_DIR", dir.path().join("roots"));
    let output = directory.output().unwrap();
    assert!(output.status.success(), "verified TLS must ignore SSL_CERT_DIR: {output:?}");
    let mut server = server;
    let _ = server.kill();
    let _ = server.wait();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        wrong.status.success(),
        "{}",
        String::from_utf8_lossy(&wrong.stderr)
    );
    assert_eq!(peer.unwrap(), want);
}

fn hex(text: &str) -> Vec<u8> {
    let text = text.replace(char::is_whitespace, "");
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS, Homebrew OpenSSL 3 and a static blst archive (MAKOTO_BLST_PREFIX); run with `-- --ignored`"]
fn native_crypto_matches_vectors_and_independent_openssl_cli() {
    require_native_tools_openssl_and_blst();
    let dir = package(include_str!("fixtures/host_crypto.mkt"));
    let cmd = build(&dir);
    let program = cmd.get_program().to_owned();
    // RFC 7748 §6.1, Alice's public key and shared secret with Bob.
    let mut input = hex(
        "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
                         de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f",
    );
    let mut want = hex(
        "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
                        4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742",
    );
    let seed = openssl(&dir, &["rand", "64"]);
    let seed_hex: String = seed.iter().map(|x| format!("{x:02x}")).collect();
    openssl(
        &dir,
        &[
            "genpkey",
            "-algorithm",
            "ML-KEM-768",
            "-pkeyopt",
            &format!("hexseed:{seed_hex}"),
            "-out",
            "kem.pem",
        ],
    );
    let kem_der = openssl(
        &dir,
        &["pkey", "-in", "kem.pem", "-pubout", "-outform", "DER"],
    );
    fs::write(dir.path().join("kem.der"), &kem_der).unwrap();
    openssl(
        &dir,
        &[
            "pkeyutl", "-encap", "-inkey", "kem.der", "-keyform", "DER", "-pubin", "-out", "ct",
            "-secret", "ss",
        ],
    );
    input.extend(seed);
    input.extend(fs::read(dir.path().join("ct")).unwrap());
    want.extend_from_slice(&kem_der[kem_der.len() - 1184..]);
    want.extend(fs::read(dir.path().join("ss")).unwrap());

    openssl(
        &dir,
        &["genpkey", "-algorithm", "ML-DSA-65", "-out", "ml.pem"],
    );
    fs::write(dir.path().join("msg"), b"abc").unwrap();
    let ml_der = openssl(
        &dir,
        &["pkey", "-in", "ml.pem", "-pubout", "-outform", "DER"],
    );
    input.extend_from_slice(&ml_der[ml_der.len() - 1952..]);
    input.extend(openssl(
        &dir,
        &[
            "pkeyutl",
            "-sign",
            "-rawin",
            "-inkey",
            "ml.pem",
            "-in",
            "msg",
            "-pkeyopt",
            "context-string:c",
        ],
    ));

    // RFC 8439 §2.8.2, including the Poly1305 authenticator after the ciphertext.
    input.extend(0x80..=0x9f);
    input.extend(hex("070000004041424344454647 50515253c0c1c2c3c4c5c6c7"));
    let plain = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    input.extend_from_slice(plain);
    want.extend(hex(
        "d31a8d34648e60db7b86afbc53ef7ec2 a4aded51296e08fea9e2b5a736ee62d6
                     3dbea45e8ca9671282fafb69da92728b 1a71de0a9e060b2905d6a5b67ecd3b36
                     92ddbd7f2d778b8c9803aee328091b58 fab324e4fad675945585808b4831d7bc
                     3ff4def08e4b7a9de576d26586cec64b 6116 1ae10b594f09e26a7e902ecbd0600691",
    ));
    want.extend_from_slice(plain);
    want.extend([0; 114]); // Authentication failure cleanses plaintext.
    input.extend(b"passwordsomesalt");
    want.extend(openssl(
        &dir,
        &[
            "kdf",
            "-binary",
            "-keylen",
            "32",
            "-kdfopt",
            "pass:password",
            "-kdfopt",
            "salt:somesalt",
            "-kdfopt",
            "memcost:32",
            "-kdfopt",
            "iter:2",
            "-kdfopt",
            "lanes:1",
            "ARGON2ID",
        ],
    ));
    // RFC 9380 §J.10.1 H("abc") in G2. Secret scalar 1 and aug || message = "a" || "bc".
    input.extend(b"QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_");
    want.extend(hex("939cddbccdc5e91b9623efd38c49f81a6f83f175e80b06fc374de9eb4b41dfe4ca3a230ed250fbe3a2acf73a41177fd8
                     02c2d18e033b960562aae3cab37a27ce00d80ccd5ba4b7fe0e7a210245129dbec7780ccc7954725f4168aff2787776e6"));
    fs::write(dir.path().join("i"), input).unwrap();
    let output = {
        let mut cmd = cmd;
        cmd.output().unwrap()
    };
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result = fs::read(dir.path().join("o")).unwrap();
    assert_eq!(result.len(), want.len());
    for (i, (got, expected)) in result.iter().zip(want).enumerate() {
        assert_eq!(*got, expected, "provider output byte {i}");
    }
    // The host runtime loads no OpenSSL configuration file (D-159): a configuration that
    // would leave the default library context without algorithms changes no output byte.
    // A ciphersuite configuration applies to TLS contexts, which this program has none
    // of, so that one is exercised by the TLS test alone.
    let configuration = null_provider_configuration(&dir);
    // The program creates its output file.
    fs::remove_file(dir.path().join("o")).unwrap();
    let mut hostile = Command::new(&program);
    hostile.current_dir(dir.path());
    hostile_openssl_environment(&mut hostile, &configuration);
    let output = hostile.output().unwrap();
    assert!(output.status.success(), "under {}: {}", configuration.display(), String::from_utf8_lossy(&output.stderr));
    assert_eq!(fs::read(dir.path().join("o")).unwrap(), result, "under {}", configuration.display());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS and Homebrew OpenSSL 3; run with `-- --ignored`"]
fn silent_tls_peer_obeys_deadline() {
    require_native_tools_and_openssl();
    // A listening TCP socket with an unconsumed accept queue supplies no TLS records.
    let pending = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = pending.local_addr().unwrap().port();
    let dir = package(
        &r#"
fn main() uses io {
    let host = b"127.0.0.1";
    let fd = os_connect(&host, 9, PORTu16, 200);
    assert fd > 0;
    let alpn = b"x";
    let start = os_steady_ms();
    let rc = os_tls_connect(fd, &host, 9, &alpn, 1);
    let end = os_steady_ms();
    assert rc == -60;
    assert end >= start + 100;
    let stale = os_close(fd);
    assert stale < 0;
}
"#
        .replace("PORT", &port.to_string()),
    );
    let result = build(&dir).output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[cfg(unix)]
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn file_snapshot_agrees_with_descriptor_metadata_and_preserves_failed_outputs() {
    use std::os::unix::fs::MetadataExt;

    require_native_tools();
    let dir = package(
        r#"
fn main()->u8 uses io {
    let name = b"file";
    let dir = b".";
    let fd = os_open(&name, name.len(), 0);
    let dh = os_open(&dir, dir.len(), 2);
    let mut data = [17u8; 65];
    let mut short = [19u8; 63];
    let small = os_file_snapshot(fd, &mut short);
    let bad = os_file_snapshot(-1, &mut data);
    let directory = os_file_snapshot(dh, &mut data);
    if fd < 0 || dh < 0 || small >= 0 || bad >= 0 || directory >= 0 { return 1; }
    let mut k: usize = 0;
    while k < data.len() decreases data.len()-k {
        if data[k] != 17 { return 2; }
        if k < short.len() && short[k] != 19 { return 3; }
        k += 1;
    }
    let result_size = os_file_snapshot(fd, &mut data);
    let closed = os_close(fd);
    let closed_dir = os_close(dh);
    if result_size != 64 || data[64] != 17 || closed != 0 || closed_dir != 0 { return 4; }
    let closed_handle = os_file_snapshot(fd, &mut data);
    if closed_handle >= 0 { return 5; }
    k = 0;
    while k < 64 decreases 64-k {
        print_uint(data[k] as u64); println(); k += 1;
    }
    0
}"#,
    );
    let file = dir.path().join("file");
    fs::write(&file, b"same object through both names").unwrap();
    fs::hard_link(&file, dir.path().join("alias")).unwrap();
    let m = fs::metadata(&file).unwrap();
    let expected: Vec<u8> = [
        m.dev(),
        m.ino(),
        m.nlink(),
        m.size(),
        m.mtime() as u64,
        m.mtime_nsec() as u64,
        m.ctime() as u64,
        m.ctime_nsec() as u64,
    ]
    .into_iter()
    .flat_map(u64::to_le_bytes)
    .collect();
    let output = build(&dir).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let bytes: Vec<u8> = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .map(|line| line.parse().unwrap())
        .collect();
    assert_eq!(bytes, expected);
}

#[test]
fn proof_enumeration_refuses_file_snapshot_before_interpretation() {
    let interpreted = package(
        r#"fn main() uses io {
    let mut out = [0u8;64];
    let obtained = os_file_snapshot(-1, &mut out);
    print_uint(obtained as u64);
}"#,
    );
    let run = kamotsu(interpreted.path(), &["run"]);
    // Proof enumeration refuses every external host operation before interpretation.
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.has_error("U0006"), "{}", run.summary());
    assert!(run.summary().contains("external host operations: os_file_snapshot"), "{}", run.summary());
}

// ---- D-206: process hardening, symlink-free opens, file mode and owner ----------------------

/// The example package of kotowari/DECISIONS.md D-206, copied into a scratch directory.
fn host_additions() -> Dir {
    let dir = Dir::new("host-additions");
    common::copy_package(&common::repo().join("examples/0.2/host_additions"), dir.path());
    dir
}

/// A 0.2 package with the strict services manifest, the given grants and policy.
fn services_package(source: &str, grants: &[&str], allow_partial: bool) -> Dir {
    let dir = Dir::new("services-host");
    fs::create_dir(dir.path().join("src")).unwrap();
    let mut manifest = String::from(
        "[package]\nname = \"host\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\nverified_dependencies = true\nverified_codegen = false\nallow_unproven_assumptions = false\n[capabilities]\n",
    );
    for grant in grants {
        manifest.push_str(&format!("{grant} = true\n"));
    }
    fs::write(dir.path().join("Kamotsu.toml"), manifest).unwrap();
    let mut policy = format!("[capabilities]\nallow = {grants:?}\n");
    if allow_partial {
        policy.push_str("[policy]\nallow_partial = true\n");
    }
    fs::write(dir.path().join("Kotowari.toml"), policy).unwrap();
    fs::write(dir.path().join("src/main.mkt"), source).unwrap();
    dir
}

#[test]
fn services_host_additions_check_and_promise_no_success() {
    // The example calls every addition; every obligation closes under the strict policy.
    let example = host_additions();
    let checked = kamotsu_without_lean(example.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());

    // H2 and H5: the contracts give a range, never success or a value of the world.
    for (claim, effects) in [
        ("let r = os_harden_process(); assert r == 0;", &["env"][..]),
        ("let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(3, &mut b); assert r == 64;", &["fs"]),
        ("let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(3, &mut b); assert r < 0 || b[0] == 0;", &["fs"]),
        ("let r = os_open(b\"/etc\", 4, 7); assert r >= 1;", &["fs"]),
    ] {
        let source = format!("fn main() uses {} {{ {claim} }}", effects.join(", "));
        let open = services_package(&source, effects, false);
        let refused = kamotsu_without_lean(open.path(), &["check"]);
        assert_eq!(refused.code, 1, "{claim}: {}", refused.summary());
        assert!(refused.has_error("K0201"), "{claim}: {}", refused.summary());
    }
    // What the contracts do give: the range, and a window of exactly 64 bytes.
    let source = "fn main() uses env, fs {
    let r = os_harden_process();
    assert r == 0 || (-4095 <= r && r <= -1);
    let mut b: [u8; 80] = [7u8; 80];
    let s = os_file_stat(3, &mut b);
    assert s == 64 || s < 0;
    assert b[64] == 7 && b[79] == 7;
    let o = os_open(b\"/etc\", 4, 6);
    assert o >= 1 || o < 0;
}";
    let kept = services_package(source, &["env", "fs"], false);
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());

    // Each charges its effect: hardening `env`, the stat `fs`.
    let denied = services_package("fn main() uses fs { let r = os_harden_process(); }", &["fs"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`env`")), "{}", refused.summary());
    let denied = services_package("fn main() uses env { let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(1, &mut b); }", &["env"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`fs`")), "{}", refused.summary());

    // They are 0.2 operations: a 0.1 package does not see them.
    let legacy = package("fn main() uses io { let r = os_harden_process(); }");
    let refused = kamotsu(legacy.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
}

#[test]
fn the_tls_server_without_client_auth_is_a_net_operation_that_promises_no_success() {
    // D-210: `os_tls_server_no_client_auth` has the status range of `os_tls_server`.
    let call = "let h: i64 = 3; let c: [u8; 1] = [99u8; 1]; let r = os_tls_server_no_client_auth(h, &c[0..1], &c[0..1], &c[0..0], 0);";
    let kept = services_package(
        &format!("fn main() uses net {{ {call} assert r == 0 || (-4095 <= r && r <= -1); }}"),
        &["net"],
        false,
    );
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let claimed = services_package(&format!("fn main() uses net {{ {call} assert r == 0; }}"), &["net"], false);
    let refused = kamotsu_without_lean(claimed.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("K0201"), "{}", refused.summary());
    // It charges `net`, and a 0.1 package does not see it.
    let denied = services_package(&format!("fn main() uses fs {{ {call} }}"), &["fs"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`net`")), "{}", refused.summary());
    let legacy = package(&format!("fn main() uses io {{ {call} }}"));
    let refused = kamotsu(legacy.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
}

#[test]
fn tcp_nodelay_is_a_net_operation_that_promises_no_success() {
    // D-213: `os_tcp_nodelay` returns 0 or a negative status; nothing promises 0.
    let call = "let h: i64 = 3; let r = os_tcp_nodelay(h, 1);";
    let kept = services_package(
        &format!("fn main() uses net {{ {call} assert r == 0 || (-4095 <= r && r <= -1); }}"),
        &["net"],
        false,
    );
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let claimed = services_package(&format!("fn main() uses net {{ {call} assert r == 0; }}"), &["net"], false);
    let refused = kamotsu_without_lean(claimed.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("K0201"), "{}", refused.summary());
    // It charges `net`, and a 0.1 package does not see it.
    let denied = services_package(&format!("fn main() uses fs {{ {call} }}"), &["fs"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`net`")), "{}", refused.summary());
    let legacy = package(&format!("fn main() uses io {{ {call} }}"));
    let refused = kamotsu(legacy.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
}

#[test]
fn unix_connect_and_path_stat_promise_no_success() {
    // D-214: `os_unix_connect` gives a handle or a negative status, `os_path_stat` 64 or a
    // negative status; nothing promises success.
    let call = "let r = os_unix_connect(b\"/run/w.sock\", 11, 1000);";
    let kept = services_package(
        &format!("fn main() uses net {{ {call} assert r >= 1 || (-4095 <= r && r <= -1); }}"),
        &["net"],
        false,
    );
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let claimed = services_package(&format!("fn main() uses net {{ {call} assert r >= 1; }}"), &["net"], false);
    let refused = kamotsu_without_lean(claimed.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("K0201"), "{}", refused.summary());
    let stat = "let mut b: [u8; 64] = [0u8; 64]; let r = os_path_stat(b\"/run/w.sock\", 11, &mut b);";
    let kept = services_package(
        &format!("fn main() uses fs {{ {stat} assert r == 64 || (-4095 <= r && r <= -1); }}"),
        &["fs"],
        false,
    );
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let claimed = services_package(&format!("fn main() uses fs {{ {stat} assert r == 64; }}"), &["fs"], false);
    let refused = kamotsu_without_lean(claimed.path(), &["check"]);
    assert!(refused.has_error("K0201"), "{}", refused.summary());
    // Connecting charges `net` and the stat `fs`; a 0.1 package sees neither.
    let denied = services_package(&format!("fn main() uses fs {{ {call} }}"), &["fs"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`net`")), "{}", refused.summary());
    let denied = services_package(&format!("fn main() uses net {{ {stat} }}"), &["net"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`fs`")), "{}", refused.summary());
    for legacy in [format!("fn main() uses io {{ {call} }}"), format!("fn main() uses io {{ {stat} }}")] {
        let legacy = package(&legacy);
        let refused = kamotsu(legacy.path(), &["check"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
    }
}

#[test]
fn signal_wait_reports_only_the_three_stop_signals() {
    // D-215: `os_signal_wait` gives 2, 3, 15 or a negative status; nothing promises a
    // signal, and no other number is possible.
    let call = "let r = os_signal_wait(1000);";
    let kept = services_package(
        &format!("fn main() uses env {{ {call} assert r == 2 || r == 3 || r == 15 || (-4095 <= r && r <= -1); assert r != 9; }}"),
        &["env"],
        false,
    );
    let checked = kamotsu_without_lean(kept.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    for claim in ["r == 15", "r >= 2", "r < 0"] {
        let claimed = services_package(&format!("fn main() uses env {{ {call} assert {claim}; }}"), &["env"], false);
        let refused = kamotsu_without_lean(claimed.path(), &["check"]);
        assert_eq!(refused.code, 1, "{claim}: {}", refused.summary());
        assert!(refused.has_error("K0201"), "{claim}: {}", refused.summary());
    }
    // It charges `env`, and a 0.1 package does not see it.
    let denied = services_package(&format!("fn main() uses net {{ {call} }}"), &["net"], false);
    let refused = kamotsu_without_lean(denied.path(), &["check"]);
    assert!(refused.messages_of("E0700").iter().any(|m| m.contains("`env`")), "{}", refused.summary());
    let legacy = package(&format!("fn main() uses io {{ {call} }}"));
    let refused = kamotsu(legacy.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
}

#[test]
fn the_interpreter_refuses_the_host_additions() {
    for (call, effect, name) in [
        ("let r = os_harden_process();", "env", "os_harden_process"),
        ("let r = os_signal_wait(0);", "env", "os_signal_wait"),
        ("let r = os_tcp_nodelay(3, 1);", "net", "os_tcp_nodelay"),
        ("let r = os_unix_connect(b\"/run/w.sock\", 11, 1000);", "net", "os_unix_connect"),
        ("let mut b: [u8; 64] = [0u8; 64]; let r = os_path_stat(b\"/run/w.sock\", 11, &mut b);", "fs", "os_path_stat"),
        ("let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(1, &mut b);", "fs", "os_file_stat"),
        ("let r = os_open(b\"/etc\", 4, 7);", "fs", "os_open"),
    ] {
        let source = format!("fn main() {{}}\n#[test]\nfn calls() uses {effect} {{ {call} }}\n");
        let dir = services_package(&source, &[effect], false);
        let checked = kamotsu_without_lean(dir.path(), &["check"]);
        assert_eq!(checked.code, 0, "{}", checked.summary());
        let run = kamotsu_without_lean(dir.path(), &["test"]);
        assert_eq!(run.code, 1, "{}", run.summary());
        let refusal = format!("{name} requires checked native execution");
        assert!(run.messages_of("K0507").iter().any(|m| m.contains(&refusal)), "{}", run.summary());
    }
}

/// One line of the example's output for argument `index` and open mode `mode`.
struct Probe {
    open: i64,
    stat: Option<(i64, Vec<u64>)>,
}

fn probes(stdout: &str) -> std::collections::BTreeMap<(usize, u8), Probe> {
    let mut out = std::collections::BTreeMap::new();
    for line in stdout.lines().filter(|l| l.starts_with(|c: char| c.is_ascii_digit())) {
        let f: Vec<i64> = line.split(' ').map(|w| w.parse().unwrap()).collect();
        let stat = (f.len() > 3).then(|| {
            let bytes: Vec<u8> = f[4..].iter().map(|&b| b as u8).collect();
            let words = bytes.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            (f[3], words)
        });
        out.insert((f[0] as usize, f[1] as u8), Probe { open: f[2], stat });
    }
    out
}

/// An errno value as this host numbers it (`-errno` is the status).
/// D-215: a built program that waits for stop signals receives them from another process,
/// sent by PID: SIGTERM starts its graceful path, which runs out or is forced by a second
/// signal; SIGINT and SIGQUIT stop it at once (examples/0.2/stop_signal).
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn stop_signals_reach_a_waiting_program_by_pid() {
    use std::io::{BufRead, BufReader};

    enum Step {
        Send(&'static str),
        Expect(&'static str),
    }
    use Step::*;
    require_native_tools();
    let dir = Dir::new("stop-signal");
    common::copy_package(&common::repo().join("examples/0.2/stop_signal"), dir.path());
    let built = kamotsu_without_lean(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    // The release build also checks the linked imports (`sigaction`, `pipe`, ...: C0713).
    let release = kamotsu_without_lean(dir.path(), &["build", "--release", "--unreviewed"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    let ready = format!("ready {}", -errno(60, 110)); // -ETIMEDOUT: installed, nothing yet
    for (profile, steps) in ["debug", "release"].into_iter().flat_map(|profile| [
        &[Send("TERM"), Expect("signal 15"), Expect("drained")][..],
        &[Send("TERM"), Expect("signal 15"), Send("INT"), Expect("forced 2")][..],
        &[Send("INT"), Expect("signal 2")][..],
        &[Send("QUIT"), Expect("signal 3")][..],
    ].map(|steps| (profile, steps))) {
        let exe = dir.path().join("target").join(profile).join("stop_signal");
        let mut child = Command::new(&exe).stdout(Stdio::piped()).spawn().unwrap();
        let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
        assert_eq!(lines.next().unwrap().unwrap(), ready);
        for step in steps {
            match step {
                Send(sig) => {
                    let pid = child.id().to_string();
                    assert!(Command::new("kill").arg(format!("-{sig}")).arg(&pid).status().unwrap().success());
                }
                Expect(line) => assert_eq!(lines.next().unwrap().unwrap(), *line),
            }
        }
        assert!(lines.next().is_none());
        let status = child.wait().unwrap();
        assert_eq!(status.code(), Some(0), "{status:?}");
    }
}

fn errno(macos: i64, linux: i64) -> i64 {
    if cfg!(target_os = "macos") { macos } else { linux }
}

fn id(flag: &str) -> u64 {
    let out = Command::new("id").arg(flag).output().unwrap();
    String::from_utf8(out.stdout).unwrap().trim().parse().unwrap()
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn services_host_additions_run_natively_on_real_files() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    require_native_tools();
    let pkg = host_additions();
    let built = kamotsu_without_lean(pkg.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    // A release build checks the linked imports against the recipe's list (C0713): the
    // calls added for the services import `openat`, `fstatat`, `getegid`, `strchr` and
    // `strrchr`.
    let release = kamotsu_without_lean(pkg.path(), &["build", "--release", "--unreviewed"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    let root = fs::canonicalize(pkg.path()).unwrap().join("fixtures");
    fs::create_dir(&root).unwrap();
    let file = |name: &str, mode: u32| {
        let p = root.join(name);
        fs::write(&p, b"private").unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(mode)).unwrap();
        p
    };
    let f600 = file("key-0600", 0o600);
    let f400 = file("key-0400", 0o400);
    let f640 = file("key-0640", 0o640);
    let d700 = root.join("vault");
    fs::create_dir(&d700).unwrap();
    fs::set_permissions(&d700, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(d700.join("inner"), b"inner").unwrap();
    std::os::unix::fs::symlink(&f600, root.join("final-link")).unwrap();
    std::os::unix::fs::symlink(&d700, root.join("dir-link")).unwrap();
    let fifo = root.join("fifo");
    assert!(Command::new("mkfifo").arg("-m").arg("600").arg(&fifo).status().unwrap().success());
    // D-214: a listening socket, made owner-only, in a short directory (sun_path holds 104
    // bytes on macOS).
    let short = fs::canonicalize("/tmp").unwrap().join(format!("mk-host-additions-{}", std::process::id()));
    let _ = fs::remove_dir_all(&short);
    fs::create_dir(&short).unwrap();
    let socket = short.join("w.sock");
    let listener = std::os::unix::net::UnixListener::bind(&socket).unwrap();
    fs::set_permissions(&socket, fs::Permissions::from_mode(0o600)).unwrap();
    let text = |p: &Path| p.to_str().unwrap().to_string();
    let args = [
        text(&f600),                                   // 1
        text(&f400),                                   // 2
        text(&f640),                                   // 3
        text(&d700),                                   // 4
        text(&root.join("final-link")),                // 5: a link as the last component
        text(&root.join("dir-link/inner")),            // 6: a link as a middle component
        text(&fifo),                                   // 7
        text(&root.join("missing")),                   // 8
        format!("{}/./key-0600", root.display()),      // 9: not canonical
        "fixtures/key-0600".to_string(),               // 10: relative
        text(&f600.join("x")),                         // 11: a file as a middle component
        text(&root.join("dir-link")),                  // 12: a link to a directory, last
        text(&socket),                                 // 13: a listening Unix socket (D-214)
    ];
    let out = Command::new(pkg.path().join("target/debug/host_additions")).args(&args).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let stdout = String::from_utf8(out.stdout).unwrap();
    let got = probes(&stdout);
    let (eloop, enotdir, einval, enoent) = (-errno(62, 40), -errno(20, 20), -errno(22, 22), -errno(2, 2));
    let (euid, egid) = (id("-u"), id("-g"));
    // Exact modes, owner and identity, through a handle opened with no link followed.
    for (index, path, mode, kind) in [(1, &f600, 0o600, 0o100000), (2, &f400, 0o400, 0o100000), (3, &f640, 0o640, 0o100000), (4, &d700, 0o700, 0o040000)] {
        let wanted = if kind == 0o040000 { 7 } else { 6 };
        let p = &got[&(index, wanted)];
        assert!(p.open >= 1, "{index}: {}", p.open);
        let (status, w) = p.stat.as_ref().unwrap();
        assert_eq!(*status, 64);
        let m = fs::symlink_metadata(path).unwrap();
        assert_eq!(w[0], m.mode() as u64, "{index}: mode");
        assert_eq!(w[0] & 0o7777, mode, "{index}: permission bits");
        assert_eq!(w[0] & 0o170000, kind, "{index}: type");
        assert_eq!((w[1], w[2]), (m.uid() as u64, m.gid() as u64), "{index}: owner");
        assert_eq!((w[3], w[4]), (euid, egid), "{index}: effective ids");
        assert_eq!((w[5], w[6], w[7]), (m.dev(), m.ino(), m.nlink()), "{index}: identity");
        let other = &got[&(index, 13 - wanted)];
        assert_eq!(other.open, if kind == 0o040000 { einval } else { enotdir }, "{index}: other mode");
    }
    for (index, six, seven) in [
        (5, eloop, eloop),
        (6, eloop, eloop),
        (7, einval, enotdir), // a FIFO: refused, not waited on
        (8, enoent, enoent),
        (9, einval, einval),
        (10, einval, einval),
        (11, enotdir, enotdir),
        (12, eloop, eloop),
    ] {
        assert_eq!((got[&(index, 6)].open, got[&(index, 7)].open), (six, seven), "argument {index}\n{stdout}");
    }
    // Process hardening: Linux only; elsewhere -ENOTSUP and no change.
    let harden = stdout.lines().find_map(|l| l.strip_prefix("harden ")).unwrap();
    assert_eq!(harden, if cfg!(target_os = "linux") { "0".to_string() } else { format!("{}", -errno(45, 95)) });
    // os_listen takes a bare IPv6 literal (not a bracketed one) and binds a port.
    let listen: Vec<&str> = stdout.lines().filter(|l| l.starts_with("listen ")).collect();
    assert_eq!(listen.len(), 4, "{stdout}");
    for (line, host) in listen.iter().zip(["::1", "[::1]", "::", "127.0.0.1"]) {
        let f: Vec<&str> = line.split(' ').collect();
        assert_eq!(f[1], host);
        let status: i64 = f[2].parse().unwrap();
        if host == "[::1]" {
            assert_eq!(status, -errno(65, 113), "{line}"); // EHOSTUNREACH: the name does not resolve
        } else {
            assert!(status >= 1, "{line}");
            let port: i64 = f[3].parse().unwrap();
            assert!((1..=65535).contains(&port), "{line}");
        }
    }
    // D-213: TCP_NODELAY set and cleared on a stream; the flag 2 and a listener refused.
    let nodelay = stdout.lines().find_map(|l| l.strip_prefix("nodelay")).unwrap();
    assert_eq!(nodelay, format!(" 0 0 {} {}", -22, -9), "{stdout}");
    // D-214: os_path_stat describes what each path names without opening it or following a
    // link; os_unix_connect reaches only the socket.
    let line = |prefix: &str, index: usize| -> Vec<i64> {
        let head = format!("{prefix} {index} ");
        let rest = stdout.lines().find_map(|l| l.strip_prefix(head.as_str())).unwrap_or_else(|| panic!("{head}\n{stdout}"));
        rest.split(' ').map(|w| w.parse().unwrap()).collect()
    };
    let enotsock = -errno(38, 88);
    // os_unix_connect refuses a path that does not fit `sun_path` (104 bytes on macOS, 108
    // on Linux, with its NUL) before it looks the path up; the fixtures here may be longer.
    let sun = if cfg!(target_os = "macos") { 104 } else { 108 };
    let unix_status = |index: usize, otherwise: i64| {
        if args[index - 1].len() >= sun { -errno(63, 36) } else { otherwise }
    };
    for (index, path, kind) in [
        (1, f600.clone(), 0o100000),
        (2, f400.clone(), 0o100000),
        (3, f640.clone(), 0o100000),
        (4, d700.clone(), 0o040000),
        (7, fifo.clone(), 0o010000),
        (13, socket.clone(), 0o140000),
    ] {
        let f = line("path", index);
        assert_eq!(f[0], 64, "path {index}\n{stdout}");
        let bytes: Vec<u8> = f[1..].iter().map(|&b| b as u8).collect();
        let w: Vec<u64> = bytes.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let m = fs::symlink_metadata(&path).unwrap();
        assert_eq!(w[0], m.mode() as u64, "path {index}: mode");
        assert_eq!(w[0] & 0o170000, kind, "path {index}: type");
        assert_eq!((w[1], w[2], w[3], w[4]), (m.uid() as u64, m.gid() as u64, euid, egid), "path {index}: ids");
        assert_eq!((w[5], w[6], w[7]), (m.dev(), m.ino(), m.nlink()), "path {index}: identity");
        let connected = line("unix", index)[0];
        if index == 13 {
            assert!(connected >= 1, "unix {index}: {connected}");
        } else {
            assert_eq!(connected, unix_status(index, enotsock), "unix {index}");
        }
    }
    for (index, status) in [(5, eloop), (6, eloop), (8, enoent), (9, einval), (10, einval), (11, enotdir), (12, eloop)] {
        assert_eq!((line("path", index)[0], line("unix", index)[0]), (status, unix_status(index, status)), "argument {index}\n{stdout}");
    }
    drop(listener);
    fs::remove_dir_all(&short).unwrap();
}

/// Regression (E0907 surfaced as E0890 "ill-formed Core"): a `loop` that no `break` leaves.
const LOOPS: &str = r#"partial fn first_at_least(n: u8) -> u8 {
    let mut i: u8 = 0;
    loop {
        if i >= n { return i; }
        i = i + 1;
    }
}
partial fn serve() uses io {
    loop {
        print_str("x");
    }
}
partial fn main() -> u8 uses io {
    first_at_least(3)
}
"#;

#[test]
fn a_loop_without_break_checks_with_its_exit_closed() {
    let dir = services_package(LOOPS, &["io"], true);
    let checked = kamotsu_without_lean(dir.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_loop_left_only_by_return_builds_and_runs() {
    require_native_tools();
    let dir = services_package(LOOPS, &["io"], true);
    let built = kamotsu_without_lean(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let status = Command::new(dir.path().join("target/debug/host")).status().unwrap();
    assert_eq!(status.code(), Some(3));
}

/// D-212: a function marked `#[clear_registers]` goes through the recipe's checked build
/// (its C screen accepts the exact attribute prefix and the guard) and runs as without it.
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_function_that_clears_registers_builds_and_runs() {
    require_native_tools();
    let source = "#[clear_registers]
fn secret(x: u64, depth: u8) -> u64 decreases depth {
    if depth > 0 { return secret(x, depth - 1); }
    let w: u128 = (x as u128) * 3;
    if w < 1000 { return w as u64; }
    0
}
partial fn main() -> u8 { let y: u64 = secret(17, 2); if y == 51 { return 4; } 0 }";
    let dir = services_package(source, &["io"], true);
    let built = kamotsu_without_lean(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let status = Command::new(dir.path().join("target/debug/host")).status().unwrap();
    assert_eq!(status.code(), Some(4));
    let released = kamotsu_without_lean(dir.path(), &["build", "--release", "--unreviewed"]);
    assert_eq!(released.code, 0, "{}", released.summary());
    let status = Command::new(dir.path().join("target/release/host")).status().unwrap();
    assert_eq!(status.code(), Some(4));
}

// ---- `test --native --sanitize` with a case that has no native harness ----------------------

const PARTIAL_SUITE: &str = r#"pub fn spend(t: Token) -> u8 {
    let Token { n } = t;
    n
}

pub fn add(a: u8, b: u8) -> u8 {
    a + b
}

#[test]
fn adds() {
    let x = add(2, 3);
    assert x == 5;
}

fn main() {}
"#;

/// The examples of `spend` manufacture a linear value, so they have no native harness
/// (K0506); those of `add` have one.
const PARTIAL_EXAMPLES: &str = r#"#[linear]
pub struct Token { pub n: u8 }

pub fn spend(t: Token) -> u8
    ensures result == t.n;

pub fn add(a: u8, b: u8) -> u8
    requires a < 100 && b < 100
    ensures result == a + b;

example spend(Token { n: 1 }) == 1;
example spend(Token { n: 2 }) != 1;
example add(1, 2) == 3;
example add(1, 2) != 4;
"#;

/// A skipped case still fails sanitizer qualification (K0102, ch. 05 §11.3), but only
/// after both instrumented builds have run every case that has a native harness:
/// ThreadSanitizer also runs when the AddressSanitizer pass skipped a case.
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn sanitizers_run_every_harnessed_case_before_refusing_a_skipped_one() {
    require_native_tools();
    let dir = services_package(PARTIAL_SUITE, &["io"], false);
    fs::write(dir.path().join("src/main.spec.mkt"), PARTIAL_EXAMPLES).unwrap();
    let plain = kamotsu_without_lean(dir.path(), &["test", "--native"]);
    assert_eq!(plain.code, 0, "{}", plain.summary());
    let skipped = plain.messages_of("K0506");
    assert_eq!(skipped.len(), 2, "{}", plain.summary());
    assert!(skipped.iter().all(|m| m.contains("cannot manufacture a linear resource")), "{}", plain.summary());
    let sanitized = kamotsu_without_lean(dir.path(), &["test", "--native", "--sanitize"]);
    assert_ne!(sanitized.code, 0, "{}", sanitized.summary());
    assert!(sanitized.messages_of("K0102").iter().any(|m| m.contains("asan requires a nonempty suite")), "{}", sanitized.summary());
    for mode in ["asan", "tsan"] {
        let ran = |kind: &str, name: &str| {
            sanitized.messages.iter().any(|m| m["kind"] == kind && m["name"].as_str().is_some_and(|n| n.ends_with(name)) && m["mode"] == mode && m["passed"] == true)
        };
        assert!(ran("test", "adds"), "the harnessed test did not pass under {mode}:\n{}", sanitized.summary());
        assert!(ran("example", "@example3") && ran("example", "@example4"), "the harnessed examples did not pass under {mode}:\n{}", sanitized.summary());
    }
}

/// Regression (C0101 "vec_extend_from_slice takes a shared slice" at `build`, after the
/// front end and the proofs had accepted the program): a package constant as the source.
/// Each extension has its own reservation: the length of `v` after an earlier extension in
/// the same branch is not available to the next precondition (K0207).
const CONSTANT_EXTEND: &str = r#"const H2: [u8; 3] = [2u8, 104, 50];
const NONE: [u8; 0] = [];

fn main() -> u8
    uses alloc, io
{
    let mut v: Vec<u8> = vec_new();
    let first: bool = vec_try_reserve(&mut v, 3);
    if first {
        vec_extend_from_slice(&mut v, &H2);
    }
    let empty: bool = vec_try_reserve(&mut v, 0);
    if empty {
        vec_extend_from_slice(&mut v, &NONE);
    }
    let second: bool = vec_try_reserve(&mut v, 3);
    if second {
        vec_extend_from_slice(&mut v, &H2);
    }
    print_bytes(&v);
    0
}
"#;

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_constant_extends_a_vector_natively() {
    require_native_tools();
    let dir = services_package(CONSTANT_EXTEND, &["alloc", "io"], false);
    let built = kamotsu_without_lean(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let out = Command::new(dir.path().join("target/debug/host")).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, [2, 104, 50, 2, 104, 50]);
}

// ---- 128-bit example arguments and results in the native harness ----------------------------

const WIDE: &str = r#"pub fn add_amount(a: u128, b: u128) -> (bool, u128) {
    if a > u128::MAX - b { (false, 0) } else { (true, a + b) }
}

pub fn half(a: u128) -> u128 {
    a / 2
}

pub fn pred(a: i128) -> i128 {
    a - 1
}

fn main() {}
"#;

/// Arguments of 2^127 and more (the interpreter holds them outside `i128`) and results
/// outside `u64` and `i64`; `add_amount(u128::MAX, 1)` is the case `core_fees` could not run.
const WIDE_SPEC: &str = r#"pub fn add_amount(a: u128, b: u128) -> (bool, u128)
    ensures result.0 ==> result.1 as int == a as int + b as int
    ensures !result.0 ==> a as int + b as int > u128::MAX as int;

pub fn half(a: u128) -> u128
    ensures result as int * 2 <= a as int;

pub fn pred(a: i128) -> i128
    requires a > i128::MIN
    ensures result as int == a as int - 1;

example add_amount(u128::MAX, 1) == (false, 0);
example add_amount(18446744073709551615, 1) == (true, 18446744073709551616);
example add_amount(1, 2) != (false, 0);
example half(340282366920938463463374607431768211455) == 170141183460469231731687303715884105727;
example half(36893488147419103232) == 18446744073709551616;
example half(200000000000000000000000000000000000001) == 100000000000000000000000000000000000000;
example half(4) != 3;
example pred(170141183460469231731687303715884105727) == 170141183460469231731687303715884105726;
example pred(-9223372036854775808) == -9223372036854775809;
example pred(-170141183460469231731687303715884105727) == -170141183460469231731687303715884105728;
example pred(1) != 1;
"#;

/// Regression: such an argument was not run natively (`K0506` "a value of an unsupported
/// shape for type u128"), and such a result made the native run fault on the checked cast
/// to the 64-bit console intrinsics (`K0505`, status 102). Every case now runs and agrees.
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn wide_integer_examples_run_natively_and_agree() {
    require_native_tools();
    let dir = services_package(WIDE, &[], false);
    fs::write(dir.path().join("src/main.spec.mkt"), WIDE_SPEC).unwrap();
    let run = kamotsu_without_lean(dir.path(), &["test", "--native"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert!(run.messages_of("K0506").is_empty() && run.messages_of("K0505").is_empty(), "{}", run.summary());
    let agreed = run.messages.iter().filter(|m| m["kind"] == "example" && m["mode"] == "native" && m["passed"] == true && m["skipped"] == false).count();
    assert_eq!(agreed, WIDE_SPEC.matches("example ").count(), "{}", run.summary());
}

/// A 0.2 package of the D-207 graph: `name`, the module `name`, a strict manifest with `extra`
/// appended, the source and the contract of its one public function.
fn graph_package(base: &Path, name: &str, extra: &str, source: &str, spec: &str) {
    let dir = base.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Kamotsu.toml"),
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n[verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\nfunctional_correctness = \"required\"\nconcurrency_safety = \"required\"\n{extra}"
        ),
    )
    .unwrap();
    let module = if extra.contains("[library]") { name } else { "main" };
    fs::write(dir.join(format!("src/{module}.mkt")), source).unwrap();
    if !spec.is_empty() {
        fs::write(dir.join(format!("src/{module}.spec.mkt")), spec).unwrap();
    }
}

/// D-207: the toolchain links one `std` for the whole source graph. `texty` imports
/// `std::string`, whose allocating functions then link into every package of the graph. No
/// package grants anything and none reaches an allocating function, so none is charged for
/// them (before D-207, `quiet` failed with `E0701` for `String::try_clone`, `try_from` and
/// `try_push_str`). A package that does reach an allocating `std` function still needs the
/// grant.
#[test]
fn a_package_is_charged_only_for_the_std_functions_it_reaches() {
    let d = Dir::new("std-reach");
    let quiet = "pub fn seven() -> u8 { 7 }\n";
    let quiet_spec = "pub fn seven() -> u8 ensures result == 7;\nexample seven() == 7;\nexample seven() != 6;\n";
    graph_package(d.path(), "quiet", "[library]\nmodules = [\"quiet\"]\n", quiet, quiet_spec);
    graph_package(
        d.path(),
        "texty",
        "[library]\nmodules = [\"texty\"]\n",
        "use std::string::String;\n\npub fn nine() -> u8 { let s = String::new(); if s.byte_len() == 0 { 9 } else { 9 } }\n",
        "pub fn nine() -> u8 ensures result == 9;\nexample nine() == 9;\nexample nine() != 8;\n",
    );
    let deps = "[dependencies]\nquiet = { path = \"../quiet\" }\ntexty = { path = \"../texty\" }\n";
    graph_package(d.path(), "app", deps, "fn main() -> u8 { quiet::seven() + texty::nine() }\n", "");
    let checked = kamotsu_without_lean(&d.path().join("app"), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    assert!(!checked.has_error("E0701"), "{}", checked.summary());

    // The control: `quiet` now reaches `String::try_from`, so it must declare and be granted
    // `alloc`; the refusal names its own function.
    let reaching = "use std::string::String;\n\npub fn seven() -> u8 {\n    match String::try_from(\"x\") { Ok(s) => 7, Err(e) => 7 }\n}\n";
    let spec = quiet_spec.replace("-> u8 ensures", "-> u8 uses alloc ensures");
    graph_package(d.path(), "quiet", "[library]\nmodules = [\"quiet\"]\n", reaching, &spec);
    let refused = kamotsu_without_lean(&d.path().join("app"), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("E0701"), "{}", refused.summary());
    assert!(refused.messages_of("E0701").iter().any(|m| m.contains("`quiet::seven` uses `alloc`")), "{}", refused.summary());
}
