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
        if alpn[0] == 110 || alpn[0] == 117 {
            if rc >= 0 { return 3; }
        } else {
            if rc != 0 { return 4; }
            let closed = os_close(fd);
            assert closed == 0;
        }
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
    for mode in ["v", "d", "n", "u"] {
        let mut verified = Command::new(cmd.get_program());
        verified.current_dir(dir.path()).arg(mode);
        if mode != "u" {
            verified.env("SSL_CERT_FILE", dir.path().join("crt"));
        }
        let output = verified.output().unwrap();
        assert!(output.status.success(), "verified TLS mode {mode}: {output:?}");
    }
    // The certificate the first, unverified handshake wrote, before the runs below
    // replace the file.
    let peer = fs::read(dir.path().join("d"));
    // The host runtime loads no OpenSSL configuration file (D-159). A configuration that
    // would leave the client without algorithms, or with a ciphersuite the server does
    // not offer, changes neither a verified nor an unverified handshake.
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
    // The trust store of `os_tls_verified` is OpenSSL's default one (D-160): the file
    // `SSL_CERT_FILE` names, and the hashed directories `SSL_CERT_DIR` names. Here the
    // test certificate is trusted through a directory alone.
    let hash = String::from_utf8(openssl(&dir, &["x509", "-in", "crt", "-noout", "-subject_hash"])).unwrap();
    fs::create_dir(dir.path().join("roots")).unwrap();
    fs::copy(dir.path().join("crt"), dir.path().join("roots").join(format!("{}.0", hash.trim()))).unwrap();
    let mut directory = Command::new(cmd.get_program());
    directory.current_dir(dir.path()).arg("v").env("SSL_CERT_DIR", dir.path().join("roots"));
    let output = directory.output().unwrap();
    assert!(output.status.success(), "verified TLS with a trusted directory: {output:?}");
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
