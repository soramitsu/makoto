//! Static Windows provider. The SDK is needed only for provisioning.
use super::*;
use crate::HostLibrary;
pub(crate) const ID: &str = "windows-static-crypto/1";
pub(super) const FLAGS: &[&str] = &["-DMAKOTO_WINDOWS_CRYPTO=1"];
pub(super) const TLS_HEADER: &str = include_str!("tls.h");
pub(in crate::recipe) const IMPORTS: &str = include_str!("provider-imports.txt");
const FILES: &str = include_str!("provider-files.txt");
const INPUTS: &[(&str, &[u8])] = &[
    ("providers.json", include_bytes!("providers.json")),
    ("bridge.c", include_bytes!("bridge.c")),
    ("crypto.c", include_bytes!("crypto.c")),
    ("host_crypto.c", include_bytes!("../../host_crypto.c")),
    ("rt_abi.h", include_bytes!("../../rt_abi.h")),
    ("tls.c", include_bytes!("tls.c")),
    ("tls.h", TLS_HEADER.as_bytes()),
];

pub(crate) fn headers() -> Digest {
    let text = format!(
        "{}\ntls.h {}\n",
        services::header_digest(),
        digest(DigestKind::Tool, TLS_HEADER.as_bytes())
    );
    digest(DigestKind::Tool, text.as_bytes())
}

fn inventory(target: Target, files: &BTreeMap<String, Digest>) -> String {
    let mut text = format!("makoto.windows-provider.v1\n{}\n", target.name());
    for (name, bytes) in INPUTS {
        text.push_str(&format!("{name} {}\n", digest(DigestKind::Tool, bytes)));
    }
    for (name, hash) in files {
        text.push_str(&format!("{name} {hash}\n"));
    }
    text
}

pub(crate) fn measure() -> Result<HostLibrary, Diagnostics> {
    let missing = || {
        diagnostic(
            super::super::NO_HOST_RUNTIME,
            "set MAKOTO_WINDOWS_CRYPTO to the absolute path of a provisioned native provider",
        )
    };
    let target = Target::native()
        .filter(|t| t.is_windows())
        .ok_or_else(missing)?;
    let root = std::env::var_os("MAKOTO_WINDOWS_CRYPTO")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .ok_or_else(missing)?;
    measure_at(&fs::canonicalize(root).map_err(|_| missing())?, target)
}

fn measure_at(root: &Path, target: Target) -> Result<HostLibrary, Diagnostics> {
    let mut libraries = BTreeMap::new();
    for file in FILES.lines() {
        let name = format!("lib/{file}");
        let bytes = fs::read(root.join(&name))
            .map_err(|_| diagnostic(IO, &format!("missing Windows provider input {file}")))?;
        if file.ends_with(".lib") && !bytes.starts_with(b"!<arch>\n") {
            return Err(diagnostic(BUILD, "expected a regular Windows COFF archive"));
        }
        if file.ends_with(".obj")
            && !bytes.starts_with(&Platform::select(target)?.machine.to_le_bytes())
        {
            return Err(diagnostic(
                BUILD,
                "Windows provider object targets the wrong machine",
            ));
        }
        libraries.insert(name, digest(DigestKind::Tool, &bytes));
    }
    let expected = inventory(target, &libraries);
    if !fs::read(root.join("provider.lock")).is_ok_and(|b| b == expected.as_bytes()) {
        return Err(diagnostic(
            BUILD,
            "Windows provider lock differs from the target, pinned sources or linked files",
        ));
    }
    Ok(HostLibrary {
        name: ID,
        location: root.to_path_buf(),
        headers: digest(DigestKind::Tool, expected.as_bytes()),
        header_files: BTreeMap::new(),
        libraries,
    })
}

pub(super) fn stage(library: &HostLibrary, path: &Path) -> Result<(), Diagnostics> {
    // Paths come only from the compiler. Stage the bytes just checked.
    for file in FILES.lines() {
        let name = format!("lib/{file}");
        let bytes = fs::read(library.location.join(&name))
            .map_err(|_| diagnostic(IO, "missing measured Windows provider input"))?;
        if library.libraries.get(&name) != Some(&digest(DigestKind::Tool, &bytes)) {
            return Err(diagnostic(
                BUILD,
                "Windows provider changed after measurement",
            ));
        }
        fs::write(path.join(file), bytes)
            .map_err(|_| diagnostic(IO, "could not stage a measured provider input"))?;
    }
    Ok(())
}

const CONSOLE: &[&str] = &[
    "exit", "stdin", "stdout", "stderr", "fwrite", "fputs", "fflush", "fgetc", "ferror", "calloc",
    "free", "memcpy", "memmove", "memset", "memcmp",
];

pub(super) fn remap() -> Vec<String> {
    CONSOLE
        .iter()
        .map(|name| format!("-D{name}=mk_win_{name}"))
        .collect()
}

pub(super) fn link_flags() -> Vec<String> {
    let mut flags: Vec<String> = LINK_FLAGS
        .iter()
        .copied()
        .filter_map(|s| match s {
            "/entry:makoto_entry" => Some("/entry:mainCRTStartup".into()),
            "stack.obj" | "kernel32.lib" => None,
            _ => Some(s.to_owned()),
        })
        .collect();
    flags.extend([
        "/stack:8388608".into(),
        "services.obj".into(),
        "ntdll.lib".into(),
        "ws2_32.lib".into(),
    ]);
    flags.extend(FILES.lines().map(str::to_owned));
    flags
}

pub(super) fn winsock(base: &str) -> String {
    let mut extra = String::from("\n");
    for line in IMPORTS.lines() {
        if let Some((dll, name)) = line.split_once(' ') {
            if dll.eq_ignore_ascii_case("ws2_32.dll") && !base.lines().any(|l| l.trim() == name) {
                extra.push_str(&format!("    {name}\n"));
            }
        }
    }
    extra
}

pub(in crate::recipe) fn allowed_import(dll: &[u8], symbol: &[u8]) -> bool {
    IMPORTS.lines().any(|line| {
        line.split_once(' ').is_some_and(|(lib, name)| {
            lib.as_bytes().eq_ignore_ascii_case(dll) && name.as_bytes() == symbol
        })
    })
}

pub(in crate::recipe) fn allowed_external(name: &[u8]) -> bool {
    if let Some(suffix) = name.strip_prefix(b"mk_win_") {
        return CONSOLE.iter().any(|n| n.as_bytes() == suffix);
    }
    matches!(
        name,
        b"mk_os_tls_connect"
            | b"mk_os_tls_verified"
            | b"mk_os_tls_client"
            | b"mk_os_tls_server"
            | b"mk_os_tls_server_no_client_auth"
            | b"mk_os_tls_peer_der"
            | b"mk_os_tls_alpn"
            | b"mk_os_x25519_public"
            | b"mk_os_x25519_shared"
            | b"mk_os_mlkem768_public"
            | b"mk_os_mlkem768_decap"
            | b"mk_os_mldsa65_verify"
            | b"mk_os_chacha_seal"
            | b"mk_os_chacha_open"
            | b"mk_os_argon2id"
            | b"mk_os_bls_sign"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_provider_rechecks_each_input_before_linking() {
        let root = Stage::new(&std::env::temp_dir()).unwrap();
        let target = Target::X86_64Windows;
        let lib = root.0.join("lib");
        fs::create_dir(&lib).unwrap();
        let mut files = BTreeMap::new();
        for file in FILES.lines() {
            let bytes: &[u8] = if file.ends_with(".obj") {
                b"\x64\x86"
            } else {
                b"!<arch>\n"
            };
            fs::write(lib.join(file), bytes).unwrap();
            files.insert(format!("lib/{file}"), digest(DigestKind::Tool, bytes));
        }
        assert!(measure_at(&root.0, target).is_err());
        fs::write(root.0.join("provider.lock"), inventory(target, &files)).unwrap();
        assert!(measure_at(&root.0, Target::Arm64Windows).is_err());
        let measured = measure_at(&root.0, target).unwrap();
        let dest = Stage::new(&std::env::temp_dir()).unwrap();
        stage(&measured, &dest.0).unwrap();
        for file in FILES.lines() {
            let original = fs::read(lib.join(file)).unwrap();
            assert_eq!(fs::read(dest.0.join(file)).unwrap(), original);
            let mut edited = original.clone();
            edited.push(11);
            fs::write(lib.join(file), edited).unwrap();
            assert!(measure_at(&root.0, target).is_err());
            assert!(stage(&measured, &dest.0).is_err());
            fs::write(lib.join(file), original).unwrap();
        }
    }

    #[test]
    fn windows_provider_limits_imports_and_uses_named_winsock() {
        assert!(allowed_external(b"mk_os_tls_client"));
        assert!(allowed_external(b"mk_os_tls_server"));
        assert!(allowed_external(b"mk_os_tls_server_no_client_auth"));
        assert!(allowed_external(b"mk_os_bls_sign"));
        assert!(!services::allowed_external(b"mk_os_bls_sign"));
        assert!(!allowed_external(b"SSL_connect"));
        assert!(!allowed_external(b"mk_win_system"));
        assert!(allowed_import(b"ws2_32.dll", b"inet_pton"));
        assert!(!allowed_import(b"KERNEL32.dll", b"inet_pton"));
        assert!(!allowed_import(b"libcrypto-3.dll", b"EVP_MD_fetch"));
        let base = include_str!("ws2_32.def");
        let names = format!("{base}{}", winsock(base));
        assert_eq!(names.lines().filter(|l| l.trim() == "inet_pton").count(), 1);
        assert_eq!(
            names.lines().filter(|l| l.trim() == "closesocket").count(),
            1
        );
        assert!(!names.contains('@'));
    }
}
