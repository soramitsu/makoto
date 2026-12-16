//! The /2 recipe has no ambient SDK. Its headers, implementation, import
//! declarations and additional arguments are embedded, measured and staged.
use super::*;
use crate::{HostLibraries, HostNeeds};

const SERVICE_HEADERS: &[(&str, &str)] = &[
    ("include/rt_abi.h", include_str!("../../rt_abi.h")),
    ("include/scheduler.h", include_str!("scheduler.h")),
    ("include/fs.h", include_str!("fs.h")),
    ("include/net.h", include_str!("net.h")),
];
const SOURCE: &str = include_str!("services.c");
pub(super) const RUNTIME_FLAG: &str = "-DMAKOTO_SERVICES=1";
const IMPORTS: &[(&str, &str)] = &[
    ("services", include_str!("services.def")),
    ("advapi32", include_str!("advapi32.def")),
    ("bcrypt", include_str!("bcrypt.def")),
    ("shell32", include_str!("shell32.def")),
    ("ws2_32", include_str!("ws2_32.def")),
];

pub(in crate::recipe) fn allowed_import(dll: &[u8], name: &[u8]) -> bool {
    IMPORTS.iter().any(|(_, def)| {
        let mut lines = def.lines();
        let library = lines.next().and_then(|line| line.strip_prefix("LIBRARY "));
        library.is_some_and(|lib| dll.eq_ignore_ascii_case(lib.as_bytes()))
            && lines.next() == Some("EXPORTS")
            && lines.any(|symbol| name == symbol.trim().as_bytes())
    })
}

// The program never imports system functions directly. Limit the additional
// undefined references to the C ABI implemented by the embedded services.
pub(in crate::recipe) fn allowed_external(name: &[u8]) -> bool {
    matches!(
        name,
        b"mk_os_init"
            | b"mk_vec_env_copy"
            | b"mk_print_bytes"
            | b"mk_eprint_bytes"
            | b"mk_rt_main"
            | b"mk_rt_main_single"
            | b"mk_rt_set_max_handles"
            | b"mk_heap_alloc"
            | b"mk_heap_realloc"
            | b"mk_heap_free"
            | b"mk_rt_spawn"
            | b"mk_rt_join"
            | b"mk_rt_detach"
            | b"mk_rt_cancel"
            | b"mk_rt_yield"
            | b"mk_rt_park"
            | b"mk_rt_unpark"
            | b"mk_rt_current"
            | b"mk_rt_task_id"
            | b"mk_rt_workers"
            | b"mk_rt_lock"
            | b"mk_rt_unlock"
            | b"mk_os_arg"
            | b"mk_os_env_get"
            | b"mk_os_open"
            | b"mk_os_read"
            | b"mk_os_read_at"
            | b"mk_os_write"
            | b"mk_os_sync"
            | b"mk_os_close"
            | b"mk_os_tempfile"
            | b"mk_os_mkdir"
            | b"mk_os_link"
            | b"mk_os_unlink"
            | b"mk_os_dir_next"
            | b"mk_os_file_snapshot"
            | b"mk_os_steady_ms"
            | b"mk_os_unix_seconds"
            | b"mk_os_unix_ms"
            | b"mk_os_sleep_ms"
            | b"mk_os_sleep_until"
            | b"mk_os_random"
            | b"mk_os_connect"
            | b"mk_os_listen"
            | b"mk_os_local_port"
            | b"mk_os_accept"
            | b"mk_os_recv"
            | b"mk_os_send"
            | b"mk_os_shutdown"
            | b"mk_os_net_close"
    )
}

pub(super) fn service_header(path: &str) -> bool {
    SERVICE_HEADERS.iter().any(|(name, _)| *name == path)
}

fn fingerprint<'a>(files: impl Iterator<Item = &'a (&'static str, &'static str)>) -> Digest {
    let mut inventory = String::from("makoto.windows-services.v1\n");
    for (name, contents) in files {
        inventory.push_str(&format!(
            "{name} {}\n",
            digest(DigestKind::Tool, contents.as_bytes())
        ));
    }
    digest(DigestKind::Tool, inventory.as_bytes())
}

pub(crate) fn header_digest() -> Digest {
    fingerprint(HEADERS.iter().chain(SERVICE_HEADERS))
}

pub(crate) fn components() -> Vec<(&'static str, Digest)> {
    let runtime = fingerprint(
        SERVICE_HEADERS
            .iter()
            .chain(IMPORTS)
            .chain(&[("services.c", SOURCE)]),
    );
    vec![("windows-host-runtime/1", runtime)]
}

pub(in crate::recipe) fn id(target: Target) -> &'static str {
    match target {
        Target::X86_64Windows => "cc-windows-x86_64/2",
        Target::Arm64Windows => "cc-windows-arm64/2",
        _ => unreachable!(),
    }
}
fn import_flags(name: &str) -> [String; 3] {
    [
        "/lib".into(),
        format!("/def:{name}.def"),
        format!("/out:{name}.lib"),
    ]
}
pub(super) fn link_flags() -> Vec<String> {
    let mut flags: Vec<_> = LINK_FLAGS
        .iter()
        .map(|&f| {
            match f {
                "/entry:makoto_entry" => "/entry:makoto_service_entry",
                _ => f,
            }
            .to_string()
        })
        .collect();
    flags.extend(["/stack:8388608".into(), "services.obj".into()]);
    flags.extend(IMPORTS.iter().map(|(name, _)| format!("{name}.lib")));
    flags
}

pub(in crate::recipe) fn attach(
    recipe: &mut WindowsRecipe,
    base: Digest,
    libs: &HostLibraries,
) -> Result<Digest, Diagnostics> {
    if recipe.services
        || libs.needs() != HostNeeds::thread()
        || !libs.libraries().is_empty()
        || libs.runtime_headers() != Some(header_digest())
    {
        return Err(diagnostic(
            BUILD,
            "expected only the measured Windows services runtime",
        ));
    }
    let error = || diagnostic(ENV, "invalid Windows services recipe identity");
    let mut record = from_canonical("{}").map_err(|_| error())?;
    record["id"] = id(recipe.platform.target).into();
    record["base"] = base.to_string().into();
    record["runtime_flag"] = RUNTIME_FLAG.into();
    record["headers"] = header_digest().to_string().into();
    record["components"] = components()
        .into_iter()
        .map(|(id, hash)| vec![id.to_owned(), hash.to_string()])
        .collect::<Vec<_>>()
        .into();
    record["compile"] = [
        "-MD",
        "-MF",
        "services.d",
        "-MT",
        "program.o",
        "-c",
        "services.c",
        "-o",
        "services.obj",
    ]
    .to_vec()
    .into();
    record["imports"] = IMPORTS
        .iter()
        .map(|(name, _)| import_flags(name).to_vec())
        .collect::<Vec<_>>()
        .into();
    record["link"] = link_flags().into();
    let bytes = to_canonical(&record).map_err(|_| error())?;
    recipe.services = true;
    Ok(digest(DigestKind::Recipe, bytes.as_bytes()))
}

pub(super) fn stage(recipe: &WindowsRecipe, path: &Path) -> Result<(), Diagnostics> {
    let io = |_| diagnostic(IO, "could not stage Windows services inputs");
    for &(name, contents) in SERVICE_HEADERS {
        fs::write(path.join(name), contents).map_err(io)?;
    }
    fs::write(path.join("services.c"), SOURCE).map_err(io)?;
    compile(recipe, path, "services", &[], true)?;
    for (name, def) in IMPORTS {
        fs::write(path.join(format!("{name}.def")), def).map_err(io)?;
        let mut linker = recipe.host.command(recipe.host.linker);
        linker
            .arg(recipe.platform.link_machine)
            .args(import_flags(name));
        checked_run(
            recipe,
            &mut linker,
            path,
            recipe.host.linker,
            &recipe.linker_libraries,
            "LLD could not create a Windows services import library",
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_services_restrict_imports_by_dll_and_keep_the_abi_separate() {
        assert!(allowed_import(b"WS2_32.dll", b"send"));
        assert!(!allowed_import(b"KERNEL32.dll", b"send"));
        assert!(allowed_import(b"kernel32.dll", b"CreateThread"));
        assert!(!allowed_import(b"other.dll", b"CreateThread"));
        assert!(!allowed_import(b"KERNEL32.dll", b"CreateProcessW"));
        assert!(allowed_external(b"mk_rt_spawn"));
        assert!(!allowed_external(b"__imp_CreateThread"));
        assert!(!allowed_external(b"mk_os_tls_client"));
        assert_ne!(id(Target::Arm64Windows), id(Target::X86_64Windows));
        assert_ne!(components()[0].1, header_digest());
    }

    #[cfg(windows)]
    #[test]
    #[ignore = "requires pinned Windows Clang and LLD"]
    fn windows_services_execute_and_reproduce() {
        use crate::{HostPrefixes, Recipe};
        let target = Target::native().unwrap();
        let base = Recipe::for_target(target).unwrap();
        let needs = HostNeeds::thread();
        let libs = HostLibraries::measure(needs, &HostPrefixes::from_environment()).unwrap();
        assert!(base.clone().with_services_runtime(libs.clone()).is_err());
        let inventory = libs.inventoried(needs, &base).unwrap();
        assert_eq!(inventory.runtime_components(), components());
        assert_eq!(inventory.runtime_headers(), Some(header_digest()));
        let services = base
            .clone()
            .with_services_runtime(inventory.clone())
            .unwrap();
        assert!(services.clone().with_services_runtime(inventory).is_err());
        assert_eq!(services.id(), id(target));
        assert_ne!(services.digest(), base.digest());
        let root = Stage::new(&std::env::temp_dir()).unwrap();
        let invalid = "extern int CreateThread(void); int main(void) {return CreateThread();}";
        assert!(crate::build(invalid, &services, &root.0.join("invalid")).is_err());
        // Use the same C ABI as the host object. The synthetic client has a
        // test macro so send it directly to the private Windows driver.
        let client = concat!(
            include_str!("../../rt_abi.h"),
            "\n",
            "static int tcp_test(void);\n",
            include_str!("../../../tests/runtime/windows-services.c"),
            "\n",
            include_str!("../../../tests/runtime/windows-net.h"),
            "\n"
        );
        let super::super::super::PlatformRecipe::Windows(recipe, tools) = &services.platform else {
            unreachable!()
        };
        let a = build(client, recipe, tools, &root.0.join("a")).unwrap();
        let b = build(client, recipe, tools, &root.0.join("b")).unwrap();
        assert_eq!(a.digest, b.digest);
        let bytes = fs::read(&a.path).unwrap();
        assert_eq!(bytes, fs::read(&b.path).unwrap());
        assert!(pe::inspect(&bytes, recipe.platform.machine).is_err());
        let output = Command::new(&a.path)
            .arg("two args")
            .env("TRIAL", "value")
            .current_dir(&root.0)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}
