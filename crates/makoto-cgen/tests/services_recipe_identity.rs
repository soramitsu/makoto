//! The `/2` services recipe of a program without TLS: its identity and the bytes it builds.
//!
//! The test uses the public interface alone, so the same file runs against an earlier
//! compiler. With `--nocapture` it prints one line. Equal lines from two compilers on one
//! host mean that a program without TLS has the same recipe and the same executable.

use makoto_cgen::{build, HostLibraries, HostNeeds, HostPrefixes, Recipe, Target};

#[test]
fn a_program_without_tls_builds_the_same_bytes_under_recipe_2() {
    let Some(target) = Target::native().filter(|target| !target.is_windows()) else { return };
    if cfg!(target_os = "linux") && !cfg!(feature = "linux-recipe-tests") {
        eprintln!("not run: the Linux release tools were not asked for");
        return;
    }
    let needs = HostNeeds::thread();
    let recipe = Recipe::for_target(target).unwrap();
    let libraries = HostLibraries::measure(needs, &HostPrefixes { openssl: Vec::new(), blst: Vec::new() })
        .and_then(|libraries| libraries.inventoried(needs, &recipe))
        .unwrap();
    let recipe = recipe.with_services_runtime(libraries).unwrap();
    assert_eq!(recipe.id(), makoto_cgen::recipe::SERVICES_RECIPE_ID);
    let source = "#include <stdint.h>\nextern int64_t mk_os_steady_ms(void);\n\
                  int main(void) { return mk_os_steady_ms() < 0; }\n";
    let root = std::env::temp_dir().join(format!("makoto-recipe-2-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let built = ["one", "two"].map(|name| {
        let out = root.join(name);
        std::fs::create_dir_all(&out).unwrap();
        build(source, &recipe, &out).unwrap()
    });
    assert_eq!(built[0].digest, built[1].digest);
    println!("recipe-2 {} {} artifact {}", recipe.id(), recipe.digest(), built[0].digest);
    std::fs::remove_dir_all(root).unwrap();
}
