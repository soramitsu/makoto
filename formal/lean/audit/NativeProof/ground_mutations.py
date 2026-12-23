"""Exercise altered Ukehi evaluator bodies in an isolated Rust library."""
import os
from pathlib import Path
import subprocess
import tempfile


BIG = [
    ("Term::Int(x.div_euclid(y))",'Term::Int(if super::audit_variant("exact-division") {x / y} else {x.div_euclid(y)})'),
    ("Term::Int(x.rem_euclid(y))",'Term::Int(if super::audit_variant("exact-remainder") {x % y} else {x.rem_euclid(y)})'),
    ("Op::Div if !y.is_zero()",'Op::Div if !y.is_zero() || super::audit_variant("exact-zero")'),
    ("!self.0.contains(&g.claim)",'(!self.0.contains(&g.claim) && !super::audit_variant("exact-selection"))'),
    ("!g.hyps.is_empty()",'(!g.hyps.is_empty() && !super::audit_variant("exact-context"))'),
]


def changed(source, mutations=None):
    mutations = mutations or [
        ("bits >= modulus / 2", '(if audit_variant("sign") {bits > modulus / 2} else {bits >= modulus / 2})'),
        ('"Makoto.bor" => a | b,','"Makoto.bor" => if audit_variant("bitwise") {a & b} else {a | b},'),
        ("a.checked_div_euclid(b)?",'if audit_variant("division") {a.checked_div(b)?} else {a.checked_div_euclid(b)?}'),
        ("Arc::from(&xs[lo..hi])",'Arc::from(if audit_variant("slice") {&xs[lo..lo]} else {&xs[lo..hi]})'),
        ("for i in lo..hi {",'let hi = if audit_variant("endpoint"){hi.checked_add(1)?}else{hi};for i in lo..hi {'),
        ("s.clone().update(*i, *x)?", 's.clone().update(if audit_variant("cell") {0} else {*i}, *x)?'),
        ("s.subrange(*a, *b)", 's.subrange(if audit_variant("offset"){0}else{*a}, *b)'),
    ]
    for old,new in mutations:
        if source.count(old)!=1:
            raise ValueError(f"expected a unique ground mutation at {old}")
        source=source.replace(old,new)
    return source


VARIANT = '\nfn audit_variant(w: &str) -> bool { std::env::var("MAKOTO_GROUND_VARIANT").ok().as_deref()==Some(w) }\n'


def compile_probe(file, output, lib, deps, front=None):
    extra = ["--extern","makoto_front="+str(front)] if front else []
    subprocess.run(["rustc","--edition=2021","-Dwarnings",str(file),"--extern","ukehi="+str(lib),*extra,
                    "-L","dependency="+str(deps),"-o",str(output)],check=True)


def mutations(source_root, crate_dir, deps, libraries, expected):
    with tempfile.TemporaryDirectory(prefix="makoto-ground-mutants-") as tmp:
        directory=Path(tmp)
        src=directory/"src"
        src.mkdir()
        for module in source_root.iterdir():
            if module.name=="ground.rs":
                (src/module.name).write_text(changed(module.read_text())+VARIANT)
            elif module.name=="ground":
                (src/module.name).mkdir()
                for part in module.iterdir():
                    copy=src/module.name/part.name
                    if part.name=="big_examples.rs":
                        copy.write_text(changed(part.read_text(),BIG))
                    else:
                        copy.symlink_to(part, target_is_directory=part.is_dir())
            else:
                (src/module.name).symlink_to(module, target_is_directory=module.is_dir())
        # The compiled library retains every production module. Only the twelve
        # indicated expressions can differ, and each run enables just one.
        targets=["makoto_base","makoto_core","makoto_validate","makoto_interp","num_bigint","num_traits","serde","serde_json"]
        lib=directory/"libground_probe.rlib"
        args=["rustc","--edition=2021","--crate-type=rlib","--crate-name","ground_probe",str(src/"lib.rs"),
              "-L","dependency="+str(deps),"-o",str(lib)]
        for name in targets:
            args.extend(["--extern",name+"="+str(libraries[name])])
        subprocess.run(args,check=True,env={**os.environ,"CARGO_MANIFEST_DIR":str(source_root.parent)})
        probe=directory/"observer"
        compile_probe(crate_dir/"ground_cases.rs",probe,lib,deps,libraries["makoto_front"])
        off=subprocess.check_output([probe],text=True,env={**os.environ,"MAKOTO_GROUND_VARIANT":"off"})
        if off!=expected:
            raise ValueError("isolated ground library differs with mutations disabled")
        for key in ["sign","bitwise","division","slice","endpoint","cell","offset",
                    "exact-division","exact-remainder","exact-zero","exact-selection","exact-context"]:
            mutant=subprocess.run([probe],env={**os.environ,"MAKOTO_GROUND_VARIANT":key},capture_output=True,text=True)
            if mutant.returncode==0 and mutant.stdout==off:
                raise ValueError("ground mutation retained every result: "+key)
        print("Twelve independently enabled Rust mutations changed or invalidated concrete results.")
