"""Bind Lean import resolution to the checked text and compiled bytes of each project module."""
from functools import lru_cache
import os
from pathlib import Path
import subprocess
import tempfile

from flow import PIN
from macho import require
from norito import sha


def closure(seeds, paths, *, artifact_roots):
    """Walk Lean's resolved imports. The pinned Lean distribution supplies Init/Std/Lean."""
    lib=(PIN/'.lake/build/lib/lean').resolve()
    builtin=(Path(subprocess.check_output(['lean','--print-prefix'],cwd=PIN,text=True).strip())/'lib/lean').resolve()
    paths=[p.resolve() for p in paths]
    roots=sorted({*paths,*[p.resolve() for p in artifact_roots]},key=lambda p:len(p.parts),reverse=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    pending=[p.resolve() for p in seeds]
    # A seed may be shadowed even when no other seed directly imports it.
    # Resolve the seed names through the same LEAN_PATH as the endpoint proof.
    names=[]
    for obj in pending:
        root=next(r for r in roots if obj.is_relative_to(r))
        names.append('.'.join(obj.relative_to(root).with_suffix('').parts))
    require(names,'no compiled Lean modules in the proof archive')
    with tempfile.TemporaryDirectory(prefix='norito-imports-') as tmp:
        probe=Path(tmp)/'Imports.lean'
        probe.write_text(''.join('import '+name+'\n' for name in sorted(set(names))))
        resolved=subprocess.check_output(['lean','--deps',str(probe)],cwd=PIN,env=env,text=True)
        pending.extend(Path(p).resolve() for p in resolved.splitlines())
    seen=set()
    out={}
    while pending:
        obj=pending.pop()
        if obj in seen or obj.is_relative_to(builtin):
            continue
        seen.add(obj)
        root=next((r for r in roots if obj.is_relative_to(r)),None)
        require(root is not None and obj.is_file() and obj.suffix=='.olean','unbound compiled import '+str(obj))
        rel=obj.relative_to(root)
        name='.'.join(rel.with_suffix('').parts)
        source=(PIN/rel if root==lib else obj).with_suffix('.lean')
        require(source.is_file(),'missing checked Lean text for '+name)
        record={'source_sha256':sha(source.read_bytes()),'object_sha256':sha(obj.read_bytes())}
        require(out.setdefault(name,record)==record,'different compiled objects resolve '+name)
        deps=subprocess.check_output(['lean','--deps',str(source)],cwd=PIN,env=env,text=True).splitlines()
        for dep in deps:
            path=Path(dep)
            require(path.is_absolute() and path.suffix=='.olean','unexpected Lean import resolution: '+dep)
            pending.append(path.resolve())
    return dict(sorted(out.items()))


def assert_objects(expected,actual):
    require(isinstance(expected,dict) and bool(expected) and set(expected)==set(actual),'incomplete compiled-module import set')
    for name in expected:
        require(expected[name]==actual[name],'changed Lean source or compiled module '+name)


@lru_cache(maxsize=None)
def recompile_support(name,source_hash,object_hash):
    """Require each project toolchain module to compile byte-for-byte from its recorded text."""
    rel=Path(*name.split('.'))
    src=(PIN/rel).with_suffix('.lean')
    if not src.is_file():
        return
    require(sha(src.read_bytes())==source_hash,'wrong project source for '+name)
    setup=(PIN/'.lake/build/ir'/rel).with_suffix('.setup.json')
    flags=['--setup',str(setup)] if setup.is_file() else []
    with tempfile.TemporaryDirectory(prefix='norito-support-module-') as tmp:
        obj=Path(tmp)/(name+'.olean')
        env=dict(os.environ,LEAN_PATH=str(PIN/'.lake/build/lib/lean'))
        subprocess.run(['lean','-j1','-R',str(PIN),*flags,'-o',str(obj),str(src)],cwd=PIN,env=env,check=True)
        require(sha(obj.read_bytes())==object_hash,'compiled support disagrees with its Lean source: '+name)


def objects(directory, paths):
    """Include every proof object in this generation and every non-toolchain import."""
    found=closure(sorted(directory.rglob('*.olean')),paths,artifact_roots=paths)
    for name,identity in found.items():
        recompile_support(name,identity['source_sha256'],identity['object_sha256'])
    return found


def check_archive(report,directory,paths):
    actual=objects(directory,paths)
    assert_objects(report.get('compiled_modules'),actual)
    return actual


def stale_archive_control(directory,paths):
    """Place a real object from a different module beside the original checked source."""
    import shutil
    candidates=sorted(directory.glob('*.olean'))
    require(len(candidates)>=2,'not enough archived proof modules for control')
    first,second=candidates[:2]
    baseline=closure([first],paths,artifact_roots=paths)
    with tempfile.TemporaryDirectory(prefix='norito-stale-module-') as temp:
        changed=Path(temp)
        shutil.copyfile(first.with_suffix('.lean'),changed/first.with_suffix('.lean').name)
        shutil.copyfile(second,changed/first.name)
        observed=closure([changed/first.name],[changed,*paths],artifact_roots=[changed,*paths])
        try:
            assert_objects(baseline,observed)
        except ValueError:
            require(baseline[first.stem]['source_sha256']==observed[first.stem]['source_sha256'] and
                    baseline[first.stem]['object_sha256']!=observed[first.stem]['object_sha256'],
                    'stale control did not isolate the compiled module')
            return first.stem
    raise ValueError('accepted a substituted compiled proof module')
