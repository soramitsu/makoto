"""Export and independently admit the two complete heap-effect theorems as Saniwa A2 terms."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from saniwa.concrete_a2 import admit, compile_lean, decode, export, prepare_worker, toolchain
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.string_results import archived
from saniwa.verify import portable_goals
from span_calls import bind

# Trust anchors for the qualified concrete callee and source on this immutable candidate.
IMAGE = '25b4ccf4b1b1364ea2479dfe7aae998ab6f159b6ad8a9695d0fa4e6066e268cb'
CORE = '4d3ecb4aea3e1f02ef406f3b74cd00a5244c46eec9b76174c20ec7cb818c0508'
OFUDA = 'sha256:5aff7d23da19cd8fdbb9c63c04f1e459b56868aff9208a37342e32a6d12efa8b'
CLOSURE = '7b409480b2c26bbd9a5859841727a016b48836fd937889f2f8d74b85bb7bfec2'
ORDER = ('field', 'bytes')
FORBIDDEN = ['Norito.Release.SpanTransfer.'+name+phase for name in ORDER for phase in ('Portable','Concrete')]


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def pinned_closure(modules):
    require(sha(canonical(modules)) == CLOSURE, 'different qualified source/object closure')


def checked_copy(source, target, identity):
    data = source.read_bytes()
    require(sha(data) == identity, 'unqualified module bytes: '+source.name)
    target.parent.mkdir(exist_ok=True, parents=True)
    target.write_bytes(data)
    require(sha(target.read_bytes()) == identity, 'module changed in private snapshot')


def inputs(receipt, public_file):
    report, tree = archived(receipt)
    public, public_tree = archived(public_file)
    files = public_tree/'inputs'
    image, core, ofuda = (files/key for key in ('image','artifact','ofuda'))
    require(sha(image.read_bytes()) == report['image_sha256'] == public['image_sha256'] == IMAGE and
            sha(core.read_bytes()) == report['core_sha256'] == CORE and
            digest('ofuda', ofuda.read_bytes()) == report['source_certificate'] == OFUDA and
            report['public_receipt_sha256'] == sha(public_file.read_bytes()) and report['signed'] == public['signed'],
            'different concrete image, signed Core, Ofuda or byte model')
    pinned_closure(report['compiled_modules'])
    source = portable_goals("bridge", image, core)
    require(sha(source.encode()) == report['compiled_modules']['SpanTransfer']['source_sha256'] and
            (tree/'bridge/SpanTransfer.lean').read_text() == source, 'different regenerated bridge')
    kernel_lib = PIN/'.lake/build/lib/lean'
    paths = [tree/'callee', public_tree, public_tree/'full-word', kernel_lib, public_tree/'block', public_tree/'block/words']
    return report, files, source, paths


def between(text, start, end):
    require(text.count(start) == 1 and text.count(end) == 1, 'unexpected generated declaration boundary')
    i = text.index(start)
    j = text.index(end, i)
    return text[i:j]


def project(source):
    # Only definitions from the endpoint and its already checked concrete callee enter the base.
    basis = between(source, 'import SpanWriter', 'theorem calleeBytes')
    theorem = between(source, 'theorem calleeBytes', 'def fieldNative')
    for name in ORDER:
        basis += between(source, f'def {name}Native', f'theorem {name}Portable')
    basis += 'end Norito.Release.SpanTransfer\n'
    goals = ['import SpanConcreteBasis\nnamespace MakotoPkg.Goals\nopen Norito.Release Norito.Release.SpanHeap Norito.Release.SpanTransfer\n']
    wrappers = []
    for k, name in enumerate(ORDER, 1):
        end = 'def bytesNative' if name == 'field' else '/-- A zero-length slice'
        declaration = between(source, 'theorem '+name+'Concrete', end)
        signature = declaration.split(' := by\n',1)[0].removeprefix('theorem '+name+'Concrete ')
        binders, conclusion = signature.split(' :\n    let compact :=',1)
        goals.append(f'def G{k} : Prop := ∀ {binders},\n    let compact :='+conclusion+'\n')
        body = theorem + between(source, 'theorem '+name+'Portable', 'theorem '+name+'Concrete') + declaration
        wrappers.append('import MakotoPkg.Goals\nnamespace Norito.Release.SpanTransfer\nopen SpanHeap\n'+body+
                        f'\nend Norito.Release.SpanTransfer\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G{k} := @Norito.Release.SpanTransfer.{name}Concrete\n')
    return basis, '\n'.join(goals)+'\nend MakotoPkg.Goals\n', wrappers


def build_base(base, tools, models, report, paths):
    base.mkdir()
    expected = report['compiled_modules']
    names = sorted(set(expected)-{'SpanTransfer'})
    for name in names:
        part = Path(*name.split('.'))
        obj = part.with_suffix('.olean')
        location = next(root for root in paths if (root/obj).is_file())
        src = (PIN if location == PIN/'.lake/build/lib/lean' else location)/part.with_suffix('.lean')
        checked_copy(src, base/part.with_suffix('.lean'), expected[name]['source_sha256'])
        checked_copy(location/obj, base/obj, expected[name]['object_sha256'])
    basis, goals, _ = models
    compile_lean(tools, base, [base], 'SpanConcreteBasis', basis)
    compile_lean(tools, base, [base], 'MakotoPkg.Goals', goals)
    ids = {name:sha((base/Path(*name.split('.')).with_suffix('.olean')).read_bytes())
           for name in ['SpanConcreteBasis','MakotoPkg.Goals']}
    files = {str(f.relative_to(base)):sha(f.read_bytes()) for f in base.rglob('*') if f.is_file()}
    return names+['SpanConcreteBasis','MakotoPkg.Goals'],ids,files


def identity(tools, models, artifact, image, compiled):
    basis,goals,_ = models
    common = dict(profile='norito-concrete-span/1', image_sha256=IMAGE, core_sha256=CORE, source_certificate=OFUDA,
                  imported_source_objects=CLOSURE, kernel=tools['kernel_identity'], definitions_sha256=sha(basis.encode()),
                  goals_sha256=sha(goals.encode()), generated_objects=compiled)
    base = digest('base', canonical(common))
    core = json.loads(artifact.read_bytes())
    ids, entries = bind(core), Image(image).core_entries(core)
    selected = []
    for i,name in enumerate(ORDER,1):
        full='encoder::write_'+name
        pc,code=entries[ids['encoder','write_'+name]]
        statement=goals.split(f'def G{i} : Prop := ',1)[1].split('\n\n',1)[0]
        selected.append(dict(name=full, pc=pc, bytes_sha256=sha(code), ordinal=i,
                             id=f'norito_span_{IMAGE}_{CORE}::pc{pc}#s1.assert.1',
                             digest=digest('goal', canonical([base,full,pc,statement]))))
    return base, selected


def intact(root, files):
    require({str(f.relative_to(root)):sha(f.read_bytes()) for f in root.rglob('*') if f.is_file()} == files,
            'private verifier base changed')


def substituted_modules(base_dir, expected, directory):
    changed = directory/'replaced'
    checked = directory/'checked'
    result = {}
    for ext,key in (('.lean','source_sha256'),('.olean','object_sha256')):
        replacement = (base_dir/('SpanHeap'+ext)).read_bytes()
        changed.write_bytes(replacement)
        try:
            checked_copy(changed, checked, expected['SpanWriter'][key])
        except ValueError as exc:
            require('unqualified module bytes' in str(exc), 'unrelated replaced module refusal')
        else:
            raise ValueError('accepted substituted callee'+ext)
        result[ext] = sha(replacement)
    # A proof supplier must not replace a module and then authorize it in a new manifest.
    altered = dict(expected, SpanWriter=expected['SpanHeap'])
    try:
        pinned_closure(altered)
    except ValueError as exc:
        require('different qualified source/object closure' in str(exc), 'unrelated manifest refusal')
    else:
        raise ValueError('accepted substituted callee manifest')
    return result


def read_object(path):
    with path.open('rb') as source:
        data = source.read(134_217_729)
    require(len(data) <= 134_217_728, 'A2 object exceeds the Saniwa byte limit')
    return data


def run(args, stage):
    report, inputs_dir, source, paths = inputs(args.receipt, args.public)
    models = project(source)
    tools, binary = toolchain()
    output = stage/'evidence'
    output.mkdir()
    if args.evidence is None:
        with tempfile.TemporaryDirectory(dir=stage, prefix='producer-') as tmp:
            directory=Path(tmp)
            base_dir=directory/'base'
            _,compiled,files=build_base(base_dir,tools,models,report,paths)
            base,goals=identity(tools,models,inputs_dir/'artifact',inputs_dir/'image',compiled)
            for goal,wrapper in zip(goals,models[2],strict=True):
                own=directory/str(goal['ordinal'])
                own.mkdir()
                compile_lean(tools,own,[base_dir,own],'Wrapper',wrapper)
                export(tools,base_dir,own/'Wrapper.olean',output/(str(goal['ordinal'])+'.a2.json'),base,goal)
            intact(base_dir,files)
    else:
        for i in (1,2):
            name=str(i)+'.a2.json'
            data=read_object(args.evidence/name)
            (output/name).write_bytes(data)
    # Construct a second private base after deleting the producer and independently regenerate every goal.
    report, inputs_dir, source, paths = inputs(args.receipt, args.public)
    models = project(source)
    evidence={}
    with tempfile.TemporaryDirectory(dir=stage, prefix='replay-') as tmp:
        directory=Path(tmp)
        base_dir=directory/'base'
        names,compiled,files=build_base(base_dir,tools,models,report,paths)
        base, goals=identity(tools,models,inputs_dir/'artifact',inputs_dir/'image',compiled)
        worker=prepare_worker(tools,directory/'workers')
        for goal in goals:
            file=output/(str(goal['ordinal'])+'.a2.json')
            counts=decode(binary,base,goal,file)
            require(counts['auxiliary_declarations']>0 and counts['expression_nodes']>0,'empty concrete proof')
            verdict=admit(tools,worker,base_dir,base,goals,goal['ordinal'],file,names,FORBIDDEN,label=goal['name'])
            require(verdict['verdict']=='accepted','concrete evidence was refused')
            evidence[goal['name']] = dict(goal,**counts,object_sha256=sha(file.read_bytes()),axioms=verdict['axioms'])
        # Keep the legitimate goal, base and canonical encoding, but offer Nat.zero as its proof.
        goal=goals[0]
        false_term = dict(base=base, decls=[], evidence=1, exprs=[['c',2,[]]], levels=[], names=[['a'],['s',0,'Nat'],['s',1,'zero']],
                          profile='saniwa/0.1', proof=0, goal={'id':goal['id'],'digest':goal['digest']})
        wrong_file=directory/'wrong-term.a2.json'
        wrong_file.write_bytes(canonical(false_term))
        decode(binary,base,goal,wrong_file)
        rejected=admit(tools,worker,base_dir,base,goals,goal['ordinal'],wrong_file,names,FORBIDDEN,label=goal['name'])
        require(rejected=={'verdict':'rejected','reason':'kernel refused declaration'},
                'incorrect proof was not rejected by the kernel')
        for label,modules,forbidden,diagnostic in (
            (goals[1]['name'],names,FORBIDDEN,'concrete label and ordinal differ'),
            (goal['name'],names[:-1],FORBIDDEN,'different concrete verifier imports'),
            (goal['name'],names,[*FORBIDDEN,'Norito.Release.SpanWriter.verified'],'producer theorem in replay base'),
        ):
            try:
                admit(tools,worker,base_dir,base,goals,1,output/'1.a2.json',modules,forbidden,label=label)
            except ValueError as exc:
                require(diagnostic in str(exc), 'unrelated concrete plan refusal')
            else:
                raise ValueError('accepted a different concrete replay plan')
        substitutions=substituted_modules(base_dir,report['compiled_modules'],directory)
        intact(base_dir,files)
        for goal in goals:
            other=output/(str(3-goal['ordinal'])+'.a2.json')
            refused=subprocess.run([binary,'decode',base,goal['id'],goal['digest'],other],capture_output=True,text=True)
            require(refused.returncode!=0 and 'W0103' in refused.stderr,'accepted a swapped concrete proof')
    return dict(profile='saniwa/0.1',base=base,image_sha256=IMAGE,core_sha256=CORE,source_certificate=OFUDA,
                concrete_receipt_sha256=sha(args.receipt.read_bytes()),source_object_closure_sha256=CLOSURE,
                kernel=tools['kernel_identity'],generated_objects=compiled,goals=evidence,
                checker='Saniwa.decode and Saniwa.replay in a private kernel environment with producer theorems absent',
                swapped_objects='W0103',wrong_term=rejected,substituted_module_bytes=substitutions,
                substituted_closure='rejected',plan_controls=['label/ordinal mismatch','missing allowed module','excluded theorem in base'],domain=report['domain'],output_scope=report['kernel_scope'],proof_directory=stage.name)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('receipt','public','out'):
        parser.add_argument(key,type=Path)
    parser.add_argument('--evidence',type=Path,help='directory with 1.a2.json and 2.a2.json')
    args=parser.parse_args()
    args.out=args.out.resolve()
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(dir=args.out,prefix='proofs-'))
    result=run(args,stage)
    write_json(stage/'span-concrete.json',result)
    write_json(args.out/'span-concrete.json',result)
    print('Saniwa admitted both concrete Norito caller and callee heap-effect theorems.')
