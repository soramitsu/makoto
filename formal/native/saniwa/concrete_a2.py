"""Export and check canonical A2 terms in a concrete verifier's authenticated private base."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from macho import require
from norito import ROOT

HERE = Path(__file__).resolve().parent


def toolchain():
    cargo = ['cargo', 'run', '--locked', '--release', '-q', '-p', 'saniwa', '--example', 'norito_span_evidence', '--']
    tools = json.loads(subprocess.check_output([*cargo, 'tools'], cwd=ROOT))
    metadata = json.loads(subprocess.check_output(['cargo', 'metadata', '--no-deps', '--format-version', '1'], cwd=ROOT))
    decoder = Path(metadata['target_directory'])/'release/examples/norito_span_evidence'
    tools['decoder'] = str(decoder)
    return tools, decoder


def compile_lean(tools, root, search, name, source):
    path = root/(name.replace('.', '/')+'.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)
    command = [tools['lean'], '-j1', '-R', str(root), '-o', str(path.with_suffix('.olean')), str(path)]
    proc = subprocess.run(command, cwd=root, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,search))),
                          capture_output=True, text=True)
    require(proc.returncode == 0, 'Lean refused '+name+': '+(proc.stdout+proc.stderr)[-3500:])


def prepare_worker(tools, directory):
    directory.mkdir(parents=True, exist_ok=True)
    src = ROOT/'formal/saniwa/Saniwa'
    for module in ('Screen', 'Wire', 'Admission'):
        compile_lean(tools, directory, [directory], 'Saniwa.'+module, (src/(module+'.lean')).read_text())
    worker = directory/'ConcreteAdmission.lean'
    worker.write_bytes((HERE/'ConcreteAdmission.lean').read_bytes())
    return worker


def export(tools, base_dir, wrapper_olean, output, base_id, goal):
    with tempfile.TemporaryDirectory(prefix='unpopulated-saniwa-support-') as empty:
        subprocess.run([tools['exporter'], tools['kernel'], empty, base_dir, wrapper_olean, output,
                        base_id, goal['id'], goal['digest'], str(goal['ordinal'])], check=True)


def decode(decoder, base_id, goal, evidence):
    output = subprocess.check_output([decoder, 'decode', base_id, goal['id'], goal['digest'], evidence], text=True)
    return json.loads(output)


def admit(tools, worker, base_dir, base_id, goals, ordinal, evidence, modules, forbidden, *, label):
    """The caller authenticates files, definitions and full propositions and owns the ordered goal inventory."""
    require(bool(forbidden) and 0 < ordinal <= len(goals), 'missing endpoint exclusions or invalid ordinal')
    require([g['ordinal'] for g in goals] == list(range(1,len(goals)+1)) and
            len({g['id'] for g in goals}) == len(goals) == len({g['name'] for g in goals}), 'invalid ordered goal plan')
    require(goals[ordinal-1]['name'] == label, 'concrete label and ordinal differ')
    require(len(modules) == len(set(modules)), 'duplicate module in concrete verifier plan')
    selected = goals[ordinal-1]
    # Both the Rust byte-level admission and the Lean decoder must see the very same bytes.
    # No file controlled by the supplier is reopened after the bounded private copy.
    with tempfile.TemporaryDirectory(dir=worker.parent, prefix='admission-') as tmp:
        directory = Path(tmp)
        with Path(evidence).open('rb') as src:
            data = src.read(134_217_729)
        require(len(data) <= 134_217_728,'A2 object exceeds byte limit')
        private = directory/'evidence.a2.json'
        private.write_bytes(data)
        decode(tools['decoder'], base_id, selected, private)
        plan = directory/'plan.json'
        plan.write_text(json.dumps(dict(base=base_id, goals=goals, modules=sorted(modules), forbidden=sorted(forbidden))))
        command = [tools['lean'], '--run', worker, tools['kernel'], base_dir, plan, label, str(ordinal), private]
        proc = subprocess.run(command, cwd=worker.parent, env=dict(os.environ,LEAN_PATH=str(worker.parent)),
                              capture_output=True, text=True)
        try:
            verdict = json.loads(proc.stdout)
        except ValueError as exc:
            raise ValueError('Saniwa concrete replay failed: '+(proc.stdout+proc.stderr)[-3500:]) from exc
        require(proc.returncode == (0 if verdict['verdict']=='accepted' else 1), 'inconsistent Saniwa replay exit status')
        return verdict
