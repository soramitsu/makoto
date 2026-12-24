"""Replay cooperative observer against the one-file interpreter repair."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
repo,src,packet = [Path(x).resolve() for x in sys.argv[1:]]
sys.path.insert(0,str(repo/'formal/lean/audit/S1'))
import cooperative_tasks as c

files, prior, snapshot = c.inputs(packet)
report = (packet/'report.json').read_bytes()
c.require(c.digest(report)==c.PIN,'archive mismatch')
manifest = c.json.loads(report)
c.require(c.hashes(prior)==manifest['production'] and c.hashes(files)==manifest['sources'],'prior source')
fixed = {name:(src/name).read_bytes() for name in prior}
changes = [k for k in prior if prior[k]!=fixed[k]]
key = 'crates/makoto-interp/src/exec.rs'
c.require(changes==[key] and c.digest(fixed[key])=='e6aec21976ab4f86d6f1aa51eb85985c2856815228e45d50148e5a596e0193a5','repair')
print('Prior packet', c.PIN)
print('Only changed input',key,c.digest(prior[key]),'->',c.digest(fixed[key]))
with TemporaryDirectory(prefix='post-repair-') as work:
    rust,program = c.observe(Path(work)/'rust',files,fixed)
expected=(packet/'lean.txt').read_bytes()
c.require(c.digest(program)==manifest['files']['tasks.json'],'different program')
c.require(c.digest(expected)==manifest['files']['lean.txt'],'different Lean records')
c.require(c.digest(rust)==manifest['files']['rust.txt'],'different Rust records')
counts=c.verify(rust,expected)
c.require(counts==manifest['counts'],'different counts')
print('Core',len(program),c.digest(program))
print('Rust',len(rust),c.digest(rust))
print('Lean',len(expected),c.digest(expected))
print('Matched',sum(counts.values()),counts)
