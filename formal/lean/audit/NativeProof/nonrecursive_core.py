"""Check the raw Core equations for every nonrecursive specification function in a signed release."""
import copy
import re
from graphlib import TopologicalSorter

from recursive_core import BOOL, INT, Core, expression_nodes, number, operands, slot, spec_name
from recursive_core_types import identifier, limits, split_type
from recursive_domains import run_module
from scoped_word import arguments, qualify_release, require


class Definition(Core):
    """Interpret nonrecursive Core, with separate data and proposition contexts for Bool."""

    def local(self, op, value, ty, env):
        table = self.params if op == 'Local' else env
        require(type(value) is int and value in table and table[value][0] == ty, 'unresolved or mistyped variable')
        return table[value][1]

    def field(self, payload, ty, env):
        owner, index = operands(payload, 2)
        field, actual = slot(self.types.fields(owner['ty']), index)
        require(actual == ty, 'wrong field type')
        return f"({self.data(owner, owner['ty'], env)}.{field})"

    def data(self, node, ty, env):
        require(node['ty'] == ty, 'wrong data operand type')
        if ty != BOOL:
            return self.expr(node, ty, env)
        require(isinstance(node['kind'], dict) and len(node['kind']) == 1, 'malformed Core data operand')
        op, p = next(iter(node['kind'].items()))
        if op in ('Local','Bound'):
            return self.local(op,p,ty,env)
        if op == 'Field':
            return self.field(p,ty,env)
        if op == 'Bool':
            require(type(p) is bool,'invalid Boolean literal')
            return 'true' if p else 'false'
        return f"(Makoto.toBool {self.expr(node,BOOL,env)})"

    def variant(self, ty, i):
        tag, ident = split_type(ty)
        require(tag == 'Enum', 'variant requires an enum type')
        decl, name = self.types.decl(tag,ident)
        return f"{name}.v_{identifier(slot(decl['variants'],i))}"

    def expr(self, node, want, env, path=(), rec=False):
        require(not rec and node['ty'] == want and isinstance(node['kind'],dict) and len(node['kind']) == 1,
                'invalid nonrecursive expression')
        self.types.lean(want)
        op, p = next(iter(node['kind'].items()))
        if op in ('Local','Bound','Field') and want == BOOL:
            return f"({self.data(node, BOOL, env)} = true)"
        if op == 'Call':
            i, xs = operands(p,2)
            callee = slot(self.table,i)
            require(i != self.index and want == callee['ret'], 'wrong nonrecursive callee')
            args = [self.data(x,slot(callee['locals'],k)['ty'],env) for x,k in zip(xs,callee['params'],strict=True)]
            return '('+' '.join(['MakotoPkg.'+spec_name(callee),*args])+')'
        if op == 'Not':
            require(want == BOOL,'expected proposition for negation')
            return f"(¬ {self.expr(p,BOOL,env)})"
        if op == 'Binary':
            operator,a,b=operands(p,3)
            if operator in ('Eq','Ne'):
                require(want == BOOL and a['ty'] == b['ty'], 'mismatched equality operands')
                t = a['ty']
                l,r = self.expr(a,t,env),self.expr(b,t,env)
                if t == BOOL:
                    eq = f'({l} ↔ {r})'
                    return eq if operator == 'Eq' else f'(¬ {eq})'
                return f"({l} {'=' if operator=='Eq' else '≠'} {r})"
            if operator in ('Implies', 'Iff'):
                require(want == BOOL,'expected logical result')
                return f"({self.expr(a,BOOL,env)} {'→' if operator=='Implies' else '↔'} {self.expr(b,BOOL,env)})"
        if op == 'Machine':
            operator,word,xs=operands(p,3)
            if operator in ('SubWrap','MulWrap','AddWrap') or word == 'Usize':
                require(want == {'Int':word} and word.startswith('U'), 'expected unsigned machine operand')
                bits=64 if word=='Usize' else int(word[1:])
                hi=limits(word)[1]
                if operator=='Cast':
                    x,=operands(xs,1)
                    return self.data(x,INT,env)
                a,b=operands(xs,2)
                a,b=self.data(a,want,env),self.data(b,want,env)
                if operator in ('SubWrap','MulWrap','AddWrap'):
                    sign={'SubWrap':'-','MulWrap':'*','AddWrap':'+'}[operator]
                    return f'(({a} {sign} {b}) % {number(hi+1)})'
                require(operator == 'BitAnd', 'unsupported usize machine operation')
                return f'(Makoto.band {bits} false {a} {b})'
        if op == 'Variant':
            owner, idx=operands(p,2)
            require(want=={'Enum':owner},'wrong variant owner')
            return self.variant(want,idx)
        if op == 'IntMax':
            require(want=={'Int':p},'wrong machine constant type')
            return number(limits(p)[1])
        if op == 'Struct':
            ident, vs = operands(p,2)
            require(want == {'Struct':ident},'wrong structure constructor')
            fields=[f'{f} := {self.data(x,t,env)}' for (f,t),x in zip(self.types.fields(want),vs,strict=True)]
            return '({ '+', '.join(fields)+' } : '+self.types.carrier(want)+')'
        if op in ('Forall','Exists'):
            bs,b=operands(p,2)
            require(want==BOOL,'wrong quantified result type')
            nested=env.copy()
            guards=[]
            for binder in bs:
                i = binder['id']
                name = f'v{i}'
                require(type(i) is int and i>=0 and i not in nested and binder['ty']==INT,'invalid integer binder')
                l,r=(self.data(n,INT,nested) for n in operands(binder['range'],2))
                guards.append((name,f'({l} ≤ {name} ∧ {name} < {r})'))
                nested[i]=(INT,name)
            value=self.expr(b,BOOL,nested)
            for name,guard in reversed(guards):
                value=(f'(∀ {name} : Int, {guard} → {value})' if op=='Forall' else f'(∃ {name} : Int, {guard} ∧ {value})')
            return value
        if op=='Match':
            target, arms=operands(p,2)
            ty = target['ty']
            tag, inner = split_type(ty)
            scrutinee = self.data(target, ty, env)
            alternatives=[]
            for arm in arms:
                pat = arm['pattern']
                nested = env.copy()
                if tag=='Enum' and isinstance(pat,dict) and set(pat)=={'Variant'}:
                    case=self.variant(ty,pat['Variant'])
                elif tag=='Option' and pat=='None':
                    case='none'
                else:
                    require(tag=='Option' and isinstance(pat,dict) and set(pat)=={'Some'},'unsupported match arm')
                    binder = pat['Some']
                    i = binder['id']
                    require(type(i) is int and i>=0 and i not in nested and binder['ty']==inner and binder['range'] is None,'invalid option binder')
                    case = f'some v{i}'
                    nested[i] = (inner, f'v{i}')
                alternatives.append(f"| {case} => {self.expr(arm['body'],want,nested)}")
            return '(match '+scrutinee+' with '+' '.join(alternatives)+')'
        return super().expr(node,want,env,path,False)


def equation(core,i):
    p = Definition(core, i)
    d = p.decl
    require(not d['recursive'] and not d['decreases'], 'expected a nonrecursive definition')
    params=' '.join(f'({n} : {p.types.carrier(t)})' for t,n in p.params.values())
    args=' '.join(n for _,n in p.params.values())
    source=p.expr(d['body'],d['ret'],{})
    prop_if = any(n['ty'] == BOOL and 'If' in n['kind'] for n in expression_nodes(d['body']))
    rules = ',propChoice' if prop_if else ''
    return f'''namespace {p.name.replace('.', '_')}
noncomputable def source {params} : {p.types.lean(d['ret'])} := by
  classical
  exact {source}
theorem equation {params} : MakotoPkg.{p.name} {args} = source {args} := by
  classical
  first | rfl | simp only [MakotoPkg.{p.name},source{rules}] <;> congr 1
end {p.name.replace('.', '_')}
'''


def recursive_dependencies(core):
    decls = core['spec_fns']
    edges = []
    for d in decls:
        calls=set()
        for part in ('requires','body','decreases'):
            for node in expression_nodes(d[part]):
                kind=node['kind']
                if isinstance(kind,dict) and 'Call' in kind:
                    i = kind['Call'][0]
                    slot(decls, i)
                    calls.add(i)
        edges.append(calls)
    # Non-self references must have an acyclic definition order. Recursion is
    # checked separately against its own domain, equation and rank.
    tuple(TopologicalSorter({i: targets - {i} for i, targets in enumerate(edges)}).static_order())
    roots={i for i,d in enumerate(decls) if d['recursive']}
    seen = set(roots)
    queue = list(roots)
    while queue:
        for i in edges[queue.pop()]-seen:
            seen.add(i)
            queue.append(i)
    return seen-roots


HEADER='''import SignedDefs
import Lean
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000
attribute [local instance 5] Classical.propDecidable
private theorem propChoice (c x y : Prop) [Decidable c] :
    (if c then x else y) = ((c → x) ∧ (¬ c → y)) := by
  by_cases hit : c <;> simp [hit]
'''


def generated(core,observed):
    ds = core['spec_fns']
    emitted = re.findall(r'^def (m_\w+\.sf_\w+)\b', observed['definitions'], re.M)
    require(len(emitted)==len(ds) and set(emitted)=={spec_name(d) for d in ds},'incomplete emitted specification table')
    raw = [i for i, d in enumerate(ds) if not d['recursive']]
    entries = []
    axioms = []
    for i in raw:
        entries.append(equation(core, i))
        axioms.append('`' + spec_name(ds[i]).replace('.', '_') + '.equation')
    scan='''open Lean in
run_cmd
  for name in ['''+', '.join(axioms)+'''] do
    for ax in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected assumption {ax} in {name}"
'''
    return HEADER+'\n'.join(entries)+scan,len(raw),len(recursive_dependencies(core))


def changed_body(core, name, kind, before, after):
    index, = [i for i, d in enumerate(core['spec_fns']) if spec_name(d) == name]
    table = core['spec_fns'].copy()
    table[index] = decl = copy.deepcopy(table[index])
    nodes = [n for n in expression_nodes(decl['body']) if n['kind'].get(kind) == before]
    if name == 'm_simdutf8.sf_second_ok':
        nodes = [n['kind']['Binary'][2] for n in expression_nodes(decl['body'])
                 if n['kind'].get('Binary', [None])[0] == 'Lt' and n['kind']['Binary'][2] in nodes]
    require(len(nodes) == 1, f'expected one editable {kind} in {name}')
    nodes[0]['kind'][kind] = after
    return Definition(dict(core, spec_fns=table), index)


def controls(core):
    lines = ['import NonrecursiveCore']
    for label, name, kind, old, new, args, check in [
        ('Boundary', 'm_simdutf8.sf_second_ok', 'Int', '160', '161', '224 160',
         'MakotoPkg.m_simdutf8.sf_second_ok 224 160 ∧ ¬ changed 224 160'),
        ('Algorithm', 'm_sha512.sf_width', 'Int', '48', '47', 'MakotoPkg.m_sha512.T_Algorithm.v_Sha384',
         'MakotoPkg.m_sha512.sf_width ARG = 48 ∧ changed ARG = 47'),
        ('Layout', 'm_payload.sf_stride_of', 'Int', '9', '8', 'MakotoPkg.m_payload.T_Layout.v_Fixed',
         'MakotoPkg.m_payload.sf_stride_of ARG = 9 ∧ changed ARG = 8'),
    ]:
        definition = changed_body(core, name, kind, old, new)
        decl = definition.decl
        params = ' '.join(f'({n} : {definition.types.carrier(t)})' for t, n in definition.params.values())
        value = definition.expr(decl['body'], decl['ret'], {})
        lines.extend([f'namespace {label}', f'noncomputable def changed {params} : {definition.types.lean(decl["ret"])} := by',
                      '  classical', '  exact '+value, 'theorem distinct : '+check.replace('ARG', args)+' := by',
                      f'  unfold MakotoPkg.{name} changed', '  decide +kernel',
                      f'end {label}'])
    return '\n'.join(lines)+'\n'


def check(core, observed, obligations, lean_bin, env, work):
    source, count, reached = generated(core, observed)
    run_module(lean_bin, env, work, 'NonrecursiveCore', source)
    run_module(lean_bin, env, work, 'NonrecursiveChanges', controls(core))
    print(f'Checked {count} nonrecursive equations, including all {reached} nonrecursive dependencies '
          f'of recursive functions. Three changed return values were distinguished on the {obligations}-obligation release.')


if __name__ == '__main__':
    qualify_release(arguments(__doc__), check)
