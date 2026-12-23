"""Recognize source slices represented by GroundValues and GroundTerms."""
from evidence_decoder import item, require
from runtime_arithmetic import block


def sequences(source):
    fn = item(source, "builtin")
    start = fn.index('("Makoto.Seq.len"')
    end = fn.index('("Int.tdiv"')
    require(fn[start:end], '''
      ("Makoto.Seq.len",[V::Repeat(_,n,_)])=>V::Int(i128::from(*n)),
      ("Makoto.Seq.len",[V::Sparse(s)])=>V::Int(i128::from(s.len())),
      ("Makoto.Seq.get",[V::Sparse(s),V::Int(i)])=>V::Int(s.get(*i)),
      ("Makoto.Seq.update",[V::Repeat(Carrier::Int,n,v),V::Int(i),V::Int(x)])=>{
        Sparse::new(*n,v.number()?).update(*i,*x)?}
      ("Makoto.Seq.update",[V::Sparse(s),V::Int(i),V::Int(x)])=>{
        self.fuel=self.fuel.checked_sub(s.changes())?;s.clone().update(*i,*x)?}
      ("Makoto.Seq.subrange",[V::Sparse(s),V::Int(a),V::Int(b)])=>{
        self.fuel=self.fuel.checked_sub(s.changes())?;s.subrange(*a,*b)}
      ("Makoto.Seq.get",[V::Repeat(c,n,v),V::Int(i)])=>{
        if(0..i128::from(*n)).contains(i){(**v).clone()}else{self.default(c,0,&mut{MAX_SIZE})?}}
      ("Makoto.Seq.subrange",[V::Repeat(_,n,v),V::Int(a),V::Int(b)])=>{
        let lo=(*a).clamp(0,i128::from(*n));let hi=(*b).clamp(lo,i128::from(*n));repeat((hi-lo)as u32,v)?}
      ("Makoto.Seq.len",[V::List(_,xs)])=>V::Int(xs.len()as i128),
      ("Makoto.Seq.get",[V::List(c,xs),V::Int(i)])=>{
        match usize::try_from(*i).ok().and_then(|at|xs.get(at)){
          Some(v)=>v.clone(),None=>self.default(c,0,&mut{MAX_SIZE})?,}}
      ("Makoto.Seq.update",[V::List(c,xs),V::Int(i),v]) if v.carrier().as_ref()==Some(c)=>{
        match usize::try_from(*i).ok().filter(|at|*at<xs.len()){
          None=>args[0].clone(),Some(at)=>{let mut xs=xs.to_vec();xs[at]=v.clone();V::List(c.clone(),xs.into())}}}
      ("Makoto.Seq.subrange",[V::List(c,xs),V::Int(a),V::Int(b)])=>{
        let lo=(*a).clamp(0,xs.len()as i128)as usize;
        let hi=(*b).clamp(lo as i128,xs.len()as i128)as usize;
        V::List(c.clone(),Arc::from(&xs[lo..hi]))}
      ("Makoto.Seq.push",[V::List(c,xs),v]) if xs.len()+1<MAX_SIZE&&v.carrier().as_ref()==Some(c)=>{
        let mut xs=xs.to_vec();xs.push(v.clone());V::List(c.clone(),xs.into())}
      ("Makoto.Seq.concat",[V::List(c,xs),V::List(t,ys)]) if c==t&&xs.len()+ys.len()<MAX_SIZE=>{
        let mut xs=xs.to_vec();xs.extend(ys.iter().cloned());V::List(c.clone(),xs.into())}
      ("List.replicate",[V::Nat(n),v])=>repeat(*n,v)?,
    ''')


def bounded(source, footprint):
    fn = item(source,"quantified")
    require(fn[fn.index("let (guard, tail)"):fn.index("// Forall")],'''
        let(guard,tail)=match body{
          Term::Infix(Op::Imp,g,p)if all=>(g,p),Term::Infix(Op::And,g,p)if !all=>(g,p),
          Term::Ite(g,p,e)|Term::Dite(_,g,p,e)|Term::CIte(Carrier::Prop,g,p,e)|Term::CDite(Carrier::Prop,_,g,p,e)
            if matches!((all,e.as_ref()),(true,Term::True)|(false,Term::False))=>{(g,p)}
          _=>return None,};if env.contains_key(&id){return None;}
    ''')
    require(fn[fn.index("if *c != Carrier::Int"):],'''
        if *c!=Carrier::Int{return None;}
        let(lo,hi,p)=match(guard.as_ref(),tail.as_ref()){
          (Term::Infix(Op::And,a,b),p)=>(a.as_ref(),b.as_ref(),p),
          (a,Term::Infix(Op::Imp,b,p))if all&&matches!(body,Term::Infix(Op::Imp,..))=>{(a,b.as_ref(),p.as_ref())}
          _=>return None,};
        let(Term::Infix(Op::Le,lo,x),Term::Infix(Op::Lt,y,hi))=(lo,hi)else{return None;};
        if x.as_ref()!=&Term::Var(id)||y.as_ref()!=&Term::Var(id){return None;}
        let lo=self.eval(lo,env,d)?.number()?;let hi=self.eval(hi,env,d)?.number()?;
        if hi>lo&&lo.abs_diff(hi)>MAX_SIZE as u128{return None;}
        for i in lo..hi{if self.scoped(env,id,V::Int(i),p,d)?.truth()?!=all{return Some(V::Prop(!all));}}
        Some(V::Prop(all))}
    ''')
    require(item(footprint,"element_range"),'''
      pub fn element_range(t:&Term)->Option<(&Term,i128,i128)>{
        let(list,None,lo,hi)=element_guard(t)?else{return None;};Some((list,lo,hi))}
    ''')
    require(item(footprint,"element_guard"),'''
      pub(crate) fn element_guard(t:&Term)->Option<(&Term,Option<i128>,i128,i128)>{
        let Term::Forall(i,Carrier::Int,body)=t else{return None;};
        let(nonnegative,rest)=bin(body,Op::Imp)?;let(bound,body)=bin(rest,Op::Imp)?;
        let(zero,j)=bin(nonnegative,Op::Le)?;
        if integer(zero)!=Some(0)||*j!=Term::Var(i.id){return None;}
        let(k,n)=bin(bound,Op::Lt)?;
        let(lower,upper)=bin(body,Op::And)?;let(lo,first)=bin(lower,Op::Le)?;
        let(second,hi)=bin(upper,Op::Le)?;
        let[subject,index]=args(first,"Makoto.Seq.get")?else{return None;};
        if k!=j||first!=second||index!=j{return None;}
        let bound=match args(n,"Makoto.Seq.len"){
          Some([list])if list==subject=>None,_=>Some(integer(n)?),};
        Some((subject,bound,integer(lo)?,integer(hi)?))}
    ''')
    run = item(source,"eval")
    range_arm=block(run,"Term::Forall(b, c, body) => {")
    require(range_arm,'''
      Term::Forall(b,c,body)=>{
      if let Some((list,bound,lo,hi))=crate::footprint::element_guard(term){
        let mut root=list;while let Term::Proj(base,_)=root{root=base;}
        if matches!(root,Term::Var(id)if *id!=b.id)&&!env.contains_key(&b.id){
        let covers=|len:usize|bound.is_none()||bound==Some(len as i128);
        match self.eval(list,env,n){
        Some(V::List(Carrier::Int,vs))if covers(vs.len())=>{self.fuel=self.fuel.checked_sub(vs.len())?;
          let mut within=true;for v in vs.iter(){within&=(lo..=hi).contains(&v.number()?);
            if !within{break;}}return Some(V::Prop(within));}
        Some(V::Repeat(Carrier::Int,len,item))if covers(len as usize)=>{
          return Some(V::Prop(len==0||(lo..=hi).contains(&item.number()?),));}
        Some(V::Sparse(s))if covers(s.len()as usize)=>{
          self.fuel=self.fuel.checked_sub(1+s.changes())?;return Some(V::Prop(s.within(lo,hi)));}
        _=>{}}}}return self.quantified(true,b.id,c,body,env,n);}
    ''')


def scalar_terms(source):
    fn=item(source,"eval")
    require(fn[fn.index("Term::Int(x)"):fn.index("Term::ListLit")],'''
        Term::Int(x)=>V::Int(i128::try_from(x).ok()?),Term::Nat(x)=>V::Nat(u32::try_from(x).ok()?),
        Term::True=>V::Prop(true),Term::False=>V::Prop(false),Term::BTrue=>V::Bool(true),
        Term::BFalse=>V::Bool(false),Term::Unit=>V::Unit,
    ''')
    require(fn[fn.index("Term::Not(x)"):fn.index("Term::SpecFn { module, name }")],'''
        Term::Not(x)=>V::Prop(!self.eval(x,env,n)?.truth()?),Term::Neg(x)=>V::Int(self.eval(x,env,n)?.number()?.checked_neg()?),
        Term::BNot(x)=>{let V::Bool(b)=self.eval(x,env,n)?else{return None;};V::Bool(!b)}
        Term::Let(b,c,r,body)=>{let v=self.eval(r,env,n)?;if v.carrier().as_ref()!=Some(c){return None;}
          return self.scoped(env,b.id,v,body,n);}
        Term::Ite(c,a,b)|Term::Dite(_,c,a,b)|Term::CIte(_,c,a,b)|Term::CDite(_,_,c,a,b)=>{
          let test=self.eval(c,env,n)?.truth()?; let v=self.eval(if test{a}else{b},env,n)?;
          if let Term::CIte(ty,..)|Term::CDite(ty,..)=term{if v.carrier().as_ref()!=Some(ty){return None;}}
          v}
        Term::Infix(op,a,b)=>{let a=self.eval(a,env,n)?;match(&a,op){
          (V::Prop(false),Op::And)=>return Some(V::Prop(false)),
          (V::Prop(false),Op::Imp)|(V::Prop(true),Op::Or)=>{return Some(V::Prop(true))}
          _=>{}}binary(*op,&a,&self.eval(b,env,n)?)?}
    ''')
    require(item(source,"scoped"),'''
        fn scoped(&mut self,env:&mut Env,id:Bid,v:V,term:&Term,d:usize)->Option<V>{
          if env.contains_key(&id){return None;}env.insert(id,v);let result=self.eval(term,env,d);
          env.remove(&id);result}
    ''')


def codec_admission(options):
    require(block(options,"pub(super) fn codec_fact(&mut self, f: &Term, args: &[Term], ev: &mut Eval, depth: usize) {"),'''
    pub(super) fn codec_fact(&mut self,f:&Term,args:&[Term],ev:&mut Eval,depth:usize){
      let Term::SpecFn{module,name}=f else{return;};
      if !matches!(args.len(),3|5){return;}
      let Some(defs)=self.schemas else{return;};
      let radix=*self.codecs.entry((module.clone(),name.clone(),args.len())).or_insert_with(||{
        if args.len()==3{defs.radix_codec_radix(module,name)}else{let(m,n)=defs.prefix_codec(module,name)?;
        defs.radix_codec_radix(&m,&n)}});
      let Some(radix)=radix else{return;};
      let Some(V::Int(at))=self.read(&args[1],ev,depth+1)else{return;};
      let compact=if args.len()==3{true}else if let Some(V::Bool(b))=self.read(&args[3],ev,depth+1){b}else{return;};
      if at<0{return;}
      let length=self.read(&crate::term::seq_len(args[0].clone()),ev,depth+1).and_then(|v|v.number());
      if compact{if let Some(mut v)=self.read(&args[args.len()-1],ev,depth+1).and_then(|v|v.number()){
        if v<0{self.conflict=true;return;}
        for j in 0..128{let Some(i)=at.checked_add(j)else{return};
          if length.is_some_and(|n|i>=n){self.conflict=true;return;}
          let byte=if v<radix{v}else{let Some(marked)=radix.checked_add(v%radix)else{return;};marked};
          let cell=crate::term::seq_get(args[0].clone(),int(i));
          self.value_at(&cell,V::Int(byte),ev,depth+1);
          self.conflict|=self.read(&cell,ev,depth+1).is_some_and(|x|x!=V::Int(byte));
          if self.conflict||v<radix{break;}v/=radix;}}}
      let(mut value,mut scale)=(0i128,1i128);
      for n in 0..16{let Some(i)=at.checked_add(n)else{return;};
        if compact&&length.is_some_and(|n|i>=n){self.conflict=true;return;}
        let Some(V::Int(byte))=self.read(&crate::term::seq_get(args[0].clone(),int(i)),ev,depth+1,)
          else{return;};
        if byte<0||(compact&&(byte/radix>=2||(n>0&&byte==0))){if compact{self.conflict=true;}return;}
        let digit=if compact{byte%radix}else{byte};
        let Some(next)=scale.checked_mul(digit).and_then(|v|value.checked_add(v))else{return;};
        value=next;
        if(compact&&byte<radix)||(!compact&&n==7){
          let Some(end)=i.checked_add(1)else{return;};
          let mut candidate=args.to_vec();let vi=candidate.len()-1;candidate[vi]=int(value);
          if candidate.len()==5{candidate[2]=int(end);}
          if self.read(&crate::term::app(f.clone(),candidate),ev,depth+1)==Some(V::Prop(true)){
            self.value_at(&args[vi],V::Int(value),ev,depth+1);
            if args.len()==5{self.value_at(&args[2],V::Int(end),ev,depth+1);}}
          return;}
        let Some(next)=scale.checked_mul(if compact{radix}else{256})else{return;};scale=next;
      }}
    ''')


def selectors(native, access):
    for selector, method, reason in [
            ("ConcreteEncodings","evaluate_encodings","no concrete encoding evidence"),
            ("Grounded","evaluate_context","no concrete values in the context")]:
        require(block(native, f"Translation::{selector} => {{"),f'''
            Translation::{selector}=>{{let mut reduced=goal.clone();
            if !definitions.{method}(&mut reduced){{return Err("{reason}".into());}}
            if reduced.claim==ukehi::term::Term::True{{return Ok((vec![vec![vec![-1]]],None));}}
            matrices(Translation::Focused,definitions,&reduced)}}''')
    require(block(native,"Translation::Computed => {"),'''
        Translation::Computed=>{let mut reduced=goal.clone();definitions.compute(&mut reduced);
        if reduced.claim==ukehi::term::Term::True{reduced.hyps.clear();return lower::lower_with_notes(&reduced);}
        matrices(Translation::Focused,definitions,&reduced)}''')
    require(item(access,"evaluate_context"),'''pub fn evaluate_context(&self,goal:&mut Goal)->bool{
        self.ground.evaluate_context(goal,&self.datatypes)}''')
    require(item(access,"evaluate_encodings"),'''pub fn evaluate_encodings(&self,goal:&mut Goal)->bool{
        crate::ground::context::reduce_encodings(self,&self.ground,goal,&self.datatypes)}''')
    # The exact fold sees a goal only before the bounded evaluator, which
    # still checks the propositions around the folded subterms.
    require(block(access,"pub fn compute(&self, goal: &mut Goal) {"),'''pub fn compute(&self,goal:&mut Goal){
        self.big_examples.fold(goal);self.ground.reduce(goal,&self.datatypes);}''')
    if access.count("big_examples")!=3 or access.count("big_examples: crate::ground::BigExamples::from_program(p)?,")!=1:
        raise ValueError("unrecognized selection of arbitrary-precision examples")
