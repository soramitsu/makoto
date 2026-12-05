//! A schema-driven two-pass reader. The first pass consumes the entire byte slice and
//! checks all encoded sizes without allocating the tables, their rows, or their strings.
//! JSON nesting is fixed by the schema. No parser recursion depends on hostile input.

use super::*;
use makoto_base::from_canonical;

pub(super) fn decode(bytes: &[u8], limits: Limits) -> Result<Evidence> {
    decode_for(bytes, limits, None)
}

pub(super) fn decode_for(
    bytes: &[u8],
    limits: Limits,
    selected: Option<(Digest, &str, Digest)>,
) -> Result<Evidence> {
    if bytes.len() > limits.bytes {
        return Err(error(LIMIT, "evidence exceeds the byte limit"));
    }
    let text = std::str::from_utf8(bytes).map_err(|_| error(FORMAT, "evidence must be UTF-8"))?;
    Reader {
        text,
        at: 0,
        collect: false,
        limits,
    }
    .object()?;
    let evidence = Reader {
        text,
        at: 0,
        collect: true,
        limits,
    }
    .object()?;
    if let Some((base, id, goal)) = selected {
        evidence.bind(base, id, goal)?;
    }
    structure::validate(&evidence, limits)?;
    Ok(evidence)
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
    collect: bool,
    limits: Limits,
}

impl Reader<'_> {
    fn eat(&mut self, token: &[u8]) -> bool {
        if self.text.as_bytes()[self.at..].starts_with(token) {
            self.at += token.len();
            true
        } else {
            false
        }
    }

    fn require(&mut self, token: &[u8]) -> Result<()> {
        if self.eat(token) {
            Ok(())
        } else {
            Err(error(
                FORMAT,
                "unexpected token or noncanonical evidence encoding",
            ))
        }
    }

    fn object(&mut self) -> Result<Evidence> {
        self.require(br#"{"base":"#)?;
        let base = self.digest()?;
        self.require(br#","decls":"#)?;
        let decls = self.table(self.limits.decls, Self::decl)?;
        self.require(br#","evidence":"#)?;
        if self.uint()? != 1 {
            return Err(error(FORMAT, "evidence version not supported in 0.1"));
        }
        self.require(br#","exprs":"#)?;
        // Height and binder depth require random access to a small bottom-up
        // summary, but no expression table, strings or universes. Check them
        // in preflight before materializing any kernel-term records.
        let mut dimensions = Vec::new();
        let exprs = self.table(self.limits.exprs, |r| {
            let expr = r.expr()?;
            if !r.collect {
                let d = structure::Dimensions::of(
                    &expr,
                    // A missing child cannot contribute a known path length. Its
                    // invalid reference is reported in the structure pass after binding.
                    |i| Some(dimensions.get(i as usize).copied().unwrap_or_default()),
                    r.limits,
                )?;
                dimensions.push(d);
            }
            Ok(expr)
        })?;
        self.require(br#","goal":{"digest":"#)?;
        let goal_digest = self.digest()?;
        self.require(br#","id":"#)?;
        let id = self.string(self.limits.bytes)?;
        self.require(br#"},"levels":"#)?;
        let levels = self.table(self.limits.levels, Self::level)?;
        self.require(br#","names":"#)?;
        let names = self.table(self.limits.names, Self::name)?;
        self.require(br#","profile":"#)?;
        if !self.eat(br#""saniwa/0.1""#) {
            return Err(error(FORMAT, "replay profile not supported in 0.1"));
        }
        self.require(br#","proof":"#)?;
        let proof = self.u32()?;
        self.require(b"}")?;
        if self.at != self.text.len() {
            return Err(error(FORMAT, "trailing bytes after evidence"));
        }
        Ok(Evidence {
            base,
            goal: EvidenceGoal {
                id,
                digest: goal_digest,
            },
            names,
            levels,
            exprs,
            decls,
            proof,
        })
    }

    fn digest(&mut self) -> Result<Digest> {
        self.require(b"\"")?;
        let s = self
            .text
            .get(self.at..self.at + 71)
            .ok_or_else(|| error(FORMAT, "invalid digest"))?;
        let digest = s.parse().map_err(|_| error(FORMAT, "invalid digest"))?;
        self.at += 71;
        self.require(b"\"")?;
        Ok(digest)
    }

    fn table<T>(
        &mut self,
        limit: usize,
        mut entry: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        self.require(b"[")?;
        let mut out = Vec::new();
        if self.eat(b"]") {
            return Ok(out);
        }
        let mut count = 0;
        loop {
            count += 1;
            if count > limit {
                return Err(error(
                    LIMIT,
                    "table or universe list exceeds the profile limit",
                ));
            }
            let row = entry(self)?;
            if self.collect {
                out.push(row);
            }
            if self.eat(b"]") {
                return Ok(out);
            }
            self.require(b",")?;
        }
    }

    // Match a nonnegative canonical signed-64 JSON integer. The first stray byte
    // (including an extra digit after a leading zero) is rejected by the enclosing rule.
    fn uint(&mut self) -> Result<u64> {
        if self.eat(b"0") {
            return Ok(0);
        }
        let start = self.at;
        while self
            .text
            .as_bytes()
            .get(self.at)
            .is_some_and(u8::is_ascii_digit)
        {
            self.at += 1;
        }
        let value: i64 = self.text[start..self.at]
            .parse()
            .map_err(|_| error(FORMAT, "expected a nonnegative canonical JSON integer"))?;
        Ok(value as u64)
    }

    fn u32(&mut self) -> Result<u32> {
        u32::try_from(self.uint()?).map_err(|_| error(FORMAT, "index or UInt32 is out of range"))
    }

    fn next_index(&mut self) -> Result<u32> {
        self.require(b",")?;
        self.u32()
    }

    fn tag(&mut self) -> Result<u8> {
        self.require(b"[\"")?;
        let tag = self
            .text
            .as_bytes()
            .get(self.at)
            .copied()
            .ok_or_else(|| error(FORMAT, "missing tag"))?;
        self.at += 1;
        self.require(b"\"")?;
        Ok(tag)
    }

    /// Count decoded UTF-8 bytes without unescaping into an allocation. For canonical
    /// strings, all escapes represent single ASCII bytes (05 §6.1).
    fn string(&mut self, limit: usize) -> Result<String> {
        let start = self.at;
        self.require(b"\"")?;
        let bytes = self.text.as_bytes();
        let mut len = 0usize;
        let mut escaped = false;
        loop {
            let b = bytes
                .get(self.at)
                .copied()
                .ok_or_else(|| error(FORMAT, "unterminated string"))?;
            self.at += 1;
            match b {
                b'"' => break,
                b'\\' => {
                    escaped = true;
                    let esc = bytes
                        .get(self.at)
                        .ok_or_else(|| error(FORMAT, "unterminated escape"))?;
                    self.at += 1;
                    match esc {
                        b'b' | b'f' | b'n' | b'r' | b't' | b'"' | b'\\' => (),
                        b'u' => {
                            self.require(b"00")?;
                            let pair = bytes
                                .get(self.at..self.at + 2)
                                .ok_or_else(|| error(FORMAT, "incomplete Unicode escape"))?;
                            let low = match pair[1] {
                                b'0'..=b'9' => pair[1] - b'0',
                                b'a'..=b'f' => pair[1] - b'a' + 10,
                                _ => return Err(error(FORMAT, "noncanonical Unicode escape")),
                            };
                            if pair[0] > b'1'
                                || pair[0] < b'0'
                                || (pair[0] == b'0' && matches!(low, 8 | 9 | 10 | 12 | 13))
                            {
                                return Err(error(FORMAT, "noncanonical Unicode escape"));
                            }
                            self.at += 2;
                        }
                        _ => return Err(error(FORMAT, "noncanonical escape")),
                    }
                }
                0..=0x1f => return Err(error(FORMAT, "unescaped control character")),
                _ => (),
            }
            len += 1;
            if len > limit {
                return Err(error(LIMIT, "evidence string exceeds its byte limit"));
            }
        }
        if !self.collect {
            return Ok(String::new());
        }
        if !escaped {
            return Ok(self.text[start + 1..self.at - 1].to_owned());
        }
        // The wire scanner above bounds allocation; defer unescaping to Makoto canon.
        match from_canonical(&self.text[start..self.at]) {
            Ok(Value::String(s)) => Ok(s),
            _ => Err(error(FORMAT, "invalid canonical string")),
        }
    }

    fn name(&mut self) -> Result<Name> {
        let n = match self.tag()? {
            b'a' => Name::Anonymous,
            b's' => {
                let n = self.next_index()?;
                self.require(b",")?;
                Name::Str(n, self.string(self.limits.component)?)
            }
            b'n' => Name::Num(self.next_index()?, self.next_index()?),
            _ => return Err(error(FORMAT, "unknown name constructor")),
        };
        self.require(b"]")?;
        Ok(n)
    }

    fn level(&mut self) -> Result<Level> {
        let l = match self.tag()? {
            b'z' => Level::Zero,
            b's' => Level::Succ(self.next_index()?),
            b'm' => Level::Max(self.next_index()?, self.next_index()?),
            b'i' => Level::IMax(self.next_index()?, self.next_index()?),
            b'p' => Level::Param(self.next_index()?),
            _ => return Err(error(FORMAT, "unknown universe constructor")),
        };
        self.require(b"]")?;
        Ok(l)
    }

    fn expr(&mut self) -> Result<Expr> {
        let tag = self.tag()?;
        self.require(b",")?;
        let expr = match tag {
            b'b' => Expr::BVar(self.uint()?),
            b'u' => Expr::Sort(self.u32()?),
            b'c' | b'x' => {
                let n = self.u32()?;
                self.require(b",")?;
                let levels = self.table(self.limits.universes, Self::u32)?;
                if tag == b'c' {
                    Expr::Const(n, levels)
                } else {
                    Expr::Aux(n, levels)
                }
            }
            b'a' => Expr::App(self.u32()?, self.next_index()?),
            b'l' => Expr::Lambda(self.u32()?, self.next_index()?, self.next_index()?),
            b'p' => Expr::Forall(self.u32()?, self.next_index()?, self.next_index()?),
            b'z' => Expr::Let(
                self.u32()?,
                self.next_index()?,
                self.next_index()?,
                self.next_index()?,
            ),
            b'n' => {
                let digits = self.string(self.limits.digits)?;
                if self.collect {
                    check_natural(&digits)?;
                }
                Expr::Nat(digits)
            }
            b't' => Expr::Str(self.string(self.limits.string)?),
            b'j' => {
                let name = self.u32()?;
                self.require(b",")?;
                Expr::Proj(name, self.uint()?, self.next_index()?)
            }
            _ => return Err(error(FORMAT, "unknown expression constructor")),
        };
        self.require(b"]")?;
        Ok(expr)
    }

    fn decl(&mut self) -> Result<Decl> {
        self.require(b"{")?;
        let hint = if self.eat(br#""hint":"#) {
            let hint = match self.tag()? {
                b'a' => Hint::Abbrev,
                b'o' => Hint::Opaque,
                b'r' => Hint::Regular(self.next_index()?),
                _ => return Err(error(FORMAT, "unknown reducibility hint")),
            };
            self.require(br#"],"k":"def""#)?;
            Some(hint)
        } else {
            if !self.eat(br#""k":"thm""#) {
                return Err(error(
                    FORMAT,
                    "declaration kind or members not supported in 0.1",
                ));
            }
            None
        };
        self.require(br#","lp":"#)?;
        let lp = self.table(self.limits.universes, Self::u32)?;
        self.require(br#","ty":"#)?;
        let ty = self.u32()?;
        self.require(br#","val":"#)?;
        let val = self.u32()?;
        self.require(b"}")?;
        Ok(Decl { lp, ty, val, hint })
    }
}
