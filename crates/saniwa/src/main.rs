//! Standalone replay. Only a verifier-generated base may authorize imports.
use makoto_base::{to_canonical, Diagnostic, Span};
use saniwa::{check_bytes, Base, Verdict};
use std::path::Path;

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let result = (|| -> Result<Verdict, Diagnostic> {
        let fail = |msg| Diagnostic::error("W0009", Span::DUMMY, msg);
        let [cmd, dir, goal, input] = args.as_slice() else {
            return Err(fail(
                "usage: saniwa check <base-dir> <goal-id> <evidence-file>",
            ));
        };
        if cmd != "check" {
            return Err(fail("expected check subcommand"));
        }
        let goal = goal
            .to_str()
            .ok_or_else(|| fail("expected UTF-8 goal ID"))?;
        let bytes = saniwa::evidence_bytes(Path::new(input))?;
        let base = Base::open(Path::new(dir)).map_err(|ds| {
            ds.into_vec()
                .into_iter()
                .next()
                .unwrap_or_else(|| fail("could not open base"))
        })?;
        Ok(check_bytes(&base, goal, &bytes))
    })();
    let verdict = result.unwrap_or_else(|reason| match reason.code.as_str() {
        "W0001" | "W0002" => Verdict::Inconclusive { reason },
        _ => Verdict::Rejected { reason },
    });
    let code = match verdict {
        Verdict::Accepted { .. } => 0,
        Verdict::Rejected { .. } => 1,
        Verdict::Inconclusive { .. } => 2,
    };
    match to_canonical(&verdict.to_json()) {
        Ok(s) => println!("{s}"),
        Err(_) => std::process::exit(2),
    }
    std::process::exit(code);
}
