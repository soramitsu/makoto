//! Keep a single producer after a match. Change what is live across
//! the join while the two operand reads stay on opposite sides of it.
use super::{capture, capture_named, At, ExprKind, Source};
use makoto_syntax::ast::Expr;

pub(super) struct Window<'a> {
    pub select: &'a str,
    pub guarded: Option<&'a str>,
    pub read: &'a str,
    pub copy: &'a str,
    pub call: &'a str,
    pub next: &'a str,
    pub guard: &'a str,
    pub direct: &'a str,
}

pub(super) fn propose(
    src: &Source<'_>,
    hit: &Expr,
    fields: &[&Expr],
    window: Window<'_>,
    ends: impl Fn(&str, &str, &str) -> [String; 4],
    mut emit: impl FnMut(&'static str, String, bool),
) {
    let Some(&field) = fields.first() else { return };
    let ExprKind::Binary { lhs, rhs, .. } = &field.kind else {
        return;
    };
    let Window {
        select,
        guarded,
        read,
        copy,
        call,
        next,
        guard,
        direct,
    } = window;
    let across = [At::Match; 2];
    let late = [At::After; 2];
    let full = capture(src, hit, &[(field, across)]);
    let yes = format!("return {};\n", full.result[0]);
    let copied = ends(guard, next, &yes);
    let borrowed = ends(direct, next, &yes);
    let pending = ends(guard, "", &yes);
    let extra = fields.get(1).map(|other| {
        let pair = capture(src, hit, &[(field, across), (other, late)]);
        let yes = format!("return {};\n", pair.result[0]);
        (pair.after[0].clone(), ends(guard, next, &yes))
    });

    // The guard can follow a plain discriminant read, but must precede
    // all arm effects. Compare carrying the whole result with carrying
    // either operand. Only the proof can validate the displaced reads.
    let guarded_starts = |before: &str, after: &str| {
        let Some(join) = guarded else {
            return Vec::new();
        };
        vec![
            format!("{before}{join}{after}{read}{copy}{call}"),
            format!("{before}{join}{read}{after}{copy}{call}"),
            format!("{before}{copy}{join}{after}{read}{call}"),
            format!("{before}{read}{join}{after}{copy}{call}"),
        ]
    };
    let mut guarded_bodies = guarded_starts(&full.shared, "");
    for [left, right] in [[across, late], [late, across]] {
        let parts = capture_named(src, field, &[(lhs, left), (rhs, right)], "learn_operand");
        let first = &parts.shared;
        let last = &parts.after[0];
        let calc = format!("let learn_payload0 = {};\n", parts.result[0]);
        let finish = format!("{last}{calc}");
        guarded_bodies.extend(guarded_starts(first, &finish));

        // Do not swap the expression's operands when the RHS is read
        // first. Move the producer input or predicate snapshot instead.
        for (start, exits) in [
            (
                format!("{first}{select}{read}{finish}{copy}{call}"),
                &copied,
            ),
            (
                format!("{first}{select}{copy}{finish}{read}{call}"),
                &copied,
            ),
            (
                format!("{first}{select}{read}{copy}{finish}{call}"),
                &copied,
            ),
            (
                format!("{first}{read}{select}{finish}{copy}{call}"),
                &copied,
            ),
            (
                format!("{first}{copy}{select}{finish}{read}{call}"),
                &copied,
            ),
            (
                format!("{first}{select}{finish}{read}{call}{copy}"),
                &copied,
            ),
            (format!("{first}{select}{finish}{read}{call}"), &borrowed),
            (format!("{first}{read}{select}{finish}{call}"), &borrowed),
        ] {
            for end in exits {
                emit("window-input", start.clone() + end, false);
            }
        }

        // Move the pending calculation only. Keep the actual store
        // after the producer, on either side of the predicate.
        for start in [
            format!("{first}{read}{next}{select}{finish}{copy}{call}"),
            format!("{first}{select}{read}{next}{finish}{copy}{call}"),
            format!("{first}{select}{last}{read}{next}{calc}{copy}{call}"),
            format!("{first}{select}{finish}{read}{next}{copy}{call}"),
            format!("{first}{select}{finish}{read}{copy}{next}{call}"),
        ] {
            for end in &pending[..2] {
                emit("window-next", start.clone() + end, false);
            }
        }

        if let Some((other, exits)) = &extra {
            for start in [
                format!("{other}{first}{select}{finish}"),
                format!("{first}{other}{select}{finish}"),
                format!("{first}{select}{other}{finish}"),
                format!("{first}{select}{last}{other}{calc}"),
            ] {
                for end in &exits[..2] {
                    emit(
                        "window-field",
                        format!("{start}{read}{copy}{call}{end}"),
                        false,
                    );
                }
            }
        }
    }
    for start in guarded_bodies {
        for end in &copied[..2] {
            emit("window-guard", start.clone() + end, true);
        }
    }
}
