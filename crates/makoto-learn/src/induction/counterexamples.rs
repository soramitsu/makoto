//! Additional observations are fitted before publication. Only explicit
//! guidance may inspect checked Core. Validation panels are never used.
use super::{
    bit, comparisons, feedback, learn_with, opaque, probes, program::integer, schedule,
    search::OUT_OF_WORK, Example, Op, Program, Ranking, Stats, Step, MAX_OPAQUE_QUERIES,
    QUERY_LIMIT,
};
use makoto_core::{BinOp, IntTy};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Counterexamples {
    #[default]
    Off,
    /// Enumerate at most 16 input bits, otherwise try boundaries, field
    /// relationships and a bounded grid of small values.
    Auto,
    /// Spread black-box probes across the word domain and follow up on discrepancies.
    Opaque,
    /// Request one boolean on selected probes. Requires [learn_with_bit].
    Bit,
    /// Request comparison orderings with labels. Requires [learn_with_feedback].
    Feedback,
    /// Also try combinations of values from a checked teacher's comparisons.
    /// Requires [learn_checked_with_core].
    Guided,
    /// Require complete coverage before returning an expression.
    Exhaustive,
    Boundary,
}

impl Counterexamples {
    pub fn name(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Auto => "auto",
            Self::Opaque => "opaque",
            Self::Bit => "bit",
            Self::Feedback => "feedback",
            Self::Guided => "guided",
            Self::Exhaustive => "exhaustive",
            Self::Boundary => "boundary",
        }
    }
}

/// Counts refer to distinct full inputs, including formerly inactive fields.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coverage {
    pub checked: usize,
    pub queries: usize,
    pub found: usize,
    pub exhaustive: bool,
    /// Number of consecutive values per word in a completed small-value
    /// grid on a larger domain, or zero if no such grid was checked.
    pub grid_side: usize,
    /// Distinct comparison values supplied to the guided probe pass.
    pub guidance_values: usize,
    /// New teacher calls and discrepancies within those calls only.
    pub guided_queries: usize,
    pub guided_found: usize,
    /// User-supplied scalar vocabulary and new calls and discrepancies
    /// attributable to crossing it and checking immediate neighbors.
    pub probe_values: usize,
    pub value_queries: usize,
    pub value_found: usize,
    /// New calls and discrepancies during feedback search only.
    pub feedback_queries: usize,
    pub feedback_found: usize,
    /// Number of single-bit responses requested in Bit mode.
    pub feedback_bits: usize,
    /// New teacher calls and discrepancies during broad probes and follow-up.
    pub opaque_queries: usize,
    pub opaque_found: usize,
    /// Accepted single-field interval corrections.
    pub range_guards: usize,
    /// Accepted conditional copies or constants on a shifted field relation.
    pub shift_guards: usize,
    pub corrections: usize,
    pub refits: usize,
}

/// Share work, teacher answers and limits across the initial search,
/// counterexample generation and any subsequent refinement.
#[allow(clippy::too_many_arguments)]
pub fn learn_checked(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    teacher: impl FnMut(&[u64]) -> Result<u64, String>,
    ranking: Ranking<'_>,
    budget: usize,
    mode: Counterexamples,
    stats: &mut Stats,
) -> Result<Program, String> {
    learn_checked_with_options(
        rows,
        widths,
        labels,
        output,
        teacher,
        ranking,
        budget,
        mode,
        &[],
        stats,
    )
}

/// Like [learn_checked], with flattened Option layouts. Each pair is a
/// boolean tag index and the exclusive end of the payload. Absent payloads
/// must be zero in the training records, and are zeroed in generated calls.
#[allow(clippy::too_many_arguments)]
pub fn learn_checked_with_options(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    teacher: impl FnMut(&[u64]) -> Result<u64, String>,
    ranking: Ranking<'_>,
    budget: usize,
    mode: Counterexamples,
    options: &[(usize, usize)],
    stats: &mut Stats,
) -> Result<Program, String> {
    learn_checked_with_core(
        rows, widths, labels, output, teacher, ranking, budget, mode, options, None, stats,
    )
}

/// As [learn_checked_with_options], with the checked teacher available for
/// [Counterexamples::Guided]. All labels still come from the callback.
/// Other modes ignore the Core even when supplied.
#[allow(clippy::too_many_arguments)]
pub fn learn_checked_with_core(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
    ranking: Ranking<'_>,
    budget: usize,
    mode: Counterexamples,
    options: &[(usize, usize)],
    core: Option<(&makoto_core::Program, makoto_core::FnId)>,
    stats: &mut Stats,
) -> Result<Program, String> {
    if matches!(mode, Counterexamples::Feedback | Counterexamples::Bit) {
        *stats = Stats::default();
        return Err(format!(
            "{} counterexamples require a comparison teacher",
            mode.name()
        ));
    }
    checked(
        rows,
        widths,
        labels,
        output,
        |r, _| teacher(r).map(|y| (y, feedback::Trace::default())),
        ranking,
        budget,
        mode,
        options,
        core,
        &[],
        QUERY_LIMIT,
        stats,
    )
}

/// Induct from a label-only teacher, optionally crossing a vocabulary of
/// unlabelled scalar inputs before broad exploration. The vocabulary has
/// no field assignments or outputs. Pass an empty slice for blind probing.
/// The cap includes interventions and may be raised explicitly from
/// [QUERY_LIMIT] to [MAX_OPAQUE_QUERIES]. Search work is unchanged.
#[allow(clippy::too_many_arguments)]
pub fn learn_opaque(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
    ranking: Ranking<'_>,
    budget: usize,
    options: &[(usize, usize)],
    values: &[u64],
    query_limit: usize,
    stats: &mut Stats,
) -> Result<Program, String> {
    *stats = Stats::default();
    if values.len() > 64
        || values
            .iter()
            .enumerate()
            .any(|(i, x)| values[..i].contains(x))
    {
        return Err("opaque probes require at most 64 distinct unsigned values".into());
    }
    checked(
        rows,
        widths,
        labels,
        output,
        |r, _| teacher(r).map(|y| (y, feedback::Trace::default())),
        ranking,
        budget,
        Counterexamples::Opaque,
        options,
        None,
        values,
        query_limit,
        stats,
    )
}

/// Use a teacher that can report the operand ordering at each reached
/// integer equality or inequality (up to 32 per call). There are no input
/// hints or source arguments. Empty traces are allowed. Only returned labels
/// are fitted, and all calls share the same budget as [learn_opaque].
#[allow(clippy::too_many_arguments)]
pub fn learn_with_feedback(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<(u64, Vec<std::cmp::Ordering>), String>,
    ranking: Ranking<'_>,
    budget: usize,
    options: &[(usize, usize)],
    query_limit: usize,
    stats: &mut Stats,
) -> Result<Program, String> {
    checked(
        rows,
        widths,
        labels,
        output,
        |r, _| teacher(r).map(|(y, orders)| (y, feedback::Trace::new(&orders))),
        ranking,
        budget,
        Counterexamples::Feedback,
        options,
        None,
        &[],
        query_limit,
        stats,
    )
}

/// Request a single boolean on selected probes. The second argument to
/// the teacher specifies whether it must return a bit with this label.
/// Only [super::comparison_bit] is needed, never the trace or its length.
/// A change in the bit suggests inputs to try. Only labels are fitted.
#[allow(clippy::too_many_arguments)]
pub fn learn_with_bit(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64], bool) -> Result<(u64, Option<bool>), String>,
    ranking: Ranking<'_>,
    budget: usize,
    options: &[(usize, usize)],
    query_limit: usize,
    stats: &mut Stats,
) -> Result<Program, String> {
    checked(
        rows,
        widths,
        labels,
        output,
        |r, request| {
            let (y, bit) = teacher(r, request)?;
            if bit.is_some() != request {
                return Err("expected exactly one feedback bit on requested probes only".into());
            }
            Ok((y, feedback::Trace::from_bit(bit)))
        },
        ranking,
        budget,
        Counterexamples::Bit,
        options,
        None,
        &[],
        query_limit,
        stats,
    )
}

#[allow(clippy::too_many_arguments)]
fn checked(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64], bool) -> Result<(u64, feedback::Trace), String>,
    ranking: Ranking<'_>,
    budget: usize,
    mode: Counterexamples,
    options: &[(usize, usize)],
    core: Option<(&makoto_core::Program, makoto_core::FnId)>,
    values: &[u64],
    query_limit: usize,
    stats: &mut Stats,
) -> Result<Program, String> {
    if mode == Counterexamples::Off {
        return learn_with(
            rows,
            widths,
            labels,
            output,
            |r| teacher(r, false).map(|x| x.0),
            ranking,
            budget,
            stats,
        );
    }
    *stats = Stats::default();
    if !(QUERY_LIMIT..=MAX_OPAQUE_QUERIES).contains(&query_limit) {
        return Err(format!(
            "opaque query limit must be in {QUERY_LIMIT}..={MAX_OPAQUE_QUERIES}"
        ));
    }
    let use_feedback = matches!(mode, Counterexamples::Feedback | Counterexamples::Bit);
    let explore = mode == Counterexamples::Opaque || use_feedback;
    let guidance = if mode == Counterexamples::Guided {
        Some(
            core.filter(|(p, id)| p.fns.get(id.index()).is_some_and(|f| f.body.is_some()))
                .ok_or("guided counterexamples require a checked teacher")?,
        )
    } else {
        None
    };
    if options
        .iter()
        .any(|&(tag, end)| widths.get(tag) != Some(&1) || tag + 1 >= end || end > widths.len())
    {
        return Err("invalid optional input layout".into());
    }
    let normalize = |r: &[u64]| {
        let mut padded: Option<Vec<u64>> = None;
        for &(tag, end) in options {
            if r[tag] == 0 && r[tag + 1..end].iter().any(|&x| x != 0) {
                padded.get_or_insert_with(|| r.to_vec())[tag + 1..end].fill(0);
            }
        }
        padded
    };
    let bits = widths.iter().fold(0u32, |a, b| a.saturating_add(*b));
    if mode == Counterexamples::Exhaustive && bits > 16 {
        return Err("exhaustive counterexamples require at most 16 input bits".into());
    }
    let enumerate = mode != Counterexamples::Boundary && bits <= 16;
    // Borrow the original matrix. Cache additional labels only, in stable
    // order for deterministic refinement, bounded even for very wide records.
    let mut initial = HashMap::new();
    for (r, &label) in rows.iter().zip(labels) {
        if r.len() != widths.len() || normalize(r).is_some() {
            return Err("invalid or unpadded input record".into());
        }
        if initial
            .insert(r.as_slice(), label)
            .is_some_and(|x| x != label)
        {
            return Err("inconsistent whole-value observations".into());
        }
    }
    let capacity = query_limit.min((1 << 24) / widths.len().max(1));
    let mut extra = BTreeMap::new();
    let calls = std::cell::Cell::new(0);
    let mut query = |r: &[u64], request_bit: bool| -> Result<(u64, feedback::Trace), String> {
        let padded = normalize(r);
        let r = padded.as_deref().unwrap_or(r);
        if let Some(&y) = initial.get(r) {
            return Ok((y, feedback::Trace::default()));
        }
        if let Some(&cached) = extra.get(r) {
            return Ok(cached);
        }
        if calls.get() >= capacity {
            return Err("counterexamples exceeded the teacher query or storage budget".into());
        }
        calls.set(calls.get() + 1);
        let (y, trace) = teacher(r, request_bit)?;
        if y > u64::MAX >> (64 - output) {
            return Err("counterexample exceeded the result type".into());
        }
        extra.insert(r.to_vec(), (y, trace));
        Ok((y, trace))
    };
    let result = learn_with(
        rows,
        widths,
        labels,
        output,
        |r| query(r, false).map(|x| x.0),
        ranking,
        budget,
        stats,
    );
    stats.queries = calls.get();
    let mut model = result?;
    stats.coverage.probe_values = values.len();
    let selected = stats.selected_size.take();
    let start = calls.get();
    let mut shifts = Vec::new();
    let mut repair = None;
    let probing = if enumerate {
        let mut row = vec![0; widths.len()];
        (0..1u64 << bits).try_for_each(|mut value| {
            for (x, &w) in row.iter_mut().zip(widths).rev() {
                *x = value & ((1 << w) - 1);
                value >>= w;
            }
            query(&row, false).map(|_| ())
        })
    } else if mode == Counterexamples::Boundary {
        probes::boundary(widths, rows, 4096.min(capacity - start), |r| {
            query(r, false).map(|_| ())
        })
    } else {
        // A cheap discrepancy already calls for a refit. Spend the rest
        // on small integers only if neither targeted pass found one.
        (|| -> Result<(), String> {
            let mut hits = opaque::Hits::default();
            // Start wide bit searches with one training context. Boundary
            // probes interleave all field pairs with the scalar probes.
            // A quadratic prefix reaches all edge pairs and shift counts
            // while deferring the longer power and neighborhood sweeps.
            let staged = mode == Counterexamples::Bit
                && rows.len() > 1
                && (2..=6).contains(&widths.len())
                && widths.iter().all(|&w| w >= 16);
            type Query<'a> = dyn FnMut(&[u64], bool) -> Result<(u64, feedback::Trace), String> + 'a;
            let mut ordinary = |partial: bool,
                                hits: &mut opaque::Hits,
                                query: &mut Query<'_>|
             -> Result<bool, String> {
                let mut differs = false;
                let mut check = |r: &[u64], shift: Option<u32>| -> Result<(), String> {
                    let padded = normalize(r);
                    let r = padded.as_deref().unwrap_or(r);
                    let (label, _) = query(r, false)?;
                    if Some(label) != model.predict(r) {
                        if explore || guidance.is_some() {
                            hits.record(r, label);
                        }
                        differs = true;
                        if let Some(k) = shift.filter(|&k| k > 1) {
                            if !shifts.contains(&k) {
                                shifts.push(k);
                            }
                        }
                    }
                    Ok(())
                };
                let contexts = if partial { &rows[..1] } else { rows };
                let limit = if partial {
                    24 * widths.len().pow(2)
                } else {
                    4096
                };
                probes::boundary(widths, contexts, limit.min(capacity - calls.get()), |r| {
                    check(r, None)
                })?;
                probes::related(widths, contexts, 1024.min(capacity - calls.get()), check)?;
                Ok(differs)
            };
            let mut differs = ordinary(staged, &mut hits, &mut query)?;
            // An ordinary hit already occupies a repair slot. Finish the
            // checks now so a common relationship can bypass bit search.
            let mut deferred = staged && !differs;
            if staged && differs {
                ordinary(false, &mut hits, &mut query)?;
            }
            if hits.can_isolate() && (guidance.is_some() || !values.is_empty()) {
                let collected = guidance.map(|(p, id)| comparisons::comparison_values(p, id));
                let candidates = collected.as_deref().unwrap_or(values);
                if guidance.is_some() {
                    stats.coverage.guidance_values = candidates.len();
                }
                let before = calls.get();
                let mut found = 0;
                let result = probes::combinations(
                    widths,
                    candidates,
                    capacity - before,
                    hits.points.clone(),
                    |r| {
                        let padded = normalize(r);
                        let r = padded.as_deref().unwrap_or(r);
                        let prior = calls.get();
                        let (label, _) = query(r, false)?;
                        let wrong = Some(label) != model.predict(r);
                        if wrong {
                            hits.record(r, label);
                        }
                        found += usize::from(wrong && calls.get() > prior);
                        differs |= wrong;
                        Ok(wrong)
                    },
                );
                if guidance.is_some() {
                    stats.coverage.guided_queries = calls.get() - before;
                    stats.coverage.guided_found = found;
                } else {
                    stats.coverage.value_queries = calls.get() - before;
                    stats.coverage.value_found = found;
                }
                if result? {
                    repair = Some(opaque::Repair::Points(hits.points.len()));
                }
            }
            // An earlier disagreement can be only one of several guards.
            // Continue while point repair is possible, including when the
            // boundary pass already reached a guard.
            let mut attempt_limit = capacity - calls.get();
            while use_feedback && hits.can_isolate() {
                let before = calls.get();
                let early_hit = !hits.points.is_empty();
                let mut attempts = 0;
                let mut visit = |r: &[u64]| {
                    attempts += 1;
                    let prior = calls.get();
                    let (label, trace) = query(r, mode == Counterexamples::Bit)?;
                    if model.predict(r) == Some(label) {
                        return Ok(Some((trace, false)));
                    }
                    let new_hit = calls.get() > prior;
                    stats.coverage.feedback_found += usize::from(new_hit);
                    hits.record(r, label);
                    differs = true;
                    Ok(hits.can_isolate().then_some((trace, new_hit)))
                };
                let result = if mode == Counterexamples::Bit {
                    bit::probe(widths, attempt_limit, early_hit, visit)
                } else {
                    feedback::probe(widths, capacity - before, |r| {
                        Ok(visit(r)?.map(|(trace, _)| trace))
                    })
                };
                stats.coverage.feedback_queries += calls.get() - before;
                if mode == Counterexamples::Bit {
                    stats.coverage.feedback_bits = stats.coverage.feedback_queries;
                }
                result?;
                if !deferred || (stats.coverage.feedback_found == 4 && hits.can_isolate()) {
                    break;
                }
                // A late relationship or neighbor may itself be the
                // reason to look for a pair beside one visible change.
                // Replay through the cache once, charging every visit
                // (even cache hits) against the remaining ordinary budget.
                deferred = false;
                let late_hit = ordinary(false, &mut hits, &mut query)?;
                differs |= late_hit;
                attempt_limit = (capacity - calls.get()).min(4096usize.saturating_sub(attempts));
                if !late_hit || hits.points.len() > 2 || attempt_limit == 0 {
                    break;
                }
            }
            if explore && repair.is_none() {
                let before = calls.get();
                let result = opaque::probe(
                    widths,
                    rows,
                    hits,
                    &mut shifts,
                    || capacity - calls.get(),
                    |r| {
                        let padded = normalize(r);
                        let r = padded.as_deref().unwrap_or(r);
                        let prior = calls.get();
                        let (y, _) = query(r, false)?;
                        let wrong = Some(y) != model.predict(r);
                        if wrong && calls.get() > prior {
                            stats.coverage.opaque_found += 1;
                        }
                        differs |= wrong;
                        Ok((y, wrong))
                    },
                );
                stats.coverage.opaque_queries = calls.get() - before;
                repair = result?;
            }
            if !differs {
                stats.coverage.grid_side =
                    probes::compact_grid(widths, capacity - calls.get(), |r| {
                        query(r, false).map(|_| ())
                    })?;
            }
            Ok(())
        })()
    };
    stats.queries = calls.get();
    stats.coverage.queries = calls.get() - start;
    probing?;
    stats.coverage.checked = initial.len() + extra.len();
    stats.coverage.exhaustive = enumerate || (bits <= 16 && stats.coverage.checked == 1 << bits);
    model.queries = calls.get();
    let misses: Vec<_> = extra
        .iter()
        .map(|(r, (y, _))| (r, y))
        .filter(|(r, y)| model.predict(r) != Some(**y))
        .collect();
    stats.coverage.found = misses.len();
    if misses.is_empty() {
        stats.selected_size = selected;
        return Ok(model);
    }

    let agrees = |candidate: &Program| {
        rows.iter()
            .zip(labels)
            .all(|(r, &y)| candidate.predict(r) == Some(y))
            && extra
                .iter()
                .all(|(r, &(y, _))| candidate.predict(r) == Some(y))
    };
    if let Some(opaque::Repair::Range(interval)) = repair {
        let base_len = model.code.len();
        interval.append(&mut model, widths, output);
        if agrees(&model) {
            stats.coverage.range_guards = 1;
            stats.selected_size = selected;
            return Ok(model);
        }
        model.code.truncate(base_len);
    }

    // A bit transition may expose a shifted relation before the
    // dedicated shift probes supply a distance. Try the bounded set
    // of word shifts, with the usual three-source and full-cache checks.
    let distances: Vec<_>;
    let candidates = if mode == Counterexamples::Bit
        && stats.coverage.feedback_found >= 3
        && shifts.is_empty()
    {
        distances = (1..widths.iter().copied().max().unwrap()).collect();
        &distances
    } else {
        &shifts
    };
    if explore && opaque::shifted(&mut model, widths, output, candidates, &misses, agrees) {
        stats.coverage.shift_guards = 1;
        stats.selected_size = selected;
        return Ok(model);
    }

    // On larger domains check every immediate neighbor, either in a
    // completed grid or explicitly around a discrepancy.
    // A full-record guard preserves the prediction everywhere else.
    let isolated = || {
        let side = stats.coverage.grid_side as u64;
        side >= 3
            && !widths.contains(&1)
            && misses.iter().all(|(r, _)| {
                r.iter().all(|&v| v > 0 && v < side - 1)
                    && misses.iter().all(|(other, _)| {
                        r == other || r.iter().zip(other.iter()).any(|(x, y)| x.abs_diff(*y) > 1)
                    })
            })
    };
    // A context check can discover further misses. Never patch any until
    // all of them have had their neighbors checked.
    let points = matches!(repair, Some(opaque::Repair::Points(n)) if n == misses.len());
    if bits >= 8 && misses.len() <= 4 && (stats.coverage.exhaustive || points || isolated()) {
        for (row, &label) in misses {
            correct(&mut model, widths, output, row, label);
            stats.coverage.corrections += 1;
        }
        if !agrees(&model) {
            return Err("counterexample correction failed verification".into());
        }
        stats.selected_size = selected;
        return Ok(model);
    }

    // Reopen all fields. The initial interventions may have overlooked an
    // entire input. Include all probes, even those the first model passed.
    stats.coverage.refits += 1;
    if stats.work >= budget {
        return Err(OUT_OF_WORK.into());
    }
    if widths.len() > (1 << 25) / (rows.len() + extra.len()) {
        return Err("counterexample refinement exceeded the observation memory budget".into());
    }
    let data: Vec<_> = rows
        .iter()
        .cloned()
        .zip(labels.iter().copied())
        .chain(extra.into_iter().map(|(r, (y, _))| (r, y)))
        .map(|(row, answer)| Example { row, answer })
        .collect();
    let mut refined = schedule::fit(widths, output, &data, ranking, budget, &shifts, stats)?;
    refined.queries = calls.get();
    Ok(refined)
}

// Construct a conjunction as nested boolean conditionals, using the
// existing instruction language and retaining a lazy original expression.
fn correct(model: &mut Program, widths: &[u32], output: u32, row: &[u64], label: u64) {
    let base = model.code.len() - 1;
    let mut push = |op, width, args| {
        model.code.push(Step { op, width, args });
        model.code.len() - 1
    };
    let mut guard = None;
    for (j, (&w, &x)) in widths.iter().zip(row).enumerate() {
        let field = push(Op::Field(j), w, vec![]);
        let value = push(Op::Literal(x), w, vec![]);
        let eq = push(
            Op::Binary(BinOp::Eq, integer(w).unwrap_or(IntTy::U8)),
            1,
            vec![field, value],
        );
        guard = Some(if let Some(prev) = guard {
            let no = push(Op::Literal(0), 1, vec![]);
            push(Op::If, 1, vec![prev, eq, no])
        } else {
            eq
        });
    }
    let yes = push(Op::Literal(label), output, vec![]);
    push(Op::If, output, vec![guard.unwrap(), yes, base]);
}
