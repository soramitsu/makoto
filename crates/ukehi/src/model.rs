//! The obligation list and its records (`kotowari/04-verification.md` §1).

use crate::term::{Bv, Carrier, Term};
use makoto_base::Span;
use makoto_core::{Hint, Site};
use serde::{Deserialize, Serialize};

/// Obligation classes (ch. 04 §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Class {
    Bounds,
    Overflow,
    DivZero,
    Shift,
    Unreachable,
    Precondition,
    Postcondition,
    InvariantEntry,
    InvariantPreserved,
    Refinement,
    Assert,
    Lemma,
    Termination,
    SpecWf,
    Example,
    /// [0.2, rules version 2] `VariantCheck`: the place holds the named variant (ch. 04 §9.1).
    Variant,
    /// [0.2, rules version 2] two index or range loans of one root in one argument list are
    /// disjoint (ch. 04 §9.3, step 1b of the in-out rule).
    Disjoint,
    /// [0.2, rules version 2] an impl method's own contract refines the trait method's
    /// (ch. 04 §9.6).
    ImplContract,
}

impl Class {
    pub const ALL: [Class; 18] = [
        Class::Bounds,
        Class::Overflow,
        Class::DivZero,
        Class::Shift,
        Class::Unreachable,
        Class::Precondition,
        Class::Postcondition,
        Class::InvariantEntry,
        Class::InvariantPreserved,
        Class::Refinement,
        Class::Assert,
        Class::Lemma,
        Class::Termination,
        Class::SpecWf,
        Class::Example,
        Class::Variant,
        Class::Disjoint,
        Class::ImplContract,
    ];

    /// The spelling used in obligation ids and reports.
    pub fn as_str(self) -> &'static str {
        match self {
            Class::Bounds => "bounds",
            Class::Overflow => "overflow",
            Class::DivZero => "div_zero",
            Class::Shift => "shift",
            Class::Unreachable => "unreachable",
            Class::Precondition => "precondition",
            Class::Postcondition => "postcondition",
            Class::InvariantEntry => "invariant_entry",
            Class::InvariantPreserved => "invariant_preserved",
            Class::Refinement => "refinement",
            Class::Assert => "assert",
            Class::Lemma => "lemma",
            Class::Termination => "termination",
            Class::SpecWf => "spec_wf",
            Class::Example => "example",
            Class::Variant => "variant",
            Class::Disjoint => "disjoint",
            Class::ImplContract => "impl_contract",
        }
    }

    pub fn from_str(s: &str) -> Option<Class> {
        Class::ALL.into_iter().find(|c| c.as_str() == s)
    }

    /// The first rule version that raises this class: the three classes of ch. 04 §9.1 are
    /// raised by rules version 2 only.
    pub fn since(self) -> Rules {
        match self {
            Class::Variant | Class::Disjoint | Class::ImplContract => Rules::V2,
            _ => Rules::V1,
        }
    }

    pub fn family(self) -> Family {
        match self {
            Class::Bounds | Class::Variant | Class::Disjoint => Family::MemorySafety,
            Class::Overflow | Class::DivZero | Class::Shift => Family::ArithmeticSafety,
            Class::Termination => Family::Termination,
            Class::SpecWf => Family::SpecWellformedness,
            Class::Example => Family::SpecificationEvidence,
            _ => Family::FunctionalCorrectness,
        }
    }
}

/// Obligation families (ch. 04 §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Family {
    MemorySafety,
    ArithmeticSafety,
    FunctionalCorrectness,
    Termination,
    SpecWellformedness,
    SpecificationEvidence,
}

impl Family {
    pub fn as_str(self) -> &'static str {
        match self {
            Family::MemorySafety => "memory_safety",
            Family::ArithmeticSafety => "arithmetic_safety",
            Family::FunctionalCorrectness => "functional_correctness",
            Family::Termination => "termination",
            Family::SpecWellformedness => "spec_wellformedness",
            Family::SpecificationEvidence => "specification_evidence",
        }
    }
}

/// The kind of item an obligation belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ItemKind {
    RefinementType,
    SpecFn,
    Lemma,
    Axiom,
    Function,
    Example,
}

/// A universally quantified variable of a goal: a version, a call symbol, or a logical
/// variable opened on the way to the claim.
#[derive(Clone, Debug, PartialEq)]
pub struct GoalBinder {
    pub bv: Bv,
    pub carrier: Carrier,
    /// What it stands for, in source terms (for the name map and diagnostics).
    pub source: String,
}

/// One hypothesis of a goal.
#[derive(Clone, Debug, PartialEq)]
pub struct Hyp {
    pub term: Term,
    /// Where the fact came from, in source terms (for `explain`).
    pub origin: String,
}

/// A canonical goal `∀ x̄. Γ₁ → … → Γₙ → φ` (ch. 04 §2.1, appendix A1 §8.1).
#[derive(Clone, Debug, PartialEq)]
pub struct Goal {
    pub binders: Vec<GoalBinder>,
    pub hyps: Vec<Hyp>,
    pub claim: Term,
}

/// One obligation (ch. 04 §1).
#[derive(Clone, Debug, PartialEq)]
pub struct Obligation {
    /// `<module>::<item>#s<site>.<class>.<n>` or `<module>::<item>#d.<class>.<n>`.
    pub id: String,
    pub class: Class,
    /// `<module>::<item>` (`<module>::@example<k>` for an example).
    pub item: String,
    pub item_kind: ItemKind,
    /// The statement that raised it; `None` for a declaration obligation.
    pub site: Option<Site>,
    pub span: Span,
    /// The claim in source terms, for diagnostics.
    pub description: String,
    /// The hint of an `assert` (never trusted; selects the default script, A1 §8.7).
    pub hint: Option<Hint>,
    /// Ledger entry ids the obligation is conditional on (ch. 04 §2.12), in ledger order.
    pub depends_on: Vec<String>,
    pub goal: Goal,
}

/// A reserved origin produced only by symbolic call expansion. Its binders
/// are fresh and occur exclusively in the hypotheses with this origin.
pub(crate) const SYMBOLIC_MODEL: &str = "symbolic application of a checked contract model";

impl Obligation {
    pub fn has_symbolic_models(&self) -> bool {
        self.goal.hyps.iter().any(|h| h.origin == SYMBOLIC_MODEL)
    }

    /// The canonical statement includes all regenerated premises. An ordinary
    /// witness proves a stronger goal by forgetting the model-only premises
    /// and their private binders. No certificate supplies this partition.
    pub fn for_model_proof(&self, symbolic: bool) -> std::borrow::Cow<'_, Self> {
        if symbolic || !self.has_symbolic_models() {
            return std::borrow::Cow::Borrowed(self);
        }
        let mut ordinary = self.clone();
        ordinary.goal.hyps.retain(|h| h.origin != SYMBOLIC_MODEL);
        ordinary.goal.binders.retain(|b| b.source != SYMBOLIC_MODEL);
        std::borrow::Cow::Owned(ordinary)
    }
}

/// The kind of an assumption-ledger entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LedgerKind {
    Axiom,
    Assume,
}

impl LedgerKind {
    pub fn as_str(self) -> &'static str {
        match self {
            LedgerKind::Axiom => "axiom",
            LedgerKind::Assume => "assume",
        }
    }
}

/// One entry of the assumption ledger (ch. 04 §2.12, ch. 00 §4.1).
#[derive(Clone, Debug, PartialEq)]
pub struct LedgerEntry {
    pub kind: LedgerKind,
    /// An axiom: its item name `<module>::<name>`. An `assume`: `<module>::<item>#s<site>`.
    pub id: String,
    pub span: Span,
    /// The assumed statement in source terms.
    pub statement: String,
}

/// The Ukehi rule version a goal list was generated under (ch. 04 §1, §9; D-193, D-200).
///
/// - [`Rules::V1`]: the rules of ch. 04 §1–§8. A program under manifest `makoto = "0.1.0"`
///   keeps them exactly: `U0006` for every external host record, and every 0.2 construct
///   refused (`U0002`). Its goals and digests are those of the 0.1 toolchain.
/// - [`Rules::V2`]: §1–§8 together with §9. A program that uses no 0.2 construct gets
///   exactly its `V1` goals; only the rule version recorded in each goal digest and in the
///   base differs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rules {
    #[default]
    V1,
    V2,
}

impl Rules {
    /// The number recorded in goal digests and the base (`"rules"` of A1 §9).
    pub fn number(self) -> u32 {
        match self {
            Rules::V1 => 1,
            Rules::V2 => 2,
        }
    }
}

/// The complete, ordered obligation list of a program and its assumption ledger.
#[derive(Clone, Debug, PartialEq)]
pub struct Obligations {
    /// In the canonical order of ch. 04 §1.3; goal number *n* is `list[n - 1]`.
    pub list: Vec<Obligation>,
    pub ledger: Vec<LedgerEntry>,
    /// The rule version the list was generated under; goal digests record it.
    pub rules: Rules,
}

impl Obligations {
    /// The obligation with this id, with its 1-based goal number.
    pub fn get(&self, id: &str) -> Option<(usize, &Obligation)> {
        self.list.iter().enumerate().find(|(_, o)| o.id == id).map(|(i, o)| (i + 1, o))
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }
}
