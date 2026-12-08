use super::*;

#[test]
fn generated_inventory_preserves_names_and_rejects_extra_commands() {
    let module = |body: &str| format!("{DEFS_HEADER}\n{body}\n\nend\nend MakotoPkg\n");
    let body = "structure m_bank.T_Account where\n  balance : Nat\nderiving DecidableEq\n\ninductive m_bank.T_State where\n  | open\n\ndef m_bank.sf_read (a : m_bank.T_Account) :=\n  a.balance";
    assert_eq!(
        definitions_inventory(&module(body)).unwrap(),
        [
            ("MakotoPkg.m_bank.T_Account".into(), "induct".into()),
            ("MakotoPkg.m_bank.T_State".into(), "induct".into()),
            ("MakotoPkg.m_bank.sf_read".into(), "def".into()),
        ]
    );
    for changed in [
        body.replace("sf_read", "T_read"),
        body.replace("m_bank", "m_9bank"),
        body.replace("sf_read", "sf_read.extra"),
        body.replace("deriving DecidableEq", "axiom unchecked : False"),
        format!("{body}\n\naxiom unchecked : False"),
    ] {
        assert!(
            definitions_inventory(&module(&changed)).is_err(),
            "{changed}"
        );
    }
}

#[test]
fn goal_ordinals_and_multiline_statements_survive_only_the_generated_layout() {
    let goals = format!("{GOALS_HEADER}\ndef G1 : Prop :=\n  True ∧\n    True\n\ndef G2 : Prop :=\n  False\n\nend MakotoPkg.Goals\n");
    assert_eq!(
        goal_statements(&goals).unwrap(),
        ["True ∧\n  True", "False"]
    );
    for changed in [
        goals.replace("G2", "G1"),
        goals.replace("G1", "G0"),
        goals.replace("  False", " False"),
        goals.replace("  False", "\tFalse"),
        goals.replace("  False", "  False "),
        goals.replace("\n  False", ""),
        goals.replace("\n\ndef G2", "\ndef G2"),
        goals.replace("end MakotoPkg.Goals", "end"),
    ] {
        assert!(goal_statements(&changed).is_err(), "{changed}");
    }
}
