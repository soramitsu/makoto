import Windows

namespace Windows

-- A writer can observe the output length and call index through the OS
-- schedule. Instructions cannot inspect either part of this history.
def State.prepend (s : State) (out : List Nat) (calls : Nat) : State :=
  { s with out := out ++ s.out, writeCalls := calls + s.writeCalls }

def prependResult (out : List Nat) (calls : Nat) : Result → Result
  | .inl o => .inl { o with out := out ++ o.out }
  | .inr t => .inr (t.prepend out calls)

def writeSize (p : Image) (s : State) : Option Nat :=
  ((getReg s.regs (if p.arm then 2 else 8)).low 32).number

def writeCfg (w : Write) : Scenario := { writes := [w] }

-- The only distinguishable outcomes of a request for n bytes are failure
-- and success with a count between zero and n (inclusive).
def writeReply (cfg : Scenario) (written calls n : Nat) : Write :=
  let reply := cfg.writes[calls]?
  let cap := match reply with
    | some (.limit k) => min cfg.writeLimit k
    | _ => cfg.writeLimit
  match reply with
  | some .failure => .failure
  | _ => match cfg.failAfter with
    | none => .limit (min n cap)
    | some budget =>
      if budget - written = 0 then .failure
      else .limit (min n (min cap (budget - written)))

end Windows
