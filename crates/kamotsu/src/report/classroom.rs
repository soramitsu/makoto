//! Extra notes for learners. These use stable codes and obligation classes,
//! never snippets parsed from the diagnostic or guesses about source edits.

use makoto_base::Diagnostic;
use makoto_front::codes as front;
use makoto_syntax::codes as syntax;
use ukehi::Class;

// Put the short explanation before technical prover notes. Keep the
// original location, labels, message and machine-readable fields intact.
pub(super) fn explain(mut d: Diagnostic, lesson: &str) -> Diagnostic {
    d.notes.insert(0, format!("=^.^=  {lesson}"));
    d
}

pub(super) fn source(code: &str) -> Option<&'static str> {
    Some(match code {
        syntax::UNTERMINATED_STRING => {
            r#"Pip found the start of a string. Where does it end?
     "meow"
     ^    ^   Give each end a quote."#
        }
        syntax::MISSING_SEMICOLON => {
            r#"A semicolon tells Pip this step is done.
     let paws: u8 = 4;
                     ^   Check the end of the previous step too."#
        }
        syntax::UNEXPECTED_TOKEN => {
            r#"Look just before the mark. Read the word Makoto expected.
     ( )   [ ]   { }   Each opening sign needs its own partner."#
        }
        front::UNKNOWN_NAME => {
            r#"Pip is looking for a name. Check its spelling and capital letters.
     let paws: u8 = 4;    // Give it a name before you use it.
     let toes = paws * 5;"#
        }
        front::DUPLICATE_DEFINITION => {
            r#"Two things have the same name here. Give them different names.
     left_paw    right_paw"#
        }
        front::TYPE_MISMATCH | front::BAD_OPERANDS => {
            r#"What kind of value does this spot need? Compare it with the one you gave it.
     let paws: u8 = 4;        // a number
     let awake: bool = true;  // yes or no"#
        }
        front::CANNOT_INFER => {
            r#"Try writing the type next to the name so Pip knows what goes here.
     let snack: Option<u8> = None;"#
        }
        front::BAD_ARGUMENTS => {
            r#"Find the function's first line. Match each input with a place between its parentheses.
     feed(miso, tuna)    // Check the order and any & or &mut marks."#
        }
        front::NOT_WRITABLE | front::BORROW_NOT_WRITABLE => {
            r#"Is this a value you meant to change? For a local counter, use mut.
     let mut treats: u8 = 2;
     treats = 1;"#
        }
        front::USE_AFTER_MOVE => {
            r#"Where did the value go? A move hands it to a new owner.
     Miso  ----[toy]---->  Pip
     If Pip only needs to look, see whether the function can borrow with &."#
        }
        front::NON_EXHAUSTIVE => {
            r#"Trace every way through the match. Which path has no answer yet?
     Option   +-- Some(treat)
              +-- None"#
        }
        front::LITERAL_RANGE => {
            r#"Check how big a number fits here.
     u8   [ 0 ... 255 ]   256 needs more room, such as u16."#
        }
        front::NOT_CONSTANT => {
            r#"Pip needs this value before the program starts.
     Can you build it from other constants? Try a small sum like 2 + 2."#
        }
        front::CONST_DOMAIN => {
            r#"Pip tried to work this out before the program started.
     Check each step for a number that won't fit, a missing slot or a division by zero."#
        }
        _ => return None,
    })
}

pub(super) fn proof(class: Class) -> &'static str {
    match class {
        Class::Bounds => {
            r#"Start counting slots at zero. Where will Pip land?
      [ A ][ B ][ C ]
        0    1    2      Slot 3 is past the end.
     Check that the index is smaller than the length before reading a slot."#
        }
        Class::Overflow => {
            r#"Can the answer fit? Try the biggest and smallest inputs allowed.
     u8   [ 0 ... 255 ]   255 + 1 lands outside the box."#
        }
        Class::DivZero => {
            r#"Could the number after / or % be zero? Check it before you divide.
     6 treats / 2 kittens = 3 each. What if no kittens arrive?"#
        }
        Class::Precondition => {
            r#"The function needs a promise before it can start.
     caller  ---->  requires  ---->  function
     Check each input against the function's requires lines."#
        }
        Class::Postcondition => {
            r#"What did the function promise to return?
     input  ---->  function  ---->  result
     Compare each way out of the function with its ensures lines."#
        }
        Class::InvariantEntry | Class::InvariantPreserved => {
            r#"An invariant is a promise that must hold before the first turn and after every turn.
     start  ---->  check  ---->  one turn
                     ^______________|
     Try tracing one turn with a pencil."#
        }
        Class::Assert => {
            r#"Pip needs a reason to believe this assert. A missing proof can still mean the answer is right.
     Try following the values one step at a time. What do the functions promise?"#
        }
        Class::Termination => {
            r#"How do we know the game ends?
     3 treats  --->  2  --->  1  --->  0
     Look for a count that gets smaller every turn and has a stopping point."#
        }
        Class::Example => {
            r#"Read the promise first. Does it allow this answer or rule it out?
     A promise like 'at least 2' allows both 2 and 3."#
        }
        _ => {
            r#"Pip couldn't finish checking this promise. Look at the marked step.
     Write down what you know before it and what must be true afterwards."#
        }
    }
}
