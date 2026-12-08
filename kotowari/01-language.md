# 01 — Language

This chapter defines executable Makoto. Specification and proof constructs appear in the
grammar here and are given meaning in chapter 02. Sections are marked **[0.1]** (bootstrap) or
**[future]**; the unmarked text applies to both.

## 1. Lexical structure [0.1]

**Source text.** A source file is well-formed UTF-8 with extension `.mkt`. A byte-order mark,
a bare CR (not followed by LF) and a NUL byte are errors. Line endings are LF or CRLF; a CRLF
counts as one newline. Whitespace outside comments and strings is ASCII space, tab, LF and
CRLF. Source digests are computed over the original bytes; nothing is normalized.

**Comments.** `// line`; `/* block */`, which nests; `/// doc`, recognized before `//`, which
attaches to the next item in the same file across whitespace only. An unterminated block
comment or string, and a malformed escape, are diagnosed at the opening of the comment or
literal.

**Identifiers.** `[A-Za-z_][A-Za-z0-9_]*`, taken as the longest match, and not a reserved
word. (Unicode identifiers: [future].)

**Reserved words** — never identifiers:

- keywords: `as assert assume axiom by const decreases else ensures enum example exists false
  fn forall ghost if in invariant lemma let match mod mut old proof pub requires result return
  self spec struct true type unreachable use uses where while`;
- type and constructor names: `bool i8 i16 i32 i64 u8 u16 u32 u64 usize int nat Option Seq
  Some None`;
- the single identifier `_`;
- reserved for future use: `break continue extern for impl loop partial trait trusted isize
  i128 u128 char str f32 f64`.

`result` and `old` are meaningful only in specification contexts, and `self` only in a
refinement predicate. **Contextual words** are ordinary identifiers except in the one position
that gives them meaning: the hint names `auto arith bits compute unfold` after `by`; effect
names after `uses`; the attribute names and arguments `derive`, `Copy`, `test`, `inline`,
`always`; `MIN` and `MAX` after
`IntType ::`; and the built-in operation names `len update subrange push concat empty` in the
postfix productions of §2.1.

**Integer literals.** Decimal `1_000`, hex `0xFF`, octal `0o17`, binary `0b1010`, with an
optional contiguous type suffix (`42u8`, `7usize`). At least one digit follows a radix prefix;
`_` occurs only between two digits of the selected radix; a digit outside the radix or an
unknown suffix makes the whole run one malformed literal.

**Other literals.** `true`, `false`; string literals `"..."` with escapes `\n \r \t \\ \" \0
\xHH`. A string literal denotes a byte sequence: source characters contribute their UTF-8
bytes, `\xHH` one byte, `\0` a zero byte. String literals occur only as the argument of
`print_str`. A raw line break inside a literal contributes its bytes (a CRLF contributes
two); the formatter never changes a string literal.

A contiguous `b"…"` is a byte array literal of type `[u8; N]`, where `N` is the decoded
byte length (at most 65535). Its contents use the same UTF-8 and escape rules, with no
terminator. It can appear in executable expressions, constants, and specifications.

**Doc comments.** Every line comment that begins with `///` is a doc comment, a `////…`
line included. A doc comment attaches to the item that follows it across whitespace only —
also when it stands between an item's attributes and its keyword; one that is followed by
no item is an ordinary comment.

**Nesting limit.** Syntactic nesting deeper than 64 levels — each operator of a chain
counts one level — is refused, so that no input can exhaust the stack of the parser or of
any later recursive pass.

**Punctuation**, by longest match, so that each of `<==>`, `==>`, `<<=`, `>>=`, `<<%`, `=>`,
`::`, `..` is recognized before any of its proper prefixes:

`+ - * / % +% -% *% & | ^ ! << >> <<% && || == != < <= > >= ==> <==> = += -= *= /= %= &= |= ^=
<<= >>= -> => . .. , ; : :: ( ) [ ] { } #`

`as%` is one token: the whole word `as` immediately followed by `%`. `as %`, `<< %` and
compound assignments of the `%`-suffixed operators do not exist.

In a **type position** (after `:` in a binding, parameter or field, after `->`, after `as` /
`as%`, and inside `<…>` of a type), `<` opens type arguments only after `Option` and `Seq`,
and a closing `>` is consumed one character at a time: `>>`, `>=` and `>>=` are split and the
remainder is returned to the lexer. Expressions have no generic-argument syntax.

## 2. Grammar [0.1]

```ebnf
File        ::= Item*
Item        ::= Attr* 'pub'? ( Fn | SpecFn | Lemma | Axiom | Struct | Enum | TypeAlias | Const )
              | Example | Use | Mod
Attr        ::= '#' '[' Ident ( '(' Ident ( ',' Ident )* ')' )? ']'      -- derive(Copy), test, inline(always)
Mod         ::= 'mod' Ident ';'
Use         ::= 'use' Ident '::' Ident ';'
Path        ::= Ident ( '::' Ident )?

Fn          ::= 'fn' Ident '(' Params? ')' ( '->' Type )? FnClause* ( Block | ';' )
SpecFn      ::= 'spec' 'fn' Ident '(' Params? ')' '->' Type SpecFnClause* SpecBlock
Lemma       ::= 'lemma' Ident '(' Params? ')' LemmaClause* ProofBlock
Axiom       ::= 'axiom' Ident '(' Params? ')' AxiomClause* ';'
Example     ::= 'example' Path '(' ( ExArg ( ',' ExArg )* ','? )? ')'
                ( ( '==' | '!=' ) SpecExpr )? ';'
ExArg       ::= SpecExpr ( '=>' SpecExpr )?         -- `before => after` for a &mut parameter
Params      ::= Param ( ',' Param )* ','?
Param       ::= 'ghost'? Ident ':' Type

FnClause    ::= Requires | Ensures | Decreases | Uses
SpecFnClause::= Requires | Decreases
LemmaClause ::= Requires | Ensures | Decreases
AxiomClause ::= Requires | Ensures
Requires    ::= 'requires' SpecExpr
Ensures     ::= 'ensures' SpecExpr
Decreases   ::= 'decreases' SpecExpr ( ',' SpecExpr )*
Uses        ::= 'uses' Ident ( ',' Ident )*

Struct      ::= 'struct' Ident '{' ( Field ( ',' Field )* ','? )? '}'
Field       ::= 'pub'? Ident ':' Type
Enum        ::= 'enum' Ident '{' Ident ( ',' Ident )* ','? '}'           -- fieldless in 0.1
TypeAlias   ::= 'type' Ident '=' Type ( 'where' SpecExpr )? ';'
Const       ::= 'const' Ident ':' Type '=' Expr ';'

Type        ::= 'bool' | IntType | '(' ')'
              | '[' Type ';' Expr ']'                 -- array; length a constant expression
              | '&' 'mut'? Type                       -- reference (exec parameters only)
              | '&' 'mut'? '[' Type ']'               -- slice reference (exec parameters only)
              | 'Option' '<' Type '>'
              | 'int' | 'nat' | 'Seq' '<' Type '>'    -- specification-only types
              | Path
IntType     ::= 'i8' | 'i16' | 'i32' | 'i64' | 'u8' | 'u16' | 'u32' | 'u64' | 'usize'

Block       ::= '{' Stmt* Expr? '}'
Stmt        ::= 'ghost'? 'let' 'mut'? Ident ( ':' Type )? '=' Expr ';'
              | Expr AssignOp Expr ';'                 -- left operand: a writable place
              | Expr ';'
              | If | Match | Block                     -- only where §2.3 allows omitting ';'
              | While
              | 'return' Expr? ';'
              | ProofStmt
              | 'proof' ProofBlock
AssignOp    ::= '=' | '+=' | '-=' | '*=' | '/=' | '%=' | '&=' | '|=' | '^=' | '<<=' | '>>='

If          ::= 'if' Cond Block ( 'else' ( If | Block ) )?
Match       ::= 'match' Cond '{' Arm* '}'
Arm         ::= Pattern '=>' Expr ','?                 -- comma rule in §2.3
While       ::= ( '#' '[' 'unroll' ']' )? 'while' Cond LoopClause* Block
LoopClause  ::= 'invariant' SpecExpr | Decreases
Cond        ::= Expr                                   -- parsed under the restriction of §2.4

Pattern     ::= '_' | 'Some' '(' ( Ident | '_' ) ')' | 'None'
              | Ident '::' Ident                       -- enum variant
              | '-'? IntLiteral | 'true' | 'false'

SpecBlock   ::= '{' ( 'let' Ident ( ':' Type )? '=' SpecExpr ';' )* SpecExpr '}'

ProofBlock  ::= '{' ProofStep* '}'
ProofStep   ::= ProofStmt
              | 'let' Ident ( ':' Type )? '=' SpecExpr ';'
              | Path '(' ( SpecExpr ( ',' SpecExpr )* ','? )? ')' ';'    -- lemma or axiom call
              | ProofIf
              | 'match' SpecExpr '{' ( Pattern '=>' ProofBlock ','? )* '}'
ProofIf     ::= 'if' SpecExpr ProofBlock ( 'else' ( ProofIf | ProofBlock ) )?
ProofStmt   ::= 'assert' SpecExpr ( 'by' Hint )? ';'
              | 'assume' SpecExpr ';'
Hint        ::= 'auto' | 'arith' | 'bits' | 'compute'
              | 'unfold' '(' Path ( ',' Path )* ')'
              | ProofBlock
```

### 2.1 Expressions and precedence

From lowest to highest binding. `SpecExpr` is `Expr` parsed in a *specification context*
(§2.2); rows marked ✦ exist only there.

| Level | Operators | Associativity |
| --- | --- | --- |
| 1 ✦ | `forall \|binders\| e`, `exists \|binders\| e` | prefix; the body extends to the enclosing expression's delimiter, including `by` |
| 2 ✦ | `<==>` | none; a chain of `<==>` is an error |
| 3 ✦ | `==>` | right |
| 4 | `\|\|` | left |
| 5 | `&&` | left |
| 6 | `== != < <= > >=` | exec: none. Spec: one comparison chain (below) |
| 7 | `\|` | left |
| 8 | `^` | left |
| 9 | `&` | left |
| 10 | `<< >> <<%` | left |
| 11 | `+ - +% -%` | left |
| 12 | `* / % *%` | left |
| 13 | `as T`, `as% T` | left |
| 14 | unary `-` `!` | prefix |
| 15 | postfix (below) | left |

```ebnf
Primary     ::= IntLiteral | 'true' | 'false' | StringLiteral | ByteStringLiteral
              | Path                                           -- variable, constant, enum variant
              | Call
              | IntType '::' ( 'MIN' | 'MAX' )
              | '(' ')' | '(' Expr ')'
              | '[' ( Expr ( ',' Expr )* ','? )? ']' | '[' Expr ';' Expr ']'
              | Path '{' ( Ident ':' Expr ( ',' Ident ':' Expr )* ','? )? '}'   -- struct literal
              | 'Some' '(' Expr ')' | 'None'
              | If | Match | Block | 'unreachable'
              | 'old' '(' SpecExpr ')' | 'result' | 'self'     -- ✦
              | 'Seq' '::' 'empty' '(' ')'                     -- ✦
Postfix     ::= Primary Suffix*
Suffix      ::= '.' Ident                                      -- field
              | '[' Expr ']'                                   -- index
              | '.' 'len' '(' ')'
              | '.' 'update' '(' Expr ',' Expr ')'             -- ✦
              | '.' 'subrange' '(' Expr ',' Expr ')'           -- ✦
              | '.' 'push' '(' Expr ')'                        -- ✦
              | '.' 'concat' '(' Expr ')'                      -- ✦
Call        ::= Path '(' ( Arg ( ',' Arg )* ','? )? ')'        -- no function values in 0.1
Arg         ::= Expr | '&' 'mut'? Expr                         -- borrow: only here, operand a place

Binders     ::= Binder ( ',' Binder )*
Binder      ::= Ident ':' Type                 -- forall |i: int| …
              | Ident 'in' Expr '..' Expr      -- forall |i in a..b| …   (bounded; half-open)
```

**Comparison chains.** In a specification context a run `e₀ op₁ e₁ … opₙ eₙ` of comparison
operators is one node: each adjacent pair is type-checked, each operand is bound once, and
the chain means the left-to-right conjunction `e₀ op₁ e₁ && … && eₙ₋₁ opₙ eₙ`. Comparing the
Boolean result of a comparison needs explicit parentheses. In an executable context an
unparenthesised expression with more than one comparison operator is an error.

**Quantifier binders.** In `|i in a..b|`, the lower endpoint extends to the first `..` at the
same nesting depth and the upper endpoint to the first `,` or single `|` at the same depth; a
bitwise-or inside an endpoint must be parenthesised. `||` is always one token. Earlier
binders are in scope in later endpoints; a binder is not in scope in its own endpoints. Names
in one binder list are distinct.

The struct-literal fields may be written in any order and all are required. `T::MIN` /
`T::MAX` work for every machine integer type although `T` is not an identifier.

### 2.2 Contexts

Every expression is in exactly one context:

- **Specification context**: the operand of `requires`, `ensures`, `invariant`, `decreases`,
  `assert`, `assume`, `where`; a `SpecBlock`; a `ProofBlock`; the initializer of a
  `ghost let`; an `example`.
- **Executable context**: everything else.

The context is determined syntactically, with one exception: a call argument is parsed
context-neutrally and takes its context from the formal it is resolved against — an argument
for a `ghost` parameter, and every argument of a spec function, lemma or axiom, is a
specification expression. The parser therefore accepts specification-only syntax inside any
call argument, and the front end rejects it where the formal is not `ghost`. `ghost` is
meaningful only on a parameter of an exec function; on a parameter of a spec function, lemma
or axiom it is an error.

What the parser decides and what is left to the front end: the parser enforces which items
each file role admits and which clauses each item kind takes (at most one `uses` and one
`decreases`), effect and attribute names and placement, `result` only in the `ensures` of an
exec function and never inside `old`, `self` only in a `where` predicate, reference types
only as the outermost type of an exec parameter, the syntactic form of places, string
literals only as the argument of `print_str`, distinct binder names, and the immutability
of ghost and proof bindings. The front end decides everything that needs names or types:
that only the root module declares modules, the shape of a `#[test]` function, eligibility
for `#[derive(Copy)]`, example arity, `result` in a unit function, casts in specifications,
and all typing.

The outline's quantifier form `forall i in 0..n: P` is replaced by `forall |i in 0..n| P`: the
`:` form cannot be parsed unambiguously next to typed binders, and the closure-like form is
already familiar to Rust and Verus users. The outline's `terminates` clause is dropped:
totality is the default and needs no keyword.

### 2.3 Statements, tails and arms

- An expression followed by `;` is evaluated and its value discarded. An expression without
  `;` immediately before the closing `}` is the block's **tail** and gives its value.
- In a non-final position, only a complete `if`, `match` or block expression may omit `;`,
  and then its normal value must be `()`. `while` is a statement.
- `if` without `else` has type `()`. A branch that always returns or faults has no normal
  result to unify with the others.
- A block's value is its tail, or `()`.
- A `match` arm is one pattern, `=>`, one expression. A comma is required after an arm whose
  expression is not a block when another arm follows; it may be omitted after a block arm; a
  trailing comma is allowed. An arm whose body is an assignment or a `return` needs a block.
- Patterns: literals compatible with the scrutinee type, qualified enum variants, `None`,
  `Some(name)`, `Some(_)`, and `_` as the final arm only. Duplicate and unreachable arms are
  errors. `_` matches the complement of all preceding arms. A `match` MUST be exhaustive over
  the scrutinee's base type. A payload binder is scoped to its arm.
- Assignment is a statement, not an expression; its left operand must be a writable place
  (§4.4). Parentheses do not make a place: `(x) = 1;` is an error.
- A statement-position expression is parsed through its infix and postfix continuations, so
  `if c { a } else { b } - 1;` is one expression statement; `;` may be omitted only when the
  outermost node is the `if`, `match` or block. A match-arm body that *begins* with `{` is
  exactly that block, with no continuation. There is no empty statement.
- An `if` without `else` in a specification is an error: a specification conditional has a
  value.
- A value that is discarded is still evaluated: a pending operation may fault, and a
  discarded move still moves.

### 2.4 Clauses and conditions

A contract or loop clause takes one complete expression. So that the `{` which follows a
condition or the last clause is unambiguous, a `Cond` and every clause expression are parsed
with **struct literals disallowed in undelimited position**: the restriction propagates
through the operands of prefix, infix and postfix operators, and is lifted inside parentheses,
call arguments, index brackets, array literals and the braces of `if`, `match` and blocks.
`if` and `match` consume their own braces (so `ensures match result { … }` is well-formed). A
block used as a whole condition or clause operand must be parenthesised. Only once the
expression is complete does a following clause keyword, `{` or `;` end the clause.

An item has at most one `uses` clause and at most one `decreases` clause; `requires` and
`ensures` may repeat and are ordered. Empty `decreases` tuples and duplicate effects are
errors.

## 3. Types

| Type | Values | 0.1 |
| --- | --- | --- |
| `bool` | `true`, `false` | yes |
| `u8 u16 u32 u64 usize`, `i8 i16 i32 i64` | integers in `[0, 2^N)` / `[-2^(N-1), 2^(N-1))`, two's complement; `usize` is 64-bit on every 0.1 target | yes |
| `()` | unit | yes |
| `[T; N]` | arrays of exactly N elements; `T` a scalar; `0 ≤ N ≤ 65535` | yes |
| `struct` | named product; fields are scalars, arrays of scalars and structs; may be empty | yes |
| `enum` | fieldless enumeration, at least one variant | yes |
| `Option<T>` | `Some(v)` or `None`; `T` any executable Copy value type | yes |
| `&T`, `&mut T`, `&[T]`, `&mut [T]` | shared / exclusive reference; slice reference with scalar elements | exec parameters only (§4.3) |

A **scalar** is `bool`, a machine integer, a fieldless enum, or a refinement alias of one of
those.

Rules of type formation:

- `type A = T;` is a transparent alias. `type A = T where φ;` is a *refinement alias*
  (ch. 02 §7); `T` must be a scalar in 0.1. A refinement keeps its identity wherever a value
  of it can be written.
- By-value recursive struct layouts are errors, as are cycles through aliases, constants,
  array lengths and refinement predicates.
- An array length is a constant expression (§3.2) of type `usize` in `0..=65535`.
- `()` and `Option` are not field or element types. References, slices and specification
  types (`int`, `nat`, `Seq`) never occur in an exec local, field, element or return type; a
  reference type is only the outermost type of an exec parameter.
- A spec function or lemma that observes an array or slice takes a `Seq<T>` parameter.

**Literals and inference.** Unsuffixed integer literals are inferred bidirectionally from
context; with no constraint they are `i32` in executable contexts and `int` in specification
contexts. A literal MUST be in the range of its type; a negative literal is range-checked
with its sign, so `-128i8` is expressible, while unary minus on a non-literal is the checked
operator. `None`, `[]` and `Seq::empty()` take their element type from the expected type, and
are errors where none is available. There are **no implicit conversions between machine
integer types** in executable contexts, and casts are integer-to-integer only: the target
of `as` / `as%` is a plain machine integer type, never a refinement alias, and a refined
operand is weakened first.

Inference is **local to one expression**: `let x = 1;` binds an `i32` whatever later
statements do with `x`, so a literal meant at another type is written with a suffix or an
annotation. In a specification, an untyped literal in `==` / `!=` takes the other operand's
type (so `x == 300` with `x: u8` is a literal-range error), and `int` in arithmetic and
ordered comparisons; a negative literal where `nat` is expected is an `int` literal under a
coercion — an obligation, not a compile-time error. The branches of an `if` or `match`
expression unify to the expected type, or to the first branch whose type is fixed; there is
no widening between branches.

**Equality.** `==` and `!=` are structural and defined on two operands of the same type:
`()`, `bool`, machine integers, enums, arrays, structs and `Option` (comparing only active
payloads), and in specifications also sequences and mathematical integers. In a
specification, `==` and `!=` between integer-like scalars of different types compare them as
`int`: exactly the operands whose type differs from `int` are lifted (ch. 02 §2.1). In executable
code the operands must be of a Copy type. Ordered comparisons are numeric. Source types stay distinct even where their logical carriers
coincide: there is no implicit element-wise conversion between `Seq<u64>` and `Seq<int>`.

[future] `isize`, 128-bit integers, tuples, enums with payloads, `Result`, user-defined
generics, traits with laws, methods and `impl` blocks, closures and function types, `char`,
`str`, floating point, heap types (`Box`, `Vec`, `String`), raw pointers with ghost
permissions, lifetimes and first-class references, struct invariants, concurrency types.

### 3.1 Copy and move [0.1]

A type is **Copy** if it is `bool`, a machine integer, `()`, a fieldless enum, a refinement
alias, an `Option` or array of Copy elements, or a struct declared with `#[derive(Copy)]`
whose fields are all Copy. `#[derive(Copy)]` on a struct with a non-Copy field is an error.

Using a whole local variable of a non-Copy type as an rvalue **moves** it: the variable
becomes uninitialized, and a later use on any reachable path is a compile-time error until it
is assigned as a whole again. Reading a Copy field or element, observing a length, any use in
a specification and taking a ghost snapshot never move the containing value. A value MUST NOT
be moved out of a field, an element or a reference parameter. A store to a field or element
requires an initialized root. Every local MUST be definitely initialized before use;
initialization at a control-flow join is the intersection over the incoming normal edges.

Local names may be shadowed lexically; each binding is a fresh variable.

### 3.2 Constant expressions [0.1]

`const` initializers and array lengths are **constant expressions**: typed literals, pure
constructors (array, struct, `Some`, `None`, enum variants), other constants, the
arithmetic, bitwise, comparison and logical operators, casts, projections, indexing,
`len()`, `T::MIN` / `T::MAX`, `if` / `match` with constant conditions, and blocks consisting
of a tail only. No calls, no statements, no bindings (so no `Some(x)` pattern), no I/O, no
mutable storage. Constants may be defined in any order: they are evaluated on demand, and a
cycle through constants, aliases, array lengths or refinement predicates is an error. An
untaken branch and a short-circuited operand are type-checked but not evaluated; evaluating
`unreachable` is a domain error. They are evaluated at
compile time with arbitrary-precision intermediates and each operator's domain check; a
domain failure is an error at the source span. Where a value enters a refined type during
that evaluation, the refinement predicate is evaluated as well, and a false one is likewise
a compile-time error — so a `const` declaration raises no proof obligation (ch. 02 §7).
Constants are inlined at their uses. A use takes the expected type when that is an aggregate
of the same erased shape; otherwise it has the erased natural type (a `const PS: [Pct; 2]`
used with no expected type is a `[u8; 2]`). A scalar use is the base literal, under an
ordinary coercion where a refinement is expected.

## 4. Ownership, borrowing and places

### 4.1 Model

Makoto adopts Rust's discipline: every value has one owner; at any program point a place is
either unborrowed, borrowed shared by any number of references, or borrowed exclusively by
exactly one. The checker is named Shimenawa. Violations are compile-time errors, not proof
obligations.

What this discipline buys for verification is that **executable code has a purely functional
meaning**: because an exclusive borrow has no aliases, mutation through it is equivalent to
passing a value in and getting an updated value back, and a call can change nothing except
the referents of its `&mut` arguments.

### 4.2 Full language [future]

First-class references with lifetime parameters, stored in data structures and returned from
functions, with non-lexical lifetimes as in Rust. In verification a mutable borrow is modelled
by a *prophecy* — a pair of the current value and the final value the borrow will have when it
expires — following RustHornBelt. The 0.1 rules are the special case in which every borrow
expires when the call that created it returns, so no prophecy variable is ever observable.

### 4.3 Call-scoped loans [0.1]

1. A reference type may appear **only as the type of an exec function parameter**. It MUST
   NOT appear in a return type, local binding, struct field, array element or `Option`.
2. A reference is created only in a call's argument list, by a borrow `&p` or `&mut p`,
   or by the checked-native byte allocation in §6.4.
   Forwarding a reference parameter `r` is the borrow `&r` or `&mut r` (a `&mut` parameter
   may also be lent shared; a `&` parameter only shared). A bare `r` in argument position is
   a use of the referent's value.
3. A **borrowable place** `p` is a local variable followed by zero or more field selections
   (`x`, `x.f`, `x.f.g`), or a reference parameter followed by zero or more field selections.
   Elements `a[i]` and subslices are not borrowable in 0.1. `&mut p` requires `p` to be
   writable (§4.4) and its root definitely initialized; a shared referent can only be lent
   shared — shared access never yields writable provenance.
4. The **root** of a place is its variable. Loans are taken at call entry, after all value
   arguments have been evaluated. Within one argument list, including every nested
   sub-expression of every argument:
   for each borrow occurrence, all *other* accesses to its root are inspected — the
   acquisition being checked is itself one occurrence, and is not in conflict with itself:
   - a shared borrow is incompatible with a write, a move or an exclusive borrow of its
     root;
   - an exclusive borrow is incompatible with every other access to its root;
   - a move is incompatible with every other occurrence of its root.

   Any number of shared borrows and reads of one root may coexist. (To pass a scalar read
   from a root that is also lent exclusively, copy it to a local first.) A local mentioned
   by a ghost argument outside `old(·)` is treated like a **shared borrow** of its root: it
   is incompatible with a write, a move or an exclusive borrow of that root anywhere else in
   the argument list. Ghost arguments are evaluated at call entry, after every value
   argument; this rule guarantees that the value they observe is the value the source shows
   at the call.
5. A loan ends when the call returns.
6. **Typing of loans.** Writability and initialization are properties of the root; the type
   that is compared with the parameter's referent type is that of the **entire borrowed
   place** — for `&mut s.balance`, the type of the field, not of `s`. The referent of a
   `&mut` argument MUST have exactly the parameter's referent type, refinements included
   (mutable referents are invariant): a place of type
   `Percentage` cannot be lent as `&mut u8`, nor the reverse. A shared loan may be weakened
   from a refined type to its base. An array coerces to a slice at a borrow site — `&a` /
   `&mut a` with `a: [T; N]` where `&[T]` / `&mut [T]` is expected — with exactly the same
   element type and with length `N`. A slice denotes the whole array or byte allocation.
7. Reference parameters are accessed transparently: for `r: &T` or `r: &mut T`, the
   expression `r` denotes the referent; `r.f`, `r[i]`, `r.len()` work as on the value; for
   `r: &mut T`, `r = e`, `r.f = e` and `r[i] = e` assign through the reference. A slice
   referent cannot be assigned as a whole (`r = e` with `r: &mut [T]` is an error): its
   elements can be written and it can be forwarded. There is no explicit dereference operator
   in 0.1.

**Entry-frame invariant.** These rules establish, at every call, that each exclusive referent
is disjoint from the storage of every other argument, and that referents outlive the call.
Every function body is checked assuming that invariant of its own frame, and `main` has no
parameters, so it holds of every frame of an execution. (An external caller would have to
establish it at the ABI boundary; there is none in 0.1.)

Whole-root exclusion is deliberately coarser than Rust's field-sensitive rule: it gives a
decidable alias check and a one-line substitution rule for verification.

### 4.4 Writable places [0.1]

A place is **writable** if its root is a local declared `let mut` or a `&mut` parameter.
By-value parameters and shared-reference parameters are immutable bindings; to change an
owned argument, move it into a `let mut`.

## 5. Effects, capabilities and totality

### 5.1 Effects

A function's **effect set** is declared with `uses`; the default is the empty set. Writing
through a `&mut` parameter is not an effect: the parameter's type already is the permission,
and the absence of any other mutation follows from ownership.

| Effect | Meaning | 0.1 |
| --- | --- | --- |
| `io` | console byte input and console output | yes |
| `alloc` | heap allocation | future |
| `fs`, `net`, `time`, `rand`, `env` | filesystem, network, clocks, entropy, process environment | future |
| `thread` | spawn or synchronise threads | future |
| `ffi` | call `extern` functions | future |
| `hw` | memory-mapped I/O, privileged instructions | future |

Rule: for every call, `effects(callee) ⊆ effects(caller)`. `spec fn`, `lemma` and `axiom`
items have no effects and take no `uses` clause. There is no effect inference across function
boundaries: signatures are the contract.

[future] Effect polymorphism over function-typed parameters, by rank-one effect variables.

### 5.2 Capabilities

The manifest's `[capabilities]` table (ch. 05 §3) is the upper bound on the effects that may
appear anywhere in the package. Missing entries mean denied. Komainu checks **every**
package-defined function — private functions and tests included — against the ceiling, and
reports separately the declared grant, the effects that occur statically, and those
reachable from the entry point. The predefined console intrinsics do not by their existence
use a capability: their effect is charged at call sites. With local source dependencies, a function's effect set must fit the ceiling of
*every* package above it in the dependency graph: a dependency cannot obtain an effect
through an intermediary whose own consumer denied it.

### 5.3 Totality

**Every 0.1 function is total**: under its precondition it terminates without fault.
Termination is a judgment, not an effect, so that no effect union can silently weaken a
caller's progress guarantee. Every `while` loop MUST carry a `decreases` measure. The call
graph MUST be acyclic except for direct self-recursion, which MUST carry a `decreases`
measure (ch. 04 §2.7). Cycles through helper functions, lemmas or specification
dependencies are rejected.

[future] `partial fn`: a function that promises safety of every finite execution prefix and
its postcondition on return, but not termination. Callers of a partial function must be
partial. Liveness of reactive programs needs separate theorems with explicit fairness
assumptions.

## 6. Dynamic semantics [0.1]

Evaluation is strict, left to right, including argument lists, binary operands and the
elements of array literals. `&&` and `||` short-circuit. The semantics is defined on Makoto
Core (chapter 03); this section states it for the surface language.

A program state in which an operation is applied outside its domain is a **fault**.
Compiler acceptance proves fault freedom relative to the trusted base (ch. 00, G-Core).
The checked back end and reference interpreter diagnose faults if execution reaches one.

### 6.1 Integer operations

For operands of machine type *T* of width *N* with range `[min, max]`, writing ⟦x⟧ for the
mathematical value:

| Operation | Result | Domain (else fault) |
| --- | --- | --- |
| `a + b`, `a - b`, `a * b`, `-a` | exact mathematical result | result ∈ `[min, max]` |
| `a / b` | quotient truncated toward zero | `b ≠ 0`, and for signed *T* not (`a = min` ∧ `b = -1`) |
| `a % b` | `a − (a / b)·b`; has the sign of `a` (`-7 % 3 == -1`) | same as `/` |
| `a << k` | ⟦a⟧ · 2^k | `k < N` and result ∈ `[min, max]` |
| `a >> k` | ⌊⟦a⟧ / 2^k⌋ (zero-fill for unsigned, sign-extending for signed) | `k < N` |
| `a +% b`, `a -% b`, `a *% b` | exact result modulo 2^N, reinterpreted in *T* | always defined |
| `a <<% k` | bits shifted left, high bits discarded | `k < N` |
| `a & b`, `a \| b`, `a ^ b`, `!a` | bitwise on the N-bit two's-complement representation | always defined |
| `e as U` | same mathematical value | ⟦e⟧ ∈ range of `U` |
| `e as% U` | ⟦e⟧ modulo 2^M reinterpreted in `U` (M = width of `U`) | always defined |
| comparisons | on mathematical values | both operands the same type |

Both operands of a binary arithmetic or bitwise operator MUST have the same machine type. A
shift amount `k` MUST have type `u32`. Unary `-` is defined on signed types only. `!` on
`bool` is logical negation, a different operator from the bitwise complement of a word.

Executable `/` and `%` are **truncating** and are a different pair of operators from the
Euclidean `/` and `%` of specifications (ch. 02 §2.1): for `-7` and `3` the executable
quotient and remainder are `(-2, -1)` and the mathematical pair is `(-3, 2)`. Neither is ever
rewritten into the other without a proved side condition.

The principle: **every default operator is exact, or it is an obligation.** Loss of
information is always spelled with `%`. This departs from Rust in two places: `as` between
integer types is value-preserving (Rust's truncates silently), and `<<` may not shift bits
out (Rust's does).

### 6.2 Aggregates, places and assignment

- `a[i]` requires `i: usize` and `i < a.len()`.
- Struct, array and `Option` values are immutable trees; assignment to a field or element
  place replaces that component of the owning variable.
- **Assignment order.** For `p = e`: the index operands of `p` are evaluated left to right,
  each exactly once, and **bounds-checked before `e` is evaluated**; then `e` is evaluated
  once; then the component at the saved path is replaced, in the root as it is after `e`.
  A bounds fault therefore precedes every effect of the right-hand side: on a one-element
  array, `a[1] = { print_bool(true); 0u8 };` faults without printing. For a compound
  assignment `p op= e`, the old component is loaded once after the bounds checks and before
  `e` is evaluated, and the result is the checked operator applied to the loaded value and
  `e`.
- Struct-literal field initializers are evaluated in textual order. In `[e; N]`, `e` is
  evaluated exactly once, including when `N = 0`.
- `match` MUST be exhaustive; exhaustiveness is checked by the type checker, not proved.
- `unreachable` is an expression of any type whose evaluation is a fault.

### 6.3 Control flow

`if`, `match`, `while`, `return`. A function whose return type is not `()` MUST end every
path with a `return` or a tail expression; fall-through off the end of a body returns `()`
and is permitted only for unit functions. A statement that no path can reach — because every
path before it returns or evaluates `unreachable` — is an error. A call that takes a `&mut` argument MUST be an
expression statement or the entire right-hand side of a `let` or assignment, so that the
order of its effect relative to sibling operands is never in question; in `p = f(&mut x)`
the call and its write-back complete before the assignment to `p`. "Assignment" includes
compound assignment, and such a position extends through parentheses, block tails and the
branches of an `if` or `match` that is itself in such a position; anywhere else the call is
an error.

Unreachable code is: a statement or block tail after a statement that never completes
normally; an operand after an operand that never completes; the branches of an `if` or
`match` whose condition or scrutinee never completes; and a non-empty body of a `while`
whose head never completes.

Evaluation is strictly left to right also where an operand is a plain variable: when a later
sibling operand may write a local — by an assignment or a `&mut` loan anywhere inside it —
the earlier operand's value is captured first, so `x + { x = 10; 1 }` uses the old `x`.
A field or element read of a value that is not a place (`f().x`) binds the value first.

### 6.4 Built-in operations

`len()` on arrays and slices (type `usize`). Console output, all `uses io`, appends bytes to
the program's output stream, exactly:

| Intrinsic | Bytes appended |
| --- | --- |
| `print_int(i64)`, `print_uint(u64)` | the minimal base-10 ASCII representation, with a leading `-` for negatives |
| `print_bool(bool)` | `true` or `false` |
| `print_str("literal")` | the literal's bytes (§1) |
| `println()` | the single byte `0x0A`, followed by a stream flush |

There are no implicit spaces or newlines and no locale dependence.

`read_byte() -> Option<u8>` uses `io`. In Core each call consumes the next response
from the input stream: `Some(byte)` for a byte or `None` for clean EOF. Proofs cover
every sequence of such responses. At runtime the call waits for input, and a host
read failure terminates execution with a diagnostic. Native correspondence relies
on `E-INPUT` for packages that call `read_byte` (ch. 00 §4.2).

#### Native host I/O implementation

The compiler implements `os_wipe(buf: &mut [u8]) -> i64` under `uses io`. It
writes zero to every byte and returns zero, including for an empty slice. The
native implementation uses volatile byte stores. The source guarantee covers
the supplied buffer. Copies made elsewhere have their own lifetimes.

The arm64 macOS back end implements the following additional host calls under `uses io`.
They operate on files and sockets with the OS permissions of the process. The
interpreter diagnoses a call to the native host. Ukehi refuses these effects
during compilation pending a proof model. Every call returns `i64`. Errors are negative system
error codes. Inputs denoted `bytes` are shared `&[u8]` borrows and outputs are
`&mut [u8]`. Explicit span lengths, offsets and indices have type `usize`.

| Operation | Result on success |
| --- | --- |
| `os_arg(i, out)` | Byte length of argument `i`, including the executable at index zero. |
| `os_open(path, length, mode: u8)` | Positive handle. Mode 0 opens a regular file for reading, 1 creates a new 0600 file exclusively, 2 opens a directory, 3 creates or opens a 0600 regular file with an exclusive nonblocking writer lock, 4 opens an existing owner-only regular file for reading, and 5 exclusively creates a 0600 regular file for reading and writing. The final path component must be free of symlinks. |
| `os_read_at(handle, out, start, n, position)` | Read from a regular file at an explicit byte offset without changing its sequential position. All offsets and counts are checked. |
| `os_read(handle, out, start, n)`, `os_write(handle, bytes, start, n)` | Transferred count. Reads can return zero for EOF. The caller handles short transfers. |
| `os_sync(handle)`, `os_close(handle)` | Zero after syncing a file/directory or closing a handle. Closing releases locks. |
| `os_mkdir(path, length)`, `os_unlink(path, length)`, `os_link(src, nsrc, dst, ndst)` | Zero. Directories are created with mode 0700. A hard link fails if its destination exists. |
| `os_file_snapshot(file, out)` | Writes 64 bytes packing device, inode, link count, size, mtime seconds/nanoseconds and ctime seconds/nanoseconds as eight little-endian 64-bit words. Seconds use signed two’s-complement bits. Returns 64 on success. Failure preserves the buffer. |
| `os_dir_next(dir, out)` | Name length, excluding dot and dot-dot. Zero at end of directory. |
| `os_random(out, n)`, `os_sleep_ms(ms: u32)` | Zero after filling the requested prefix from the OS random source or sleeping. |
| `os_steady_ms()`, `os_unix_seconds()` | Monotonic milliseconds or wall-clock Unix seconds. |
| `os_connect(host, n, port: u16, timeout_ms: u32)` | Connected TCP handle. The timeout bounds address connection attempts after resolution, and individual socket read/write waits. |
| `os_tls_connect(handle, host, n, alpn, alpn_len)` | Zero after upgrading the existing socket to TLS 1.3 and confirming the exact ALPN. The connection timeout bounds the whole TLS handshake. A failed upgrade closes the socket. |
| `os_tls_verified(handle, host, n, alpn, alpn_len)` | TLS 1.3 with the OpenSSL trust store (below) and DNS name or IP address verification. When the server selects ALPN it must match the requested protocol. Failure closes the socket. |
| `os_tls_peer_der(handle, out)` | Encoded byte length of the TLS peer's X.509 leaf. This TLS mode uses application-layer identity authentication. Callers must bind the DER leaf to a trusted application peer before accepting application messages. |

Native crypto provides X25519, ML-KEM-768 seed expansion and decapsulation,
context-bound ML-DSA-65 verification, ChaCha20-Poly1305, Argon2id and BLS
signatures. The compiler's typed host table in
`crates/makoto-core/src/host.rs` defines each signature. Cryptographic
operations return the number of output bytes, and ML-DSA verification returns
one for a valid signature and zero for a mismatch.

For internal back-end development, the host runtime uses the Xcode arm64 toolchain. For TLS and
OpenSSL-backed crypto install OpenSSL 3.5 or newer in the Homebrew
`openssl@3` prefix on arm64 macOS (`brew install openssl@3`). For
`os_bls_sign` also build the upstream blst C implementation and set a staging
prefix containing its headers and archive. From a blst source checkout:

```sh
./build.sh
export MAKOTO_BLST_PREFIX="$PWD/stage"
mkdir -p "$MAKOTO_BLST_PREFIX/include" "$MAKOTO_BLST_PREFIX/lib"
cp bindings/blst.h bindings/blst_aux.h "$MAKOTO_BLST_PREFIX/include/"
cp libblst.a "$MAKOTO_BLST_PREFIX/lib/"
```

A checked build links the static archives of these libraries (`lib/libssl.a`,
`lib/libcrypto.a`, `lib/libblst.a`) from copies whose content it has verified, so the
executable has no OpenSSL or blst dynamic library dependency. Kamotsu's plan approval
binds the headers and archives by content, whichever prefix supplied them, and the
SDK headers the host runtime's own sources read (ch. 05 §2.2).

When the executable runs, the host runtime initializes OpenSSL without a configuration
file before any other OpenSSL call. No `openssl.cnf` is read, whatever `OPENSSL_CONF`
names, so no provider module or engine is loaded and no configured TLS policy applies:
the algorithms are those of the default provider built into the linked archive, and
the TLS settings are those of the runtime (D-159).

**The trust store of `os_tls_verified`** is OpenSSL's default certificate store, read
when the operation runs: the certificates in the file the `SSL_CERT_FILE` environment
variable names, else in `cert.pem` in the directory compiled into the linked
`libcrypto` (`/opt/homebrew/etc/openssl@3` for Homebrew's OpenSSL), together with the
hashed certificate directories `SSL_CERT_DIR` names (separated by colons), else `certs`
in that directory. A set-user-ID or set-group-ID process ignores the two variables and
reads the compiled-in locations. The operation trusts no other source: not the macOS
keychain, and no certificate bundled with the toolchain or the program. The store is an input of the
running program, as its peer and the clock are. It is not part of a build or of a plan
digest, and whoever runs the program chooses it (ch. 05 §2.3, D-160).

A caller can give an ordinary function a fresh
zeroed mutable byte slice with `&mut scratch_bytes(CAPACITY)`. The capacity
is a positive compile-time `usize` constant of at most 67,108,864 bytes.
Each such argument owns distinct heap storage until its callee returns,
when the runtime releases it. Allocation failure terminates the native
executable. The callee uses the ordinary slice API and cannot retain the
loan. The compiler verifies the callee’s preconditions using the exact zero-filled entry value,
then uses its proved postconditions and discards the transient buffers at return. The
reference interpreter reports a resource limit when simultaneous scratch loans exceed its workspace budget.

`os_tempfile()` returns a positive handle to an anonymous read/write file
or a negative OS error. Closing the final handle releases its contents.

### 6.5 Program entry

A package defines `fn main()` in the root module with no parameters, no `requires`, and
return type `()` or `u8`. Returning `()` exits with status 0; returning a `u8` exits with
that byte as status. Its effect set MUST be within the manifest's capabilities.

## 7. Modules and packages [0.1]

- A package is a directory with `Kamotsu.toml` and `src/`. A binary uses `src/main.mkt` as its root. Local source libraries use the
  manifest module list from ch. 05 §3.1. Exported native symbols and a C ABI are [future].
- `mod name;` in the root declares a module backed by `src/name.mkt`, optionally accompanied
  by `src/name.spec.mkt` and `src/name.proof.mkt`. All files of a module share one namespace
  (ch. 02 §10). The root module may likewise have `main.spec.mkt` / `main.proof.mkt`.
  The root module is named `main`.
- Items are private to their module unless `pub`. A struct field without `pub` is
  accessible only in the module that defines the struct — in projections, assignments and
  struct literals alike; field visibility is checked during resolution and does not exist
  after it. Other modules refer to `name::item` or import with `use name::item;`. A spec file may `use` only spec-visible names. There are no
  re-exports and no nested modules in 0.1.
- The module dependency graph MUST be acyclic.
- Duplicate definitions, imports, fields, variants and parameter names are errors.
- Eligible structs accept `#[derive(Copy)]`. A parameterless exec function returning
  `()` with no `requires` accepts `#[test]`. A nonrecursive exec function definition
  accepts `#[inline(always)]` to request inlining at its call sites in release code.
  The attribute belongs on the implementation when the function has a separate contract.
  Execution, proof obligations and the public signature are independent of this hint.
  An executable `while` loop accepts one argument-free `#[unroll]` immediately before
  `while`. The hint requests unrolling during release code generation and can be useful
  when the trip count is fixed after inlining. The loop retains its ordinary evaluation
  order, invariants and termination obligations. Every other attribute is an error.
- An exec function has ordered `requires` and `ensures` clauses, at most one `uses` and at
  most one `decreases`. `result` is an error where the function returns `()`.
- The toolchain links local path source libraries as flat modules. A certified release
  covers all modules in the transitive closure of a binary or source library.
- Only files ending in `.mkt` are sources. A `.mkt` file outside `src/` or in a
  subdirectory of it is an error, and so is a module file or companion without a declaration
  in the root module or library manifest. A file with parse errors stops the check
  before resolution.
- An item may not have the name of a console intrinsic.
- `decreases` on a function, lemma or spec function that does not call itself is an error;
  a call cycle through more than one item is "not supported in 0.1: mutual recursion".
- An `example` may also stand in an implementation file; it is then checked like any other
  but is not part of a sealed interface (ch. 02 §10.1).
- A contract declaration and its definition must agree in visibility, parameter names,
  order and modes, and in the resolved parameter and result types (aliases expanded); the
  definition states no clause, `uses` included. `#[test]` may be on either.
