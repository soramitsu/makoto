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
  i128 u128 char str f32 f64`. ([0.2] §8.1 turns some of these into keywords and type
  names.)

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
                ( ( 'admits' | 'forbids' | '==' | '!=' ) SpecExpr )? ';'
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

[0.2] §8 adds 128-bit integers, tuples, enums with payloads, `Result`, generics, traits
with laws, methods, closures and function types, `str` and `String`, `Box`, `Vec`,
`Shared`, struct invariants, and tasks, mutexes and atomics. `isize`, `char`, floating
point, raw pointers and first-class references stay future.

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
ordinary coercion where a refinement is expected. Version 0.2 adds calls to constant
functions (§8.2.1).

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
| `alloc` | heap allocation | 0.2 (§8.11) |
| `fs`, `net`, `time`, `rand`, `env` | filesystem, network, clocks, entropy, process environment | 0.2 (§8.11) |
| `thread` | spawn or synchronise tasks | 0.2 (§8.12) |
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
through an intermediary whose own consumer denied it. [0.2] A function of the `std` the
toolchain carries is checked against a package's ceiling only when a function outside `std`
in that package's closure reaches it by calls (ch. 05 §11.4, D-207).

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
assumptions. [0.2] Defined in §8.13. A call cycle through function values counts as a
cycle (§8.8).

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
on `E-INPUT` for packages that call `read_byte` (ch. 00 §4.2). [0.2] Unlike the host
operations, `read_byte` waits in the C library, not in the task runtime: in a program
with `thread`, a task waiting for input holds its worker thread, so the worker's other
tasks, and the connections a listener accepted on that worker, wait with it. A service
should not keep a task waiting in `read_byte`; a stop request can come from a control
socket or `os_signal_wait` (§6.4).

#### Native host I/O implementation

The compiler implements `os_wipe(buf: &mut [u8]) -> i64` under `uses io`. It
writes zero to every byte and returns zero, including for an empty slice. The
native implementation uses volatile byte stores. The source guarantee covers
the supplied buffer. Copies made elsewhere have their own lifetimes.

The arm64 macOS back end implements the following additional host calls under `uses io`.
They operate on files and sockets with the OS permissions of the process. The
interpreter diagnoses a call to the native host. Ukehi refuses these effects
during compilation pending a proof model. (Ground truth: 0.1 Ukehi refuses every host
operation except `os_wipe` with `U0006`, so no command builds a program that calls one.
[0.2] §8.11 charges each operation to its effect and gives it a trusted contract, after
which Ukehi treats it like any callee and `uses io` no longer covers it. The 0.2 host
runtime also targets Linux, ch. 05 §11.6.) Every call returns `i64`. Errors are negative system
error codes. Inputs denoted `bytes` are shared `&[u8]` borrows and outputs are
`&mut [u8]`. Explicit span lengths, offsets and indices have type `usize`.

| Operation | Result on success |
| --- | --- |
| `os_arg(i, out)` | Byte length of argument `i`, including the executable at index zero. |
| `os_open(path, length, mode: u8)` | Positive handle. Mode 0 opens a regular file for reading, 1 creates a new 0600 file exclusively, 2 opens a directory, 3 creates or opens a 0600 regular file with an exclusive nonblocking writer lock, 4 opens an existing owner-only regular file for reading, and 5 exclusively creates a 0600 regular file for reading and writing. For modes 0 to 5 the final path component must be free of symlinks. [0.2] Mode 6 opens an existing regular file for reading and mode 7 an existing directory, with no symlink in any component: the path must be absolute and canonical (`/` or `/c1/…/ck` with no empty, `.` or `..` component and no trailing slash, else `-EINVAL`), and a symlink anywhere is `-ELOOP` (D-206). Mode 6 refuses any other file type, a FIFO included, with `-EINVAL`, without blocking. |
| `os_read_at(handle, out, start, n, position)` | Read from a regular file at an explicit byte offset without changing its sequential position. All offsets and counts are checked. |
| `os_read(handle, out, start, n)`, `os_write(handle, bytes, start, n)` | Transferred count. Reads can return zero for EOF. The caller handles short transfers. |
| `os_sync(handle)`, `os_close(handle)` | Zero after syncing a file/directory or closing a handle. Closing releases locks. |
| `os_mkdir(path, length)`, `os_unlink(path, length)`, `os_link(src, nsrc, dst, ndst)` | Zero. Directories are created with mode 0700. A hard link fails if its destination exists. |
| `os_file_snapshot(file, out)` | Writes 64 bytes packing device, inode, link count, size, mtime seconds/nanoseconds and ctime seconds/nanoseconds as eight little-endian 64-bit words. Seconds use signed two’s-complement bits. Returns 64 on success. Failure preserves the buffer. |
| `os_dir_next(dir, out)` | Name length, excluding dot and dot-dot. Zero at end of directory. |
| [0.2] `os_file_stat(handle, out)` | Writes 64 bytes for a file, directory or lock handle: `st_mode` (file type and the twelve permission bits), owner uid, owner gid, the process's effective uid and gid at the call, device, inode and link count, as eight little-endian 64-bit words. Device, inode and link count are encoded as in `os_file_snapshot`, so the two compare. Returns 64. A buffer shorter than 64 bytes is `-ENOBUFS`, a socket handle `-EBADF`, and failure writes nothing (D-206). |
| [0.2] `os_path_stat(path, n, out)` | The same 64 bytes for the object `path[0..n]` names, without opening it: the path must be canonical and absolute (as for `os_open` modes 6 and 7) and no component may be a symbolic link, the last included (`-ELOOP`). A socket, a FIFO or a directory is described like a file. Returns 64. A buffer shorter than 64 bytes is `-ENOBUFS`, any other path `-EINVAL`, and failure writes nothing (D-214). |
| [0.2] `os_harden_process()` | Zero after the process's core-dump limit (`RLIMIT_CORE`, soft and hard) is 0 and the process is not dumpable (`PR_SET_DUMPABLE` 0), both read back from the kernel. Linux only: on other hosts it changes nothing and returns `-ENOTSUP`. A negative result means the process may not be protected; the caller decides whether to continue (D-206). |
| [0.2] `os_signal_wait(timeout_ms)` | The number of the next stop signal the process received: 2 (SIGINT), 3 (SIGQUIT) or 15 (SIGTERM), each signal reported once, to one waiter, in arrival order. Waits at most `timeout_ms` (at most 2,147,483,647; larger is `-EINVAL`) and returns `-ETIMEDOUT` when it passes; 0 does not wait. In a task it suspends only the task, and cancellation ends it (`-ECANCELED`). The first call installs a handler for the three signals, which stays for the life of the process: before it these signals keep their action, after it they no longer end the process. A program that relies on them to stop therefore makes this call early, before it reports that it is ready, and keeps a task waiting. Windows: `-ENOTSUP` (D-215). |
| `os_random(out, n)`, `os_sleep_ms(ms: u32)` | Zero after filling the requested prefix from the OS random source or sleeping. |
| `os_steady_ms()`, `os_unix_seconds()` | Monotonic milliseconds or wall-clock Unix seconds. |
| `os_connect(host, n, port: u16, timeout_ms: u32)` | Connected TCP handle. The timeout bounds address connection attempts after resolution, and individual socket read/write waits. |
| `os_tls_connect(handle, host, n, alpn, alpn_len)` | Zero after upgrading the existing socket to TLS 1.3 and confirming the exact ALPN. The connection timeout bounds the whole TLS handshake. A failed upgrade closes the socket. |
| `os_tls_verified(handle, host, n, alpn, alpn_len)` | TLS 1.3 with the OpenSSL trust store (below) and DNS name or IP address verification. A DNS name matches only a `dNSName` of the leaf's subjectAltName, never its subject CN, and a wildcard only as the whole left-most label (D-209). When the server selects ALPN it must match the requested protocol. Failure closes the socket. |
| `os_tls_peer_der(handle, out)` | Encoded byte length of the TLS peer's X.509 leaf. This TLS mode uses application-layer identity authentication. Callers must bind the DER leaf to a trusted application peer before accepting application messages. |

On Windows, `os_open` modes 6 and 7 start at a trusted local drive root.
They accept `C:/data/input`, `C:\data\input` or a path beginning with a
single separator on the current drive. Use the same separator throughout.
A drive root alone is valid for mode 7. Mixed separators, wildcards,
trailing dots or spaces, UNC and device paths and named streams give
`-EINVAL`. A reparse point in the walk, including a junction, gives
`-ELOOP`. Windows returns `-ENOTSUP` for the POSIX metadata operations
`os_file_stat` and `os_path_stat`.

Native crypto provides X25519, ML-KEM-768 seed expansion and decapsulation,
context-bound ML-DSA-65 verification, ChaCha20-Poly1305, Argon2id and BLS
signatures. The compiler's typed host table in
`crates/makoto-core/src/host.rs` defines each signature. Cryptographic
operations return the number of output bytes, and ML-DSA verification returns
one for a valid signature and zero for a mismatch.

For the Windows MSVC targets, follow the [static provider setup](../docs/windows-services.md#static-tls-and-cryptography).
The rest of this setup applies to internal development with Xcode on Apple ARM64. For TLS and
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

**The trust store of `os_tls_verified`** is one fixed file, read when the operation runs:
`cert.pem` in the directory compiled into the linked `libcrypto`
(`/opt/homebrew/etc/openssl@3` for Homebrew's OpenSSL). The `SSL_CERT_FILE` and
`SSL_CERT_DIR` environment variables are not consulted, so the environment cannot change
what the operation trusts; a missing or unreadable file trusts nothing (D-211, which
replaces the environment-chosen store of D-160 on these hosts). The operation trusts no
other source: not the macOS keychain, and no certificate bundled with the toolchain or the
program. The file's contents are an input of the running program, as its peer and the
clock are, and not part of a build or of a plan digest (ch. 05 §2.3). A program that
trusts a private authority names it to `os_tls_client`.

On Windows, `os_tls_verified` uses Windows ROOT through OpenSSL's
`org.openssl.winstore:` loader. It ignores `SSL_CERT_FILE` and `SSL_CERT_DIR`
and fails closed if the store is unavailable (D-211).
[0.2] `os_tls_client` never reads this store: it trusts exactly its `ca_pem`, which must
be non-empty (§8.11, D-208).

A caller can give an ordinary function a fresh
zeroed mutable byte slice with `&mut scratch_bytes(CAPACITY)`. The caller
declares `uses io` in 0.1 and `uses alloc` in 0.2 (§8.11). The capacity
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
  order, invariants and termination obligations. [0.2] An exec function definition accepts
  `#[clear_registers]` (no arguments, not together with `#[inline(always)]`, recursive
  functions included): its native code is never inlined and makes no tail calls, and each return clears the
  caller-saved general and vector registers that do not carry the result, so a value it or
  its callees computed does not stay in a register for the caller to spill (D-212). Like
  `#[inline(always)]` it belongs on the implementation. Values, proof obligations and the
  public signature are unchanged; the attribute is recorded in Core, and so in the Core
  digest, and a native build for a target or C compiler that cannot honour it stops with
  an error instead of dropping it (ch. 05 §11.6). It does not clear memory or the stack,
  and a 0.1 package refuses it. Every other attribute is an error.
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

## 8. Services profile extensions [0.2]

This section is normative for the 0.2 services profile (ch. 09). A 0.1 implementation
rejects everything in it, as before. A 0.2 implementation accepts what is listed here,
together with all of §1 to §7. It rejects the exclusions of ch. 09 §1, each with a
`not supported in 0.2: <feature>` diagnostic. Where §1 to §7 say "0.1" for a restriction
that this section lifts, this section governs. The Core form of each construct is in
ch. 03 §6, and its obligations are in ch. 04 §9.

### 8.1 Lexical changes

- `break continue for impl loop partial trait` become keywords. `move` and `Self` are
  added as keywords. `extern trusted isize char str f32 f64` remain reserved.
- `u128` and `i128` become type names, with literal suffixes `u128` and `i128`.
- `BigInt` and `BigUint` are prelude type names and integer literal suffixes.
  A local type declaration or import shadows the corresponding prelude name.
  The suffix follows the digits directly, as in `-19BigInt` and `0xffBigUint`.
  Without a suffix, an integer literal takes its type from context as in §3.
- A **label** is `'` followed by an identifier, immediately before `loop`, `while` or
  `for` and followed by `:`, or after `break` or `continue`. A `'` in any other position is
  a lifetime and stays unsupported (`E0227`).
- A string literal may now appear wherever an expression of type `&str` is expected in a
  call argument, as a `const` initializer of type `str`, and as a `print_str` argument. A
  byte string literal `b"…"` may also appear where `&[u8]` is expected in a call argument.
- `<` opens type arguments after any type name in a type position, and after `::` in an
  expression (turbofish, `parse::<u64>(s)`). The `>` splitting rule of §1 applies.

### 8.2 Grammar additions

```ebnf
Item        +=  Attr* 'pub'? ( Trait | Impl ) | Attr* 'pub'? 'partial' Fn
              | 'pub'? ConstFn
ConstFn     ::= 'const' 'fn' Ident '(' ( ConstParam ( ',' ConstParam )* ','? )? ')'
                ( '->' Type )? Block
ConstParam  ::= Ident ':' Type
Use         +=  'use' 'std' '::' Ident '::' Ident ';'
              | 'use' ( 'std' '::' )? Ident '::' '{' Ident ( ',' Ident )* ','? '}' ';'
Path        +=  'std' '::' Ident '::' Ident
Generics    ::= '<' GParam ( ',' GParam )* ','? '>'
GParam      ::= Ident ( ':' Bound ( '+' Bound )* )?
              | 'const' Ident ':' 'usize'
Bound       ::= Path GArgs?
              | ( 'Fn' | 'FnMut' | 'FnOnce' ) '(' ( Type ( ',' Type )* )? ')' ( '->' Type )?
GArgs       ::= '<' ( Type | Expr ) ( ',' ( Type | Expr ) )* ','? '>'
Fn          ::= 'fn' Ident Generics? '(' ( SelfParam ','? )? Params? ')' ( '->' Type )?
                FnClause* ( Block | ';' )
SelfParam   ::= 'self' | '&' 'self' | '&' 'mut' 'self'
Struct      ::= 'struct' Ident Generics? '{' ( Field ( ',' Field )* ','? )? '}'
                ( 'invariant' '|' Ident '|' SpecExpr )?
              | 'struct' Ident Generics? '(' Type ( ',' Type )* ','? ')' ';'   -- tuple struct
Enum        ::= 'enum' Ident Generics? '{' Variant ( ',' Variant )* ','? '}'
Variant     ::= Ident ( '(' Type ( ',' Type )* ','? ')'
                      | '{' Field ( ',' Field )* ','? '}' )?
TypeAlias   ::= 'type' Ident Generics? '=' Type ( 'where' SpecExpr )? ';'
              | 'type' Ident Generics? '=' FnType FnClause* ';'                 -- contracted function type
FnType      ::= 'fn' '(' ( FnTypeParam ( ',' FnTypeParam )* ','? )? ')' ( '->' Type )?
FnTypeParam ::= ( Ident ':' )? Type
Trait       ::= 'trait' Ident Generics? ( ':' Bound ( '+' Bound )* )? '{' TraitItem* '}'
TraitItem   ::= Fn | SpecFn | Lemma
Impl        ::= 'impl' Generics? ( Path GArgs? 'for' )? Type '{' ImplItem* '}'
ImplItem    ::= Attr* 'pub'? ( Fn | SpecFn | Lemma )

Type        +=  '(' Type ',' ( Type ( ',' Type )* ','? )? ')'             -- tuple
              | Path GArgs                                               -- generic instance
              | FnType                                                   -- uncontracted function type
              | 'Self' | 'u128' | 'i128'

Stmt        +=  Label? 'loop' LoopClause* Block
              | Label? 'for' ForPat 'in' Expr LoopClause* Block
              | 'break' LabelRef? ';' | 'continue' LabelRef? ';'
              | 'let' Pattern ( ':' Type )? '=' Expr ( 'else' Block )? ';'  -- destructuring; else must diverge
While       ::= ( '#' '[' 'unroll' ']' )? Label? 'while' Cond LoopClause* Block
Label       ::= '\'' Ident ':'
LabelRef    ::= '\'' Ident
ForPat      ::= Ident | '(' Ident ( ',' Ident )* ')' | '_'

Pattern     +=  Path '(' ( SubPat ( ',' SubPat )* ','? )? ')'            -- tuple variant or tuple struct
              | Path '{' ( Ident ( ':' SubPat )? ( ',' Ident ( ':' SubPat )? )* ( ',' '..' )? ','? )? '}'
              | '(' SubPat ',' ( SubPat ( ',' SubPat )* ','? )? ')'      -- tuple
              | 'Ok' '(' SubPat ')' | 'Err' '(' SubPat ')'
              | Pattern '|' Pattern                                      -- or-pattern, no bindings
              | IntLiteral '..=' IntLiteral                              -- inclusive integer range
SubPat      ::= Ident | 'mut' Ident | '_' | Pattern

Postfix     +=  Primary '?'                                              -- error propagation
              | Primary '.' Ident GArgs? '(' ( Arg ( ',' Arg )* ','? )? ')'   -- method call
              | Primary '.' IntLiteral                                   -- tuple field
Primary     +=  '(' Expr ',' ( Expr ( ',' Expr )* ','? )? ')'            -- tuple literal
              | Path GArgs? '(' ( Arg ( ',' Arg )* ','? )? ')'           -- call or tuple-variant constructor
              | Closure
              | 'Self'
Closure     ::= 'move'? '|' ( ClosureParam ( ',' ClosureParam )* )? '|' ( '->' Type FnClause* Block | Expr )
ClosureParam::= Ident ( ':' Type )?
Arg         +=  '&' 'mut'? Expr '[' Expr? '..' Expr? ']'                 -- subslice borrow
```

The `std::` qualifier names a module of the toolchain library (ch. 05 §11.4).
`use std::name;` imports that module and `use std::name::item;` imports one
of its public items. The qualified path `std::name::item` addresses the same
definition as `name::item`. Both forms obey the visibility and spec-file rules
of §7. A package or path dependency cannot supply a module under this qualifier.
Package modules remain flat.

An import group brings each listed name into scope in order. For example,
`use colors::{red, blue};` is equivalent to `use colors::red; use colors::blue;`.
This also works for modules (`use std::{cmp, task};`) and their items
(`use std::cmp::{Eq, Ord};`). Groups are nonempty and cannot nest. Each name
has the same visibility, dependency and duplicate-name checks as a separate import.

`Call` now also admits a local or parameter of function type in callee position. Struct
expressions accept the functional update `S { a: e, ..base }`. Spec contexts also accept
`v@` for the `Seq` view of an array, slice or `Vec`, and `m@` for the `Map` view of a map
type that declares one (ch. 02 §11.1). `if let Pattern = Expr Block (else …)?` and
`while let Pattern = Expr …` are sugar for a two-armed `match` and a `loop` with a
`match` and `break`.

#### 8.2.1 Constant functions

A module may define a `const fn` in its `.mkt` or `.spec.mkt` file. The visibility
and import rules of §7 apply. A constant expression (§3.2) may call a named
`const fn`, including in a `const` initializer, an array length or another constant
function. The compiler evaluates each call in the defining module with fresh locals.
Only the resulting value enters Core. Executable code cannot call a `const fn` directly.

For example, `paw` reads the ASCII digits of a base-four number. Subtracting 48
converts the byte for `0` to zero. The loop runs at compile time and `ANSWER` is 27.

```mkt
const fn paw(letters: &[u8]) -> u8 {
    let mut n = 0u8;
    for i in 0..letters.len() {
        n = n * 4 + (letters[i] - 48);
    }
    n
}

const ANSWER: u8 = paw(b"0123");
```

The definition requires a body and permits no attributes, generics, receiver, ghost
parameters, effects or contracts. Value parameters and results may use unit, booleans,
integers, arrays, structs, enums, refinements and `Option`. Parameters are immutable
and may also take shared references or slices. A matching array can supply a slice,
including a byte string for `&[u8]`.

In addition to the expressions of §3.2, the body permits `let` and `let mut` bindings,
expression statements, assignments to mutable locals or their array elements (`a[i]`),
and integer range loops (`for i in lo..hi` or `for i in lo..=hi`).
A loop binds one name or `_` and has no label
or loop clauses. An `if` without `else` yields unit. The block's tail expression gives
its value, defaulting to unit. Ordinary function calls, I/O, `return`, `break`,
`continue`, `while` and `loop` are unavailable.

The compiler type-checks even unused bodies, skipped branches and empty ranges.
Only executed operations perform writes and domain checks, so overflow and out-of-bounds
indexing on a taken path are compile-time errors. Recursion is an error. The evaluator
allows at most 32 active constant calls and 1,000,000 steps per evaluation, counting
expressions, statements and loop iterations.

### 8.3 Types

| Type | Values | Copy |
| --- | --- | --- |
| `u128`, `i128` | integers in `[0, 2^128)` and `[-2^127, 2^127)` | yes |
| `BigInt`, `BigUint` | arbitrary-precision signed integers and nonnegative integers, respectively | yes |
| `(A, B, …)` | tuples of two or more elements; `()` stays the unit type | if every element is Copy |
| `enum` with payloads | tagged union; each variant has zero or more positional or named fields | with `#[derive(Copy)]` and Copy payloads |
| `Option<T>` | any executable `T` | if `T` is Copy |
| `Result<T, E>` | `Ok(T)` or `Err(E)`, a `std` enum | if both are Copy |
| `Box<T>` | an owned `T` stored on the heap | no |
| `Vec<T>` | an owned growable sequence | no |
| `String` | an owned UTF-8 byte string (`std`) | no |
| `str` | UTF-8 bytes: the refinement of `[u8]`, behind references only | — |
| `Shared<T>` | a shared, immutable, reference-counted `T` (the `Arc` role) | no; `clone` shares |
| `Mutex<T>`, `Atomic<T>` | interior-mutable cells (§8.12) | no |
| `Task<T>` | handle of a spawned task producing `T`; linear | no |
| function types | contracted or plain function values (§8.8) | no |
| generic instances `S<A, …>` | monomorphised at each use | as for the instance |

A non-Copy type is **affine**, so it may be dropped implicitly, unless it is **linear**. A
struct marked `#[linear]`, any type with a linear component, and `Task<T>` are linear
(§8.9). Struct fields, enum payloads, array elements, `Option` payloads and `Vec` elements
may be any executable type except a slice or reference. An array element type is no longer
restricted to scalars. Types may be recursive through `Box` or `Vec`. Refinement aliases
may refine any executable type (ch. 02 §11.4).

#### Arbitrary-precision integers

`BigInt` and `BigUint` are executable scalars with value semantics. Their precision
grows with the value, subject to available memory. A calculation can cross
the machine-word boundary without changing types.

```makoto
const STEP: BigUint = 340282366920938463463374607431768211456;
fn advance(x: BigUint) -> BigUint { x + STEP }
```

Operands of the same type support `+`, `-`, `*`, `/`, `%`, their compound
assignments, equality and ordered comparison. Unary negation requires
`BigInt`. Division truncates toward zero and a nonzero remainder has the
dividend's sign. Both division and remainder require a nonzero divisor.
`BigUint` subtraction requires the left operand to be at least the right one.
These rules also apply to constants.

Use `as` to convert between a machine integer and either big integer type,
or between the two big integer types. Every conversion preserves the value
and requires it to fit the destination. In particular, conversion to
`BigUint` requires a nonnegative value. There are no implicit conversions.

The bitwise operators `&`, `|` and `^`, the shifts and their compound
assignments treat each operand as an infinite two's-complement expansion.
A nonnegative value is preceded by zero bits and a negative value by one
bits. Both operands of `&`, `|` and `^` have the same big type. A shift
count is a `u32` of any value.

| Expression | Value |
| --- | --- |
| `!a` | `-a - 1`, for `BigInt` only |
| `a << k` | `a` × 2ᵏ |
| `a >> k` | `a` / 2ᵏ rounded down, so `-1BigInt >> 1` is `-1` |
| `a & 0xff` | the remainder of `a` modulo 256, also for a negative `a` |

These operations are total. Only `/` by a power of two and `>>` differ on
negative values: `-3BigInt / 2` is `-1` and `-3BigInt >> 1` is `-2`.
A constant expression can produce at most 2²⁶ bits with `<<` (`E0471`). Code
that runs has no such bound.

Wrapping operators and wrapping casts need a machine width, so they require
machine integers. `for` ranges and integer patterns accept both big types.
No finite set of integer and range patterns covers every `BigInt` or
`BigUint`, so such a `match` needs a final `_` or binding arm.

### 8.4 Tuples, enums with payloads, `match`, `Result` and `?`

- A tuple `(a, b)` is an anonymous struct with fields `0`, `1`, …. Projection is `t.0`. Two
  tuple types are equal when their element types are equal. A tuple struct `struct P(u8,
  u8);` is a named struct with fields `0` and `1`.
- A variant constructor is `E::V(a, b)` or `E::V { x: a, y: b }`. A unit variant is `E::V`.
- `match` is exhaustive over the scrutinee's type. Arms are tried in order. A binding
  pattern binds a field **by move** when the scrutinee is an owned value expression that
  the match consumes. It binds **by copy** when the field is Copy. It binds **in place**
  when the scrutinee is a place that is not moved (a local, a field path, or a reference
  parameter): an in-place binding of a non-Copy field is an alias for that payload place,
  usable as a borrowable place in call arguments (§8.10) and readable by copy for Copy
  components. It cannot be moved out of. Writing through an in-place binding requires the
  scrutinee place to be writable. Or-patterns bind nothing. Integer range patterns are
  inclusive.
- An assignment names its component before it evaluates the right side (§6.2). A `Vec` can
  lose that element while the right side runs, and an enum or `Option` can lose that
  payload. An assignment whose right side may replace or remove the component on its left
  is an error (`E0668`): `v[i] = { v = w; 1 };` and, for an in-place binding `x` of
  `o[i]`, `x.n = { o[j] = None; 1 };`. Compute the value into a local first.
- `let Pattern = e else { … };` requires the `else` block to never complete normally.
- `e?` requires `e: Result<T, E1>` in a function returning `Result<U, E2>`, or
  `e: Option<T>` in a function returning `Option<U>`. On `Ok(x)` it yields `x`. On
  `Err(y)` it returns `Err(<E2 as From<E1>>::from(y))`. `std` provides the reflexive
  `From` impl. On `None` it returns `None`. An outermost `?` preserves the call
  position of §6.3. For example, `let n = read(&mut buf)?;` finishes the call
  and writes back `buf` before branching. The early return must consume every
  live linear value. A call nested in a larger expression retains the usual
  restrictions on exclusive loans.

### 8.5 Methods, `impl`, generics and traits

- `impl T { … }` defines inherent methods and associated functions of a type declared in
  the same package. A method has a `self`, `&self` or `&mut self` receiver. `x.m(a)`
  resolves inherent methods first, then methods of traits in scope, and auto-borrows the
  receiver as the method declares. The receiver borrow is a loan of the argument list
  (§4.3, §8.10).
- A nonempty inherent `impl T { … }` in a module's `.spec.mkt` file can
  declare executable method contracts with bodyless `fn` declarations.
  The matching methods in the `.mkt` file supply the bodies. Pairing uses
  the receiver type and method name and checks both signatures. The same
  specification block can define `spec fn view(&self) -> V` with its
  logical body (ch. 02 §11.1). A trait implementation stays in the
  `.mkt` file.
- **Generics.** Functions, structs, enums, type aliases, traits and impls take type
  parameters, and `const N: usize` parameters for array lengths. Every use is
  monomorphised (D-166). Type arguments are inferred from argument and expected types
  within one call, or given by turbofish. A bound `T: Tr` makes `Tr`'s methods, spec
  functions and lemmas available on `T`. Polymorphic recursion, and instantiation chains
  deeper than 64, are errors (`E0419`).
- **Traits.** A trait declares exec methods with contracts, `spec fn`s, `lemma`s and
  supertraits. A method may have a default body. An `impl Tr for T` gives each method
  without a default, a body for each spec function, and a proof for each lemma. It may
  state its own contract for a method, which must refine the trait's (D-167; the
  obligations are in ch. 04 §9.6). The impl must be in the package of `Tr` or of `T`.
  At most one impl of `Tr` for `T` exists in the linked program. Generic impls
  (`impl<T: Ord> Ord for Vec<T>`) are allowed. Blanket impls over a bare type parameter
  are not. Calls on a type parameter are statically dispatched in each instance.
- `std` declares the traits `Eq`, `Ord`, `Hash`, `Clone`, `Default`, `From<T>` and
  `Into<T>`, with the reflexive `From` impl. JSON traits belong to makoto-serde-json.
  `Ord` and `Eq` carry their laws as lemmas. `#[derive(Clone, Eq)]` generates
  source-level impls, and their law proofs, from the structure.

### 8.6 Strings and byte strings

- `String` (`std`) is `struct String { bytes: Vec<u8> } invariant |s| utf8(s.bytes@)`.
  `str` is the refinement alias `type str = [u8] where utf8(self@);`, used as `&str`.
- `&String` and `&str` are lent wherever `&[u8]` is expected (weakening). Lending `&[u8]`
  or `&Vec<u8>` where `&str` is expected raises a `refinement` obligation at the call
  (ch. 04 §9.4). `std::utf8::validate(&b) -> bool` makes it dischargeable.
- A string literal in argument position is a constant loan (`Arg::Const`). Each distinct
  literal is one package constant of type `str` (or `[u8; N]` for `b"…"`), stored once.
- There is no `char`. `std::utf8` decodes and encodes code points as `u32`.
- `std::fmt::Writer` builds text into a `String` with fallible appends: `str`, `bytes`,
  `u64`, `i64`, `u128`, `i128`, hex and fixed-point decimal. There is no `format!`
  (D-176).

### 8.7 Loops

- `for i in a..b` (and `a..=b`) over integers lowers to a `while` with the conjoined
  invariant `a ≤ i ≤ b` (`i ≤ b + 1` for inclusive ranges, computed without overflow) and
  `decreases b - i`. The user's `invariant` clauses may mention `i`, and inside the body
  `a ≤ i < b` holds.
- `for x in &v` and `for x in &mut v`, over an array, slice or `Vec`, lower to an index
  loop. `x` is an in-place binding of `v[i]` (§8.4). The loan on `v` lasts for the whole
  loop, so the body cannot otherwise use `v`. The conjoined invariant includes
  `v.len() == old_len`. In a `&mut v` loop, the user writes an invariant relating
  `v@.subrange(0, i)` to its new values, as for any loop. `for (i, x) in v.enumerate()`
  binds the index too.
- `for x in v` with `v: Vec<T>` consumes `v`. It lowers to `vec_reverse` followed by a
  `vec_pop` loop with `decreases v.len()`.
- `loop` is `while true`. In a total function it needs `decreases`. In a `partial fn` it
  may omit it.
- `break` and `continue` apply to the innermost loop or to the labelled one. At a
  `continue`, the loop's invariants and decrease are owed. A `break` leaves the loop with
  its current state, and the condition is not assumed false after the loop on that path.
  `break` carries no value.

### 8.8 Function values and closures

- A **plain function type** `fn(A, B) -> R` has the contract `requires true`, `ensures
  true` and no effects. A **contracted function type** is declared by an alias with
  clauses over named parameters: `type Handler = fn(req: &Request, st: &AppState) ->
  Result<Response, AppError> uses alloc, net requires wf_request(req) ensures …;`.
  Function-typed values are owned and not Copy. They may be stored in structs, enums and
  `Vec`s, which is what route tables and task queues need.
- A function item, or a `move` closure, **coerces** to a function type when the
  signatures match exactly, its effects are within the type's, and its contract refines
  the type's (ch. 04 §9.5). Calling a function value uses the type's contract.
- A **closure** `|x| e` or `|x: T| -> R requires … ensures … { … }` has a unique
  anonymous type. Without a declared contract it has `requires true`. It has `ensures
  result == e` when its body is a single expression that is also a valid specification
  expression, and `ensures true` otherwise.
  - A `move` closure owns its captures, which are moved or copied in. It is `Fn` when its
    body only reads captures, `FnMut` when it writes them, and `FnOnce` when it moves out
    of them. It may be stored, returned, coerced to a function type, or spawned.
  - A closure without `move` captures by shared or exclusive borrow. It is **call-scoped**:
    it may only appear directly as an argument for a parameter whose type is a type
    parameter bounded by `Fn`, `FnMut` or `FnOnce`, and that parameter may only be called,
    forwarded as such an argument, or dropped. The borrows it captures are loans of the
    enclosing argument list (§4.3, §8.10).
- A generic parameter `F: Fn(A) -> R` is called as `f(a)`. In each instance, the call uses
  the concrete closure's or function's own contract (D-166).
- A call cycle through function values or closures is a call-graph cycle (§5.3).

### 8.9 Heap values, ownership and drops

- `Box<T>`, `Vec<T>`, `Shared<T>` and `String` own heap storage. Their values behave as
  plain values: `Box<T>` as its `T`, `Vec<T>` as a sequence, `Shared<T>` as an
  immutable `T` (D-172). `*b` is the `Box` payload place, readable, writable through a
  writable root, borrowable, and movable as a whole (`let x = *b;` consumes `b`).
  `&*s` lends a `Shared` payload for reading only. A `Shared` payload is never writable.
- **Allocation is fallible** (D-173). The allocating intrinsics below return a failure
  value, and `std` wraps them in `Result<_, AllocError>`: `Vec::try_push`,
  `Vec::try_with_capacity`, `Box::try_new`, `Shared::try_new`, `String::try_push_str`,
  and so on. No operation aborts on exhaustion.
- **Drops.** An affine value is dropped implicitly when its owner goes out of scope or is
  overwritten. On the branch that did not move it, the compiler inserts the drop
  (ch. 03 §6.2). A drop releases memory and has no other effect. Users cannot define
  `Drop`.
- **Linear values** (`#[linear]` structs, types containing them, `Task<T>`) must be
  consumed explicitly: moved into a call, constructor, return or `Spawn`. Reaching the end
  of their scope, being overwritten, or being left behind on one branch is an error
  (`E0665`). `std`'s OS handle types are linear, and their consuming operation is
  `close`. Within the defining module of a single-field `#[linear]` struct,
  `let Wrapper { field } = owner;` consumes the whole owned wrapper and binds
  its field. This requires a direct binding of the sole field. Borrowed places
  remain borrowed. Omitting a field cannot consume the wrapper.
  `Vec<T>` and the other `std` collections require affine `T`.
- `mem_replace(&mut p, x) -> T` and `mem_swap(&mut a, &mut b)` move values out of and into
  places that cannot be moved from directly, such as fields, elements and payloads.

The following heap intrinsics accept any executable type `T` subject to the
collection and ownership rules above and the bounds in the table.
`box_try_new` and `shared_try_new` require a non-linear payload because
a failed allocation drops the argument. Likewise `vec_truncate` drops
the removed elements. The trusted contracts are in `std::intrinsics`
(D-181). `cap(v)` is the capacity view.

| Intrinsic | Effect | Contract summary |
| --- | --- | --- |
| `vec_new<T>() -> Vec<T>` | — | empty, `cap = 0` |
| `vec_try_reserve<T>(v: &mut Vec<T>, n: usize) -> bool` | `alloc` | `v@` unchanged; `true` ⇒ `cap(v) ≥ len + n`; `false` ⇒ `cap` unchanged |
| `vec_push<T>(v: &mut Vec<T>, x: T)` | — | requires `len < cap`; `v@ = old(v)@.push(x)`; `cap` unchanged |
| `vec_pop<T>(v: &mut Vec<T>) -> Option<T>` | — | last element removed and returned, or `None` on empty |
| `vec_insert<T>(v: &mut Vec<T>, i: usize, x: T)` | — | requires `i ≤ len < cap` |
| `vec_remove<T>(v: &mut Vec<T>, i: usize) -> T` | — | requires `i < len`; order preserved |
| `vec_swap_remove<T>(v: &mut Vec<T>, i: usize) -> T` | — | requires `i < len` |
| `vec_truncate<T>(v: &mut Vec<T>, n: usize)` | — | `v@ = old(v)@.subrange(0, min(n, len))`; removed elements dropped |
| `vec_extend_from_slice<T: Copy>(v: &mut Vec<T>, s: &[T])` | — | requires `len + s.len() ≤ cap` |
| `vec_reverse<T>(v: &mut [T])` | — | reversed |
| `vec_capacity<T>(v: &Vec<T>) -> usize` | — | `= cap(v)` |
| `vec_env_copy(data: &mut Vec<u8>) -> i64` | `env` | Returns the image size or a negative error. Replaces the contents only if the complete image fits in existing capacity. |
| `env_lookup(data: &[u8], name: &[u8], out: &mut [u8]) -> i64` | — | Returns at least −22. Only complete NUL-terminated records participate in the lookup (§8.11). |
| `slice_swap<T>(s: &mut [T], i: usize, j: usize)` | — | requires `i, j < len` |
| `box_try_new<T>(x: T) -> Option<Box<T>>` | `alloc` | `Some(b)` with `*b = x`, or `None` (`x` dropped) |
| `shared_try_new<T>(x: T) -> Option<Shared<T>>` | `alloc` | as for `Box` |
| `shared_clone<T>(s: &Shared<T>) -> Shared<T>` | — | equal value; no allocation |
| `mem_replace<T>(p: &mut T, x: T) -> T` | — | returns the old value; `*p = x` |
| `mem_swap<T>(a: &mut T, b: &mut T)` | — | exchanges |

`len()` applies to `Vec` as to slices.

#### Finite contract cases (0.2)

A total, non-generic free function may attach one set of input-guarded
equations to its declaration. This extension of `Attr` takes a nonempty
comma-separated list of string literals, with no trailing comma.
For example, `#[contract_cases("(0) => (1)", "(1) => (2)")]` specifies
two cases of a function that takes a single integer and returns an
integer. Use the declaration in the specification when one exists.
The right tuple includes the result and any mutable output values in
parameter order. See [Appendix A3](A3-native-linear.md#finite-function-contracts)
for data encodings, checking and limits.

#### Pure contract models (0.2)

A total, non-generic free function can instead declare
`#[contract_model("sha256:…")]` with a single lowercase 64-digit
hex digest. Put it on the specification declaration when one exists.
The model fixes the computation of the result and all mutable outputs
for every admissible input. The pin covers the transitive executable
definition. Effects, test declarations, ghost parameters and a simultaneous
`contract_cases` attribute are disallowed. A 0.1 dependency may carry
this declaration for a linked 0.2 root. The proof requires rules 2. See
[Appendix A3](A3-native-linear.md#pure-contract-models) for model identity,
limits and the scope of caller reasoning.

#### Errors conditional on allocation failure (0.2)

In a specification, a total, non-generic free function returning
`Result<T, AllocError>` can carry `#[err_only_on_alloc_failure]`.
On a normal return, if every reached `vec_try_reserve` during the call
(including in callees) succeeded, the outer result must be `Ok`. This
includes the case of no reservations. A failed reservation can reflect
a size limit as well as an allocator refusal. A function can recover
from failure and still return `Ok`. The usual postconditions describe
the payload and any changes to state.

The front end checks this condition on validated Core. It follows
reservation results, Boolean negation and result tags through branches
and calls. Mutable loans invalidate facts about their root. A callee
summary must hold for arbitrary inputs, without assuming its own
conclusion. An unproved return, unsupported control flow or exhaustion
of the analysis bounds produces E0705. The current limits are 64 nested
levels and a budget of 1,000,000 units per annotated function, charging
each visited block for its statements, locals and one additional unit.
Removing the guarantee weakens the public interface. The condition
adds no premise or proof rule to Ukehi.

### 8.10 Loans of elements, subslices and payloads

§4.3 rule 3 is replaced. A **borrowable place** is a local, a reference parameter, an
in-place binding, or a `Box` payload `*b`, followed by any sequence of field selections,
tuple fields, element indexings `[i]`, `Box` payloads `*`, and at most one final subslice
`[lo..hi]` (with `lo` defaulting to 0 and `hi` to the length). Rule 4's root exclusion
becomes **path exclusion**. Two occurrences on one root conflict, by the same table as
before, unless their paths are disjoint:

- different fields, or different tuple fields, at the same depth are disjoint;
- two indexings, an indexing and a subslice, or two subslices at the same depth are
  disjoint when the `disjoint` obligation holds (ch. 04 §9.3). Shimenawa accepts them, and
  Ukehi raises the obligation at the call;
- a path and its prefix are not disjoint.

Indices and range ends are evaluated as value arguments, before any loan is taken. A
subslice borrow `&mut a[lo..hi]` lends a slice of length `hi - lo`, and its length cannot
change. A `&mut v` loan of a `Vec` at a `&mut Vec<T>` parameter lends the vector, and its
length can change. At a `&mut [T]` parameter it lends the elements only. A reference
parameter whose referent is a `Shared` payload cannot be lent exclusively.

### 8.11 Effects, intrinsics and capabilities

The effects of §5.1 marked future become available, except `ffi` and `hw`:

| Effect | Meaning |
| --- | --- |
| `io` | console input and output only: `print_*`, `println`, `print_bytes`, `eprint_bytes`, `read_byte` |
| `alloc` | heap allocation (`scratch_bytes` of §6.4, allocating intrinsics of §8.9, `Spawn`) |
| `fs` | files and directories |
| `net` | TCP and TLS |
| `time` | clocks, sleeps and deadlines |
| `rand` | the OS entropy source |
| `env` | process arguments and environment variables; [0.2] process attributes and stop signals |
| `thread` | tasks, locks, atomics |

`print_bigint(x: BigInt)` and `print_biguint(x: BigUint)` write the complete
minimal decimal representation to standard output, with a minus sign for
negative values. Use `println()` for a trailing newline.

`print_bytes(b: &[u8])` and `eprint_bytes(b: &[u8])` append `b` to standard output and
standard error, respectively. The host operations of §6.4 keep their signatures and
meanings, are charged to these effects, and gain the contracts of `std::intrinsics`
(D-181). The interpreter refuses `fs` and `net` (D-197), `os_harden_process` (D-206) and `os_signal_wait` (D-215). The table below assigns each
operation, existing and new, to its effect:

| Effect | Operations |
| --- | --- |
| `env` | `os_arg`, `os_env_get(name: &[u8], out: &mut [u8]) -> i64` (the value's full length, with `min(result, out.len())` bytes written; `-ENOENT` when unset), `os_harden_process() -> i64` (§6.4, D-206), `os_signal_wait(timeout_ms: u32) -> i64` (§6.4, D-215) |
| `fs` | `os_open`, `os_read_at`, `os_read`, `os_write`, `os_sync`, `os_close`, `os_mkdir`, `os_unlink`, `os_link`, `os_file_snapshot`, `os_dir_next`, `os_tempfile`, `os_file_stat(h: i64, out: &mut [u8]) -> i64` (§6.4, D-206), `os_path_stat(path: &[u8], n: usize, out: &mut [u8]) -> i64` (§6.4, D-214) |
| `time` | `os_steady_ms`, `os_steady_ns() -> i64`, `os_unix_seconds`, `os_unix_ms() -> i64`, `os_sleep_ms`, `os_sleep_until(deadline_ms: u64) -> i64` |
| `rand` | `os_random` |
| `net` | `os_connect`, `os_tls_connect`, `os_tls_verified`, `os_tls_peer_der`, and the operations below |
| none | `os_wipe`; the crypto operations (contracts with uninterpreted results, D-181) |

**Elapsed time.** `os_steady_ns()` reads a steady clock in nanoseconds or
returns a negative status. Its origin is unspecified and its resolution
depends on the host. Compare two successful readings of the same clock
before subtracting them. Deadlines remain in `os_steady_ms()` units.

**Environment snapshots.** With `use std::env;`, `env::snapshot() -> Result<env::Snapshot, AllocError>`
requires `env` and `alloc`. It captures an owned, read-only environment. Failure to
size, reserve or copy the entire image returns `Err`. A successful capture can be
empty. No reference into the process environment escapes.

`Snapshot::get(&self, name: &[u8], out: &mut [u8]) -> i64` needs no host effect.
It selects the first complete record whose name matches byte for byte. It returns
the full value length, copies the prefix that fits in `out` without a terminator
and preserves the remaining bytes. An empty value returns zero. A missing name
returns −2. An empty name or a name containing NUL or `=` returns −22. Both
errors leave `out` unchanged. Only the captured bytes and the name determine the
return value, even for an empty output slice. Separate captures may differ.

New `net` operations. Every one returns `i64`, negative on error. `deadline_ms` is an
absolute `os_steady_ms` value, and `u64::MAX` means no deadline. A blocking operation
suspends only the calling task.

| Operation | Result on success |
| --- | --- |
| `os_listen(host: &[u8], n: usize, port: u16, backlog: u32)` | Listener handle bound with `SO_REUSEADDR` on POSIX or `SO_EXCLUSIVEADDRUSE` on Windows. Port 0 picks a free port |
| `os_local_port(handle)` | The bound port |
| `os_accept(listener, deadline_ms: u64)` | Connected stream handle |
| `os_recv(handle, out: &mut [u8], start: usize, n: usize, deadline_ms: u64)` | Bytes received into `out[start..start+n]`; 0 at end of stream |
| `os_send(handle, bytes: &[u8], start: usize, n: usize, deadline_ms: u64)` | Bytes sent from `bytes[start..start+n]`, ≥ 1 |
| `os_shutdown(handle, how: u8)` | 0; `how` 0 read, 1 write, 2 both |
| `os_net_close(handle)` | 0. The handle is invalid afterwards |
| `os_tcp_nodelay(handle, on: u8)` | 0 after `TCP_NODELAY` is set (`on` 1) or cleared (`on` 0) on a connected stream, plain or TLS. Streams start with it cleared. `on` above 1 is `-EINVAL`; a listener or file handle is `-EBADF` (D-213) |
| `os_unix_connect(path: &[u8], n: usize, timeout_ms: u32)` | Stream handle connected to the Unix stream socket at `path[0..n]`, a canonical absolute path with no symbolic link in any component, the last included (`-ELOOP`), that fits `sun_path` (`-ENAMETOOLONG`). The last component must be a socket (`-ENOTSOCK`). The path is checked again after connecting, and a different object there closes the connection (`-ESTALE`). The handle takes `os_send`, `os_recv`, `os_shutdown`, the TLS upgrades and `os_net_close`; it has no port and no TCP options. Windows: `-ENOTSUP` (D-214) |
| `os_tls_client(handle, host: &[u8], n: usize, ca_pem: &[u8], cert_pem: &[u8], key_pem: &[u8], alpn: &[u8], deadline_ms: u64)` | 0 after a TLS 1.3 handshake that verifies the peer's chain against exactly the certificates of `ca_pem` and its DNS name or IP address (by the name rule of `os_tls_verified`, D-209), presenting the client certificate chain and key when `cert_pem` is non-empty, and offering the ALPN wire-format list `alpn`. An empty `ca_pem` is `-EINVAL`: it never selects the default store of §6.4 (D-208). Failure closes the socket |
| `os_tls_alpn(handle, out: &mut [u8])` | Length of the selected ALPN protocol, 0 for none |
| `os_tls_server(handle, ca_pem: &[u8], cert_pem: &[u8], key_pem: &[u8], alpn: &[u8], deadline_ms: u64)` | 0 after a TLS 1.3 server handshake on a connected stream. A leaf-first PEM chain and matching unencrypted key are required. The client must present a certificate that chains to `ca_pem`, which must be non-empty: an empty `ca_pem` is `-EINVAL`, so an empty CA file cannot turn client authentication off (D-210). A nonempty ALPN list requires a match in server preference order. A failed upgrade closes the stream |
| `os_tls_server_no_client_auth(handle, cert_pem: &[u8], key_pem: &[u8], alpn: &[u8], deadline_ms: u64)` | As `os_tls_server`, but no client certificate is requested (server authentication only, D-210) |

The `std::net` module provides a linear `TcpStream` with a private descriptor.
`connect(host: &[u8], port: u16, timeout_ms: u32)` returns `Result<TcpStream, i64>`.
`recv(&self, out: &mut [u8], deadline_ms: u64)` returns `Result<usize, i64>`.
The method reads the descriptor and writes into the caller's exclusive output
window. Its shared receiver allows a by-value parameter to receive without
rebinding it as mutable (§4.4). Both operations propagate negative host statuses
as errors. `close(self) -> i64` consumes the stream and returns the host status.
All three operations require `net`.

`os_recv` and `os_send` work on TCP and TLS handles alike. `os_read`, `os_write` and
`os_sync` take file handles only in 0.2. Handles of every kind are generation-tagged, are
never reused within a process, and are refused with `-EBADF` after close, when forged, or
when of the wrong kind (D-183). A blocking call on a handle another task is blocked on
returns `-EBUSY`. At most `[runtime] max_handles` handles are open at once (ch. 05
§11.1). Further opens return `-EMFILE`. A server upgrades the **accepted
stream**, keeping the listening handle for the next connection (D-183).

Every host operation has no precondition: the runtime checks its arguments and returns a
negative code without writing anything when they are invalid. Its contract gives only a
result range and the window of each lent buffer that it may overwrite. Ch. 04 §9.12 lists
each operation's contract and states the rules that replace the 0.1 refusal `U0006`.
`G-Core` holds relative to these contracts and to the runtime that implements them, which
are part of the trusted base (ch. 09 §3).

Every intrinsic's effect is charged at its call sites (§5.2). `[capabilities]` accepts
the eight effect names (ch. 05 §11.1).

### 8.12 Concurrency

- **Tasks.** `std::task::spawn(f)` takes an owned `FnOnce() -> R` value with effects `E`.
  It lowers to `Spawn` (ch. 03 §6.2), returns `Result<Task<R>, AllocError>`, and needs
  `uses thread, alloc, E`. The closure must own its captures: a borrowing closure cannot
  be spawned (`E0703`). `task_join(t)` consumes `t` and returns the task's result.
  `task_detach(t)` consumes `t` and discards the result when it arrives. It requires `R`
  to be affine. A `Task<R>` that is neither joined nor detached is a linearity error.
  The joined value is `wf` at `R`, including any refinement of `R`. That is how a task
  hands back a proved property.
- **Sharing.** Data reaches another task only by move into `spawn`, through a channel, or
  through a `Shared<T>`. A `Shared<T>` gives read access to `T`. Mutation of shared state
  needs a `Mutex` or an `Atomic` inside it. There are no `Send` or `Sync` traits: every
  0.2 type may cross a task boundary by move and may be shared (D-187).
- **Mutex.** `Mutex::new(x)` (no effect) and `m.into_inner()` (consumes) construct and
  destroy one. `m.with_lock(|v: &mut T| …)` lowers to `WithLock`. The closure's captures
  become the statement's further arguments. The callee must be total, with effects ⊆ {`alloc`}, so it cannot block,
  sleep, do I/O, spawn, join or take another lock (`E0702`). The **lock invariant** is the
  refinement of `T`: declare `Mutex<Counters>` with `struct Counters { … } invariant |c|
  …`, and every write in a lock body keeps it (ch. 02 §11.5). There are no lock guard
  values.
- **Atomics.** `Atomic<T>` for an integer type `T`, or a refinement of one:
  `atomic_new`, `atomic_load`, `atomic_store`, `atomic_swap`,
  `atomic_compare_exchange(a, expected, new) -> T` (returns the previous value; the
  exchange happened iff it equals `expected`), `atomic_fetch_add_wrap` (unrefined `T`
  only) and `atomic_into_inner`. All are sequentially consistent and charged to
  `thread`.
- **Parking.** `task_current() -> u64`, `task_park(deadline_ms: u64) -> i64` (0 when
  unparked, `-ETIMEDOUT`, `-ECANCELED`), `task_unpark(id: u64)` (a permit is kept if the
  target is not parked), `task_yield()`, `task_cancel(t: &Task<R>)`, `task_id(t: &Task<R>)
  -> u64` and `runtime_workers() -> u32`, all charged to `thread`. A cancelled task's
  current or next blocking call returns `-ECANCELED`.
- **Guarantee boundary.** Under every interleaving, each task satisfies G-Core for its
  functions. Data races cannot occur (D-187). Mutex deadlock cannot occur (D-188).
  Deadlocks through channels, joins or parking, starvation, and fairness are **not**
  claimed.

### 8.13 Partial functions

`partial fn` replaces the [future] text of §5.3. A partial function's loops and self-calls
may omit `decreases`, and it may call partial functions. A function that is not partial
may not call a partial function (`E0738`), and may not coerce one to a function type whose
calls it makes. Function types and trait methods may be declared `partial`. `main` and
spawned callees may be partial. What is proved of a partial function: every finite prefix
of every execution is fault-free, confined to the declared effects and writes, with every
assertion and invariant true where observed, and the postcondition holds whenever the
function returns (D-179). Termination is not proved, and the Ofuda lists the function as
partial.

### 8.14 Dynamic semantics of the additions

Ch. 03 §6.4 defines the semantics. For the surface language: evaluation stays strict and
left to right. A `match` evaluates its scrutinee once. `?` evaluates its operand, then
returns or continues. A closure expression evaluates its captures in textual order of
first mention. Drops happen at the end of the enclosing block in reverse order of
declaration, before the block's value is used by the enclosing expression. A drop is not
observable. In the interpreter, task scheduling is deterministic for a given seed
(D-197), and the allocation oracle succeeds unless failure injection is requested.
