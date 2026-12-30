---
name: lean
description: 'Supplements the official `lean4` skill with our own accumulated *generic* Lean 4 / Lake learnings — module & namespace layout, lakefile roots, `Classical.choice` leaks, `ite`/`Bool`-goal and "motive is not type correct" recipes, `partial`/coinductive definitions, notation collisions, reducibility (`split`/`unfold` vs projections, `decide`''s reach), and verification-gate design (mutation-testing a new check rather than trusting a green run, a check''s denominator and per-cause removal counts, attributing a claim to a symbol, distinguishing a tactic refusing a FALSE goal from a tactic being broken, a matcher''s vocabulary needing its own denominator, and asserting a list''s effect not its ordering rule). Also covers proof tactics that mislead, and performance-measurement discipline (including the *padded range*). Use alongside `lean4`.'
license: CC-BY-4.0
---

# Lean 4 — Project Learnings (supplement to `lean4`)

This is **our own accumulating notebook** of Lean 4 / Lake lessons that are *not*
in the official skill. It augments, never replaces, the official skill:

- Official theorem-proving skill: [`lean4`](../lean4-skills/plugins/lean4/skills/lean4/SKILL.md)
- Official mathlib/setup skills: [`leanprover`](../leanprover/)

**Read this file after** the official `lean4` skill.

## This file is GENERIC — project data does not go here

**Binding rule, not advice.** This skill is read by every Lean project on this
machine. It holds the reusable half of what we have learned, and nothing that is
only true of one repository.

- **Provenance is allowed.** "Measured 2026-11-15" — naming *when* a fact was
  measured — is a citation a reader can verify. So is pointing at a project's own
  notes file.
- **Subject is forbidden.** A particular project's declaration, type, module,
  namespace or repository must never be the *subject* of an example, a code block
  or an illustrative snippet. Write the **shape**, not the instance:
  `structure S where apply : α → β`, `def f`, "its body opens with `let` … `if`".
  If the instance is the point, the entry belongs in that project's own notes.

**Mechanism.** `scripts/check-generic.py` in this repository fails on any denied
project identifier. Run it before committing:

```
python3 scripts/check-generic.py -v      # exit 1 names every hit and its line
```

When you find a new leak, add its token to `DENY` in that script, so the same
project cannot leak back in. A leak that the checker cannot see is the same
class as any other unaudited check: it reads as clean.

This rule exists because it was violated: on 2026-11-29, fourteen worked examples
in this file were written in one project's declaration names, and a rename there
would have made this generic skill silently false — while no build anywhere reads
it. The examples were rewritten and the checker added. **Do not relearn this by
repeating it.**

## Precedence (read this before the rest)

The two files disagree about one thing, and it is not negotiable in either
direction, so the order is stated explicitly:

1. **This file's axiom gate wins over everything**, including the official skill.
   The official `lean4` *Quality Gate* defines a complete proof as using "only
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`)". **This project
   does not permit `Classical.choice` anywhere.** Where the two conflict, this
   file wins — the axiom discipline is the stricter, project-specific rule, and it
   is the reason this file exists.
2. **The official skill wins on proof engineering, search, and the build ladder** —
   how to fill a `sorry`, how to search mathlib, `lean_goal`/LSP usage, the
   `lake env lean` → `lake build` verification order. Follow it there; this file
   only adds deltas.
3. **This file's layout / module-system / library-authorship / performance notes
   apply as written** where the official skill is silent.

Earlier revisions of this file said only "the official skill's proof-engineering
guidance wins", which silently made the axiom gate overridable — the exact failure
mode the gate exists to prevent. If you find a third kind of conflict, resolve it
in that order and record the ruling here.

---

## When to read what

| Question | Read |
|---|---|
| How do I fill a `sorry`, search mathlib, debug a type mismatch? | the official [`lean4`](../lean4-skills/plugins/lean4/skills/lean4/SKILL.md) |
| **An `if`/`ite`/`Bool`-match goal won't close (`split_ifs` is gone; `if_pos`/`if_neg` deprecated)** | [§2a `if` / `ite` / `Bool` goals](#2a-if--ite--bool-goals-stdlib-only--no-mathlib) |
| **`#print axioms` shows `Classical.choice` and I do not know which spelling caused it** | [§2b the leak catalogue](#2b-classicalchoice-leak-catalogue-one-table) — one table, source → probe → clean spelling. Consult this before any dated Append entry. Note the **two `omega` rows are twins**: closing a goal `omega` must *case-split* leaks whether the goal is a `∨` **or a `∧`** — `f_iff.2 (by omega)` for `lo ≤ c ∧ c ≤ hi` leaks, `f_iff.2 ⟨by omega, by omega⟩` does not (found 2026-11-14, five laws at once). **Its twin one layer out: an `if`/`by_cases` that guards a *range* over a variable leaks too** (`if x < 16 then some (f x) else none` at a `Nat` candidate) — put the bound in the value's *type* (`Fin 16`) instead (found 2026-12-04). |
| **`#print axioms` shows `sorryAx`, and I never wrote a `sorry`** | An earlier stage left a stub in the term you are now measuring. `sorryAx` **masks** the footprint you are trying to read, so resolve it before drawing any conclusion about `Classical.choice` — `#print axioms` each cited lemma; the one reporting `[propext, sorryAx]` is the stub. Also worth knowing: a `simp only [...]` set that does not match the actual term shape makes no progress but is *not* an error, so a copied recipe can silently stop firing when the term shape differs. Concrete case (2026-11-05): for a composite `Iso` application leaving `(some (y,u)).bind (fun b => some b.fst) = some x`, adding `Option.some.injEq` to `simp only` does not match that shape — `injection h with hy; subst hy` is what closes it, and the *sibling* combinator's shape (`(some (y,u)).bind fun b => some b.fst`) **is** `simp`-dischargeable, so a recipe copied between two halves of one family can silently stop working. |
| **`rw` fails with "motive is not type correct"** | [§2c change the statement, not the tactic](#2c-motive-is-not-type-correct--change-the-statement-not-the-tactic) |
| **`omega could not prove the goal` on a goal that is true and looks arithmetic** | [§2b-bis](#2b-bis-omega-cannot-do-nonlinear--and-the-workaround-is-generalize-then-omega) — the goal is probably **nonlinear** (a product of two variables). `ring`/`ring_nf` do not exist stdlib-only. `generalize <subterm> = p` so the residue is linear, keep `Nat.div_add_mod` as a hypothesis, then `omega`. Also there: a `foldl` that carries an accumulator needs `induction … generalizing acc`, not `acc = 0`. |
| **A gate wants a theorem mentioning a `def` whose only content is a proved structure field, and the honest proof is `:= rfl`** | [§2d](#2d-a-theorem-written-to-satisfy-a-coverage-gate-is-not-a-law) — **do not write the `rfl`.** A `rfl` on `X.proj = f` where `X := { proj := f }` cannot fail for any edit to `f`, so it is not a law; it converts "the proxy is vacuously satisfiable" into "the gate was gamed" and inflates the theorem count. Leave the `def` allowlisted **with the true reason** instead. |
| How do I lay out a *library* package's namespace, `lakefile`, roots? | [§1 Module & namespace layout](#1-module--namespace-layout) |
| A theorem with ONE hit in the tree: is it dead? (graded DICTIONARY rows; dedupe test fixtures via a qualified citation, not `open`; checking a README's self-claims) | [§29](#29-dead-in-a-lean-tree-is-not-dead-if-it-is-a-graded-dictionary-row-and-dedupe-via-qualified-citation-measured-2026-12-18) |
| Adding the last same-word Lean twins for F* proof steps: same-module rule, no `private theorem`, cast-reading lemma, `List.flatMap` shape, unclosed `namespace Suffix`, integration `#check @Codec.…` | [§33](#33-closing-the-last-56-f-only-names-lean-twins-for-proof-steps-and-the-traps-measured-2026-12-18) |
| `ByteArray` proofs won't reduce / `simp` stalls on a primitive | [§2 Proving over primitives](#2-proving-over-primitives) — and note the version qualifier on the `ByteArray` claim |
| A `partial def`/recursive combinator won't typecheck | [§3 `partial`, coinduction, nonempty](#3-partial-coinduction-nonempty) |
| Notation collision with a reserved token (`\|`, `*`, `$`, `open`) | [§4 Notation & keyword collisions](#4-notation--keyword-collisions) |
| `deriving Repr` fails / `#eval` says "unable to synthesize `MonadEval`" | [§5 Library ergonomics (Repr / #eval)](#5-library-ergonomics-repr--eval) |
| **`split`/`unfold` will not reduce a structure projection; `decide` says "could not reduce"; `#eval` on a relation reports no `Decidable`** | [§5b Reducibility](#5b-reducibility-splitunfold-vs-structure-projections-and-decides-reach) |
| Linking hand-written C into a `lean_exe`; script `lakefile` gotchas; making `-DwarningAsError` stick | [§6 Lake build customization](#6-lake-build-customization-extern-c-ffi-link-script-lakefile) |
| How do I make a parser/codec *fast*? | [§7 Work faster (carrier swap > FFI > compiler)](#7-work-faster-carrier-swap--ffi--compiler-and-lean-on-usize). Quote **ns/element against a measured pure-Lean floor**, never a `×` against `memcpy` — that is a category error for a per-element parser. |
| `rw` fails with "motive is not type correct" on a `Fin`-indexed definition | you are rewriting at the wrong index — see [§2c](#2c-motive-is-not-type-correct--change-the-statement-not-the-tactic); prove a `…_cast` / pointwise lemma instead |
| **A "this predicate is preserved by each constructor" proof gets stuck, and it feels like a tactic problem** | Append: "read the stuck goal as a statement about your predicate" — a *committing* function (`Option`, first-match) needs a predicate about the whole result collection, not "the two agree at the index". Try the hard constructor (`seq`/`bind`) first, and reuse the existing counterexample as the proof that the weaker predicate is insufficient. |
| **A `Fin n` literal-equality goal won't close: `decide` says "could not reduce", `fin_cases` does not exist** | Append: "`fin_cases` does not exist" — `decide` only works when the *outermost* type is `Decidable`-decidable (a function type is not); otherwise `Fin.cases` per index, or `decide` on the *values*. |
| **`linter.defProp`: "Definition `x` is a proposition; use `theorem` instead of `def`"** | Append: "a `Prop`-valued structure must be introduced with `theorem`" — bites on certificate structures (an `Idempotent`, an `Assoc`, or any `…Law` bundle). The `theorem` is not weaker and callers use it identically. |
| A theorem needs two inductions that each depend on the other at a smaller measure | Append: "state them as one conjunction and induct once" |
| `decreasing_by` won't close / `rename_i` gives "too many variable names" | Append: "mirror the working sibling" — copy the file's existing mutual pair, thread the `if` guard as an explicit hypothesis |
| Two `List.attach` lists should correspond and `rw` on `.attach` fails | Append: "read both positionally through `List.getElem?_attach`" |
| How do I time Lean code and trust the number? | Append: the timing entries — a pure call in a loop gets hoisted, folds get deleted; one fresh call per sample, median, data-dependent sink |
| **A plan/task file contradicts the code and I am about to stop and ask** | Append: "the repo's own specification is a first-class tiebreaker". Grep the project's authority documents (README departures table, live spec, module header) for the predicate's name **before** escalating — a "fork" a document settles is a plan defect with a known answer. The tell that you are over-escalating: your options are "keep the definition, fix the prose" vs. "change the definition", and the prose is not what the gate checks. |
| **I wrote a `run_cmd` / lint / CI gate and it is green — can I trust it?** | Append: "a check that is green is not evidence that it runs". **Mutate it in both directions before believing it**: introduce the defect it exists to catch and require a failure that names it, *and* include a control it must not fire on. A green run cannot distinguish "satisfied" from "cannot fire", and this class survives review. |
| **My gate parses a document/text and finds the figures — what is the failure mode?** | Append: "a matcher that cannot find its input must **fail**, not skip". A `splitOn` that finds nothing returns `[]` and a loop over `[]` passes green. Every extractor returns `Option`, every call site `throwError`s on `none`. And **match adjacent, not nearest**: "the nearest `<thing>` before the marker" will, on a deleted figure, reach into a neighbouring table row and compare the wrong number — a failure, but the wrong message. Require the element to follow its label *exactly* so "deleted" means "not found", and prove it by deleting the figure and reading which message comes out. |

The **Append** is a reverse-chronological pile of measured lessons (topic index: axiom
hygiene · `omega` · `simp`/`rw` · cast/`Fin` · carriers & performance · verification-gate
design · proof process).
Its **one authoritative summary is §2b's leak table** — the dated entries are the
raw record, not the place to start.

---

## 1. Module & namespace layout

**Package name *is* the namespace boundary.** Unlike Haskell (`Data.*` is a
cross-package global namespace) or F\* (`Data.Codec`), in Lean each Lake package
owns a top-level namespace named after the package. There is **no shared
`Data.`/`Control.` hierarchy** across packages.

- A `lakefile.toml` `[[lean_lib]] name = "acme"` with `roots = ["Acme"]`
  makes `Acme/` the module root: `Acme/Foo.lean` → module `Acme.Foo`,
  and the package's declarations live under `namespace Acme`.
- To get Haskell's `Data.Acme.Foo`, either name the *package* `Acme` and use
  `Acme.Foo`, or (only if you genuinely want the redundant segment) put a
  `Data/` directory at the root. Convention leans to **no redundant segment**:
  the package boundary already plays the role Haskell assigns to `Data.`/`Control.`.

**`roots` is a module-name prefix, not a directory glob.** `roots = ["Acme"]`
includes module `Acme` (a top-level `Acme.lean`) *and* `Acme.*`
(`Acme/Foo.lean`). The default root for `name = "acme"` is the literal
lowercase `acme` — it will look for `acme.lean`. Explicit `roots = ["Acme"]`
is what makes the *capitalized* directory the root.

**Avoid the type-vs-module self-collision.** A module `Acme.Acme` containing
`namespace Acme` declaring `structure/inductive Acme` yields identifiers like
`Acme.Acme.Acme.iso`. Prefer the description type and the module to have
distinct names, or drop the redundant namespace.

**Naming (mathlib conventions).** Files and types UpperCamelCase; theorems and
`Prop`-valued terms snake_case; functions are named like their return type
(lowerCamelCase). The authoritative source:
<https://leanprover-community.github.io/contribute/naming.html>

**`/-! … -/` (module doc) must come *after* `import`, not before.** A `-!` doc
comment above the first `import` fails with "invalid `import` command, it must
be used in the beginning of the file". Put a plain `/- … -/` block (or `--`
lines) before imports, and reserve `-!` docs for *after* them.

**Block comments *nest*, so an unmatched `/-` or a `-/` inside a doc comment cuts
it short or swallows the rest of the file.** The `-/` half is the one that bites
when writing prose: `left-/right-associative` inside a doc closes the comment at
the `-/`, and the remainder of the line parses as code. The `/-` half is just as
fatal in the other direction — writing `x/-y` to *avoid* the first problem opens
a nested comment that never closes.

Write `left- or right-associative`, never `left-/right` or `x/-y`. A space
separates them safely (`- /` is fine); only the adjacent pair is the trap. Same
rule inside `/-! … -/` module docs.

---

## 2. Proving over primitives

### 2a. `if` / `ite` / `Bool` goals (stdlib only — no mathlib)

These four spellings account for most of the avoidable debugging time on an
`if`-heavy goal. None of the mathlib-era recipes transfer to a stdlib-only build.

**`split_ifs` does not exist on stdlib 4.34** (`unknown tactic`). Every recipe
copied from a mathlib-era codebase that says `split_ifs with hp` will fail. Use,
by preference:

1. `by_cases h : P` (or `cases h : P` when the equation itself is wanted), then
   `simp only [h, ite_true]` / `ite_false`;
2. `exact ite_eq_left h` / `ite_eq_right h` when you already hold the fact (see
   the next bullet — these are *applied*, not rewrites);
3. `cases h : P <;> simp_all` when both branches are cheap.

**`if_pos`/`if_neg`/`if_false`/`if_true` are ALL deprecated → `ite_eq_left`/
`ite_eq_right`/`ite_false`/`ite_true`, and the replacements are *applied*.** All
four are deprecated in 4.35.0, so a repo-wide habit emits warnings that a
`-DwarningAsError` gate turns into build failures. **`if_false` is the one people
forget** — an earlier version of this note named only `if_pos`/`if_neg`, and a
`rw [if_neg h]` → `simp only [h, if_false]` fix then failed on `if_false` instead.
Enumerate the whole family, not the two you happened to hit.

The shapes are `ite_eq_left : c → (if c then t else e) = t` and
`ite_eq_right : ¬c → (if c then t else e) = e` — functions of a proof argument.
Write `exact ite_eq_left h`, or
`rw [show (if P then a else b) = a from ite_eq_left h]`. Bare
`rw [ite_eq_left]` and `.mpr` **do not work**: there is no `Iff` to project, so
`.mpr` fails with `Invalid field 'mpr'` on an expression of function type.

**`rw [ite_eq_left h]`/`ite_eq_right h` fail when the goal's `if` carries a
*different* `Decidable` instance than your hypothesis implies** — `Did not find an
occurrence of the pattern`, or `Type mismatch` on an otherwise identical-looking
`if`. The reliable route is `by_cases h : P` (which introduces the instance the
goal actually uses) and then `exact ite_eq_right h` / `rw [ite_eq_left h]` *inside
its branch*. Rewriting the `if` directly from an already-held hypothesis is the
weaker plan; it works only when the instance happens to be syntactically shared.

**`show` does not unfold a structure's *field*, even when the field is a `let`-free
literal.** At `(inverse i).apply x` the goal is printed in the *composite's* projection
form, and `show (inverse i).unapply x = some s` fails with *"not definitionally equal"*
even though the two are the same function by construction. The reliable route is **to stop
using `show` and state the *equation the structure publishes*** — a composite's `apply`
is its argument's `unapply` by that equation, so `rw` on it (or
`have h' : <the projection's own form> := h`) does the reduction `show` could not. The
version that fails silently is worse than the error: `show` sometimes *succeeds* at
unfolding a plain `def` and then accepts a goal that is not the one you meant, so when a
branch of a struct law closes "too easily", re-read the goal it printed. **Corollary:
a probe written against a struct field will fail on `show`, and the fix is never "change
the statement" — it is "reach the field through the equation the struct gives you".** Same
family as the `split`/`unfold`-vs-projection note (§2d): a structure literal's projection
does not reduce under `split`, so `simp only [<the def>] at h` to expose it first.

**`unfold` on a `def` whose body is an `if` leaves the goal stuck on a
`Decidable`-instance mismatch.** `unfold f` replaces `f c` with the `ite`, and a
subsequent `rw [if_neg h]` then fails to match. Prefer stating the equation as its own
lemma proved *before* unfolding, then rewriting with the lemma
(`f_eq_self_of_not_p`) — callers never see the `ite`. This is the same
shape as the `match`-def trap in module §2c: `unfold` is not the way into a
conditionally-defined body.

**A `match`/`if` on a `Bool` in the goal is a dependent match** A `match`/`if` on a `Bool` *in the goal*, with `h : b = true` in context, is a
*dependent* match — and the two obvious fixes both fail.

```lean
theorem tl (b : Bool) (h : b = true) :
    (match b with | true => (1:Nat) = 1 | false => (0:Nat) = 0) = True := by
  subst h; rfl
-- error: Tactic `rfl` failed: The left-hand side
--   match true, ⋯ with | true, h => 1 = 1 | false, h => 0 = 0
-- is not definitionally equal to the right-hand side  True

theorem td (b : Bool) (h : b = true) : (match b with | true => True | false => True) := by
  cases b
-- error: Dependent elimination failed: Type mismatch when solving this alternative:
--   motive (true = true) but is expected to have type  motive x✝
```

`cases b <;> simp_all` closes both. The alternatives: restate so the match is not
dependent (move the discriminee into a hypothesis), split the claim into a
`_true`/`_false` lemma pair, or write `if h : p then …` so the fact is in the
branch. **Note the failure mode is *not* a `Classical.choice` leak** — it is
dependent elimination, so `#print axioms` will not hint at it. Do not go looking
for a leak here.

**`split` and `simp_all` both run a simp, and both can exceed the default step
limit on a many-binder `match`.** On a closed goal, `split` (whose internals simp)
reports the unhelpful `simp failed: maximum number of steps exceeded`, and
`simp_all` fails the same way — the culprit is the *arity* of the scrutinee's
pattern, not the mathematics. Reproduced porting a lemma between two similarly
shaped definitions: a 4-binder `match` closed fine with `split; · decide; · decide`,
while the 8-binder sibling blew the limit at the `split` line itself.
**When the whole goal is a closed `Option`/`Bool`-valued reduction, skip the
ladder entirely: `unfold f; decide`.** `decide` evaluates the closed term without
walking the branch structure, so arity is irrelevant. Reach for `split` only when
the branches need *different* arguments — and if the goal is closed, they don't.

**A `Prop`-valued structure must be introduced with `theorem`, not `def`.** If a
structure's only fields are `Prop`s, Lean's `linter.defProp` fires under
`-DwarningAsError` with *"Definition `x` is a proposition; use `theorem` instead of
`def`"* — and the fix is exactly that. This bites on the small **certificate**
structures a library tends to define (`Idempotent`, `Assoc`, any `…Law` bundle
whose fields are propositions): a `def nz : LawBundle S := ⟨proof⟩` links fine
in an interactive session and fails a `warningAsError` build.

```lean
structure LawBundle (α : Type) where
  idem : ∀ x, f (f x) = f x

-- fails: "Definition `law` is a proposition; use `theorem` instead"
def law : LawBundle α where idem := proof

-- fine, and it is still a definitional value you can pass around
theorem law : LawBundle α where idem := proof
```

The `theorem` is not weaker: a `Prop`-valued type has at most one inhabitant, so the
"value" carries no data worth preserving definitionally, and `theorem` still
elaborates the `where` block normally. Callers use it identically.

**An estimate of "how many laws will this need" is unreliable in both directions.**
Measured while replacing a 24-theorem subsystem with a small shared pre-pass: the
plan estimated "~8 theorems in" and the reality was **18**, because the estimate
counted the *laws one would want* and not (a) the intermediate arithmetic a proof
actually requires, nor (b) that a `Prop`-valued structure costs an extra
declaration of its own. The **net** delta came out near the estimate only because
a separate over-count cancelled it — which is the failure mode to distrust: a
right answer from two wrong parts. Record the decomposition (deleted / added /
net), never the net alone.

### 2b. `Classical.choice` leak catalogue (one table)

The material below is the whole of what this project has learned about
`Classical.choice` appearing in a law that should be `[propext, Quot.sound]`-only.
It used to be scattered across seven dated entries; consult **this table first**, and
add a row (not a new scattered entry) when you find a new shape.

| leak source | how it looks | clean spelling |
|---|---|---|
| **`decide_eq_true (by omega)` on a *disjunction*** | `decide (A ∨ B) = true` closed by `decide_eq_true (by omega)`; `omega` case-splits the disjunction, pulling in choice. Reports `[propext, Classical.choice, Quot.sound]`. | Build the disjunct: `decide_eq_true (Or.inl ⟨a, b⟩)` / `Or.inr h`, and let `omega` close only the arithmetic leaf. Probe: `theorem t (n : Nat) (h : 65 ≤ n ∧ n ≤ 70) : decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 70)) = true := decide_eq_true (by omega)` — dirty. Same theorem with `decide_eq_true (Or.inr h)` is clean. |
| **`by omega` proving a *conjunction* handed to an `Iff`/structure constructor** (`omega`-on-a-`∧` is the disjunction row's twin, found 2026-11-14) | `inWin_iff.2 (by omega)` where the goal is `lo ≤ c ∧ c ≤ hi` reports `[propext, Classical.choice, Quot.sound]`; the identical proof with the pair built by hand is `[propext, Quot.sound]`. Five laws in one module leaked this way before it was found. | Build the constructor's arguments: `inWin_iff.2 ⟨by omega, by omega⟩` — one `omega` per component, never one `omega` for the whole `∧`. **The generalisation:** the leak is not "`omega` and disjunctions", it is *`omega` closing a goal it must case-split*. A `∧` it splits is the same defect as a `∨`. Corollary: if `#print axioms` dirt appears right after introducing a definitional-`Iff` `…_iff` lemma, look at how its *arguments* were proved, not at the lemma. |
| **Dependent `cases`/`match` on a term whose length *equation* is in context** (`xs.length = 1 ∨ xs.length = 2`, `xs.length = k`) | leaks even when every cited lemma is clean | Restate the hypothesis numerically (`1 ≤ xs.length`, `xs.length ≤ 2`) or derive the index from the term, so the match stays non-dependent. **Bisection is goal-shaped:** shrinking the body to `⟨_, rfl⟩` works only when the goal is a sigma/`∃`; on a `decide … = true` goal it does not even typecheck, so prefer rewriting the *proof shape*. **Strongest form when the goal conjoins a length fact** (proved 2026-11-05): do not conjoin it at all — split the `↔` into the two directions, and prove the *reverse* direction by **recursing on the list** with the length written as `xs.length` (derived from the term) instead of on the `Nat` with `xs.length = k` in scope. Concretely a `Rel (count k p) xs ↔ xs.length = k ∧ repeatRel p xs`-shaped claim was a 1-law induction that leaked; split into three (induct on `k` twice, **induct on the list** for the reverse direction) plus their conjunction it is 4 laws, all `[propext]`-only. Corollary already in the row: **never thread an abstract `k` plus an equation when the term can supply the index.** |
| **`split` on a `match`-with-a-named-equation**, and **an anonymous `by <tactic>` proof inside a `match` arm** | the unfolding lemma is dirty while its statement and every lemma it cites are clean | Make the bound an **ordinary parameter** rather than something derived by a tactic inside the arm (a subtype's `≤` field passed straight through), after which the `conv => lhs; rw [f.eq_def]; dsimp only; rw [h]` recipe works. Diagnostic: `#print axioms` each cited lemma in turn; if all are clean, the arm or `split` itself is the source. |
| **`split` on a plain two-arm `if`** (2026-11-15) | `split at h` / `split` on `if c then a else b` where `c` is a `Bool` equality (`p d = true`) — the case split is dependent on the discriminee's *proof*, so it reaches `Decidable`. Dirty; compiles with no error. | **`by_cases h : c = true` then `rw [ite_eq_left h]` / `rw [ite_eq_right h]`.** Same shape, `[propext, Quot.sound]`-only. (Distinct from the row above: that one is a `match` with a named equation; this one needs no `match` at all.) Also on the deprecated-name list in 4.35.0: `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, and `if_true`/`if_false` → `ite_true`/`ite_false`. |
| **`omega` with a *disjunction in the context*** (2026-11-15) — the disjunction rows' **context** twin, and the sharpest form | `have h : p (n : Nat) = true := by rw [p_iff]; omega` with `h48 : n = 48 ∨ n = 49` **in scope**. Dirty. The *same goal* with no disjunction in context is clean, which is why bisecting the goal shape finds nothing. | Case-split the disjunction **first**, so `omega` never sees it: `rw [inWin_iff]; rcases h48 with h \| h <;> exact ⟨by omega, by omega⟩` (or one line per branch). **The rule, now three-sided:** `omega` leaks whenever it must **case-split to reach the goal** — a `∨` *in the goal*, a `∧` *in the goal*, or **a `∨` in the context**. So `#print axioms` any lemma whose context holds a disjunction, even when the goal is plain conjunction-free arithmetic. |
| **`simp`/`rw` reaching a classical lemmas' route** — e.g. `simp [f]` that passes through `List.length_ofFn` | looks like an innocent simp-set choice | Replace with the direct lemma: `show (List.ofFn s).length = n; exact List.length_ofFn` reports `[propext]` where `simp [f]` reported `[propext, Classical.choice, Quot.sound]`. Common at a **transport lemma**, which is exactly where it recurs. |
| **`omega` on a `Nat`-subtraction trichotomy**, or **`omega` asked to derive a modulo *existential*** | `omega` picks a branch classically | Case-split on `Nat.le_total` first, and state the *equational* form: `n = 4 * k → n % 4 = 0` **is** in `omega`'s fragment and closes clean; `∃ k, n = 4 * k` from `n % 4 = 0` is not, and `omega` cannot *use* a modulo hypothesis. |
| **`simpa`/`simp` discharging a *dependent index-validity* goal** on a `Fin`/`Array`/`List` bound (2026-11-06) | a transport like `(List.ofFn s)[i.val]'(by simpa using hi) = s _` reports `[propext, Classical.choice, Quot.sound]`; the *same proof* with the bound written out is `[propext, Quot.sound]`. The `Array`/`List` sizing simp set reaches classical logic — the sibling of the `List.length_ofFn` row above, and it recurs at exactly the same place (a transport lemma) | **Never let `simp` discharge an index-validity goal.** Write the `Nat.lt_*` proof: `Nat.lt_of_lt_of_eq i.isLt (size_lemma s)`. Version note: `Array.getElem_mk` and `Array.getElem_eq_getElem_toList` **do not exist** in 4.35.0 — the `Array`→`List` read bridge is `Array.getElem_toList`, applied with `←`; then `List.getElem_ofFn`. |
| **`Array.extract`'s readback** (`Array.toList_extract`, `Array.getElem_extract`) | both report `[propext, Classical.choice, Quot.sound]` on 4.34 **and still on 4.35.0** (re-checked 2026-11-05), so *every* route that reads an `Array.extract` back as a list inherits it | There is no clean route: design around it. `Array.ext'` is innocent — check the individual lemma, not just the tactic. Honest fallback when the fast transport is worth having is a recorded decision plus a measurement, never a weakened statement and never a `sorry`. |
| **An *inline* `by omega` — or any anonymous `by <tactic>` — in a dependent `Fin`/`Subtype` proof position** (2026-12-04; the `simp` row above's twin, and the form that hides best) | `⟨c.toNat - 48, by omega⟩ : Fin 16` inside a **statement**, then used at a *non-reducible* index (`parseHex (nibbleByte v)`), reports `[propext, Classical.choice, Quot.sound]` while every lemma it cites is clean. The proof term is a metavariable the elaborator fills classically when the hypothesis it needs (`hv : v.val < 10`) is not synthesizable at the use site. It is not the `omega` being wrong — the *placement* is. | **Name every bound as its own lemma**, taking the hypothesis it needs: `theorem parseHex_dec_bound (c : UInt8) (h : 48 ≤ c.toNat ∧ c.toNat ≤ 57) : c.toNat - 48 < 16 := by omega`, then build the `Fin` from `parseHex_dec_bound c h` — no `by omega` in the term. Same rule for `UInt8.ext`/`Fin.ext` round trips through a fixed-width vector. **Generality:** an anonymous `by` term in a type is a tactic run at an *unknown* context; hoist it to a named lemma with explicit hypotheses and the leak goes away. `by omega` opening a *silent* dependent context is where it is least visible, which is why `#print axioms` each leaf (as the row above says) is the only way to see it. |
| **A `by_cases`/`if` on a *variable* whose value must be read out of the branch** (2026-12-04; the inline-`omega` row's twin, one layer *out* from `Fin`) | An `Iso`-style structure whose `unapply` refuses an out-of-range value — `unapply x := if x < 16 then some (hexEncode x) else none` over a **`Nat`-valued** candidate — makes the law prove `x < 16` **inside** the `mp` branch. Measured: such a structure, its `hfix`-style helper and the composition built on it all read `[propext, Classical.choice, Quot.sound]`, while every lemma they cite (`spec`-form contract, bound lemma, alphabet round trip) is `[propext, Quot.sound]`. Budgeting for "an inline `by omega` in a `Fin` position" does **not** cover this: there is no `Fin` and no anonymous `by` — the branch *decides* at a variable and the readback is a transport of `x`'s bound. | **Put the bound in the value's *type*, not in an `if`.** The same leaf as `Iso _ (Fin 16)` has a total `unapply` (`some (hexEncode v.val)`, no test) and needs no branch: the bound arrives as `v.isLt`, which is data, not a decision. If the consumer's value type is a bare `Nat`, that is a *design* choice with a footprint cost, and the honest move is to say so at the declaration — not to hunt for a tactic fix. **Generality:** when a struct field's `if` guards a *range*, the range belongs in the type; an `if` that survives into a law is a proof obligation the elaborator may discharge classically. Corollary for review: measure the *whole* structure (`#print axioms` the `def`, not only the lemmas it cites) — the per-lemma table can be entirely clean and the assembled value dirty. |
| **`decide` on a `Perm` (or any dependent list relation) in a `[propext, Quot.sound]`-gated law** (2026-11-24) | `theorem t : (xs ++ ys).Perm ["a","b"] := by decide` **closes**, and reports `[propext, Classical.choice, Quot.sound]`. `Perm` is a dependent inductive over a list whose element equality is needed on the way down, so the `Decidable` instance search ends at `Classical.propDecidable`. Nothing in the goal *looks* classical. | Replace the relation with an **equality against the literal** of the same strength: `xs ++ ys = ["a","b"]`. It is decidable by `decide`, `[propext, Quot.sound]`-only, and it usually pins *more* (the order too). Where the intent really is "some permutation", state it as `xs.length = n ∧ ∀ x ∈ xs, …` rather than as `Perm`. **Generalisation, and the cheap test:** any *inductive relation over a list* (`Perm`, `Sublist`, `Nodup`-adjacent) is a suspect; if a `decide`-closed relation goal is dirty, rewrite it as an equality or a `Bool`-valued predicate (`xs.all (fun x => ys.contains x)`), which `decide` reduces structurally. |

**Three rules that keep this table honest.**

- **An *isolated* probe is often clean while the in-context use leaks.** The leak
  needs the surrounding generated context (a `_proof_*`, a `match` arm, a
  recursor's motive). So a clean `#print axioms` on a hand-written minimal
  restatement does **not** refute an entry here — reproduce it in place. The
  converse also holds: a dirty result on an isolated probe (the first row) is a
  genuine leak.
- **Check the *context*, not only the goal.** Three separate leak rows are about
  `omega`, and the third was invisible for a year because every bisection asked
  what the *goal* looked like. `omega` case-splits whatever it needs — a `∨` or
  `∧` in the goal, or **a `∨` sitting in the context** — so the question to ask
  before believing a footprint is "what is in scope", not "what am I proving".
  Concretely: a `[propext, Quot.sound]`-clean arithmetic-with-a-guard proof
  became dirty purely because one hypothesis was a disjunction.

**`Option.ne_none_iff_exists` gives `some x = o`, not `o = some x`.** After
`rcases … with ⟨x, h⟩`, apply `h.symm` before `simp [encode, …]` to reduce a
`match o with | some x => …`.

**`ByteArray` operations: which ones reduce depends on the version — check before
reaching for `List UInt8`.** On **Lean 4.32+** (still true on 4.35.0, our current
toolchain): `ByteArray.append_assoc` exists
(`a ++ b ++ c = a ++ (b ++ c)`), and `(a.push b).data = a.data.push b` is `rfl`
(that is the `data_push`-family projection, not a claim that `.push` itself is
transparent). On **Lean ≤ 4.30** this was *not* so: `ByteArray.append`, `get!`,
`extract` and `size` were FFI/`copySlice`-backed and did **not** unfold under
`simp`/`rfl`, so `(a ++ b) ++ c = a ++ (b ++ c)` had no mechanical proof, because
`ByteArray.ext` reduces to element-wise `Array` goals rather than `List` ones.

Do not generalise the ≤ 4.30 limitation forward. Before you model a sequence as
`List UInt8` "because `ByteArray` won't reduce", run `#check` on the specific
lemma you need (`ByteArray.append_assoc`, `ByteArray.data_*`, `Array.extract`
lemmas) — on a current toolchain most of them are there, and only the genuinely
opaque ones (notably the `extract` readback, which pulls in `Classical.choice`;
see the leak catalogue) force the `List` detour.

**Rule:** when a law must be *proved* (`rfl`/`simp`/`induction` only), check for
the `Array`/`ByteArray` lemma **first** and fall back to a `List UInt8` model only
for the operations that are genuinely opaque. In `Option`/`Except` code, write
interpreters with **explicit `match`, not `do` notation** — `do` desugars to
`Monad.bind` (`[implicit_reducible]`), which `rw`/`simp` will not reduce, so a
goal like `(do let __discr ← .ok (a, r); …) = …` gets stuck. Nested `match`
is definitionally transparent and closes by `rfl`.

**Name the substrate and the transport differently.** Give the proof substrate a
*reducible alias* (`abbrev Sig : Type := List UInt8`), so every `List` lemma
applies for free (a *newtype* would block the `simp` reduction the proofs live
on). Give the packed executable surface a *distinct* newtype (`structure Buffer
where byteArray : ByteArray`) — "proof model" and "run model" are different types
with different questions, not two names for one thing. Route the transport
`toBytes`/`ofBytes` through `Buffer.byteArray.data` (the stored `Array`) rather
than `ByteArray.toList` (see changelog).

**A transport *barrier* is not a faster run model — write a native array recursion +
prove it equal (the F* two-tier split).** A `decodeBuffer` defined as `(decode d
b.toBytes).map …` still materializes the whole `List` and runs the list interpreter, so it
keeps the `List` cons-cell cost. The F*/miTLS/EverCrypt move is to (a) keep the pure spec
over `List`/`Sig`, (b) define the *run model* natively over an `Array` + a `Nat` index —
`decodeArray d a i : List (α × Nat)` reading `a[i]`, remainder an index, never cons-peeling a
byte list — and (c) prove **one** refinement lemma `decodeArray_eq : decodeArray d a i
≡ decode d (a.data.drop i)` by induction on `d` + `Array`↔`List` lemmas. Every spec-level law
then transfers by `rw [decodeArray_eq]`; you never re-prove `roundtrip`/`decode_spec`. Use
**`Array UInt8` (via `ByteArray.data`), never `ByteArray` itself**, as the run-model carrier:
`a.data`/`List.toArray`/`Array.toList` reduce under `simp`/`rfl`, while `ByteArray.get!`/
`.extract` are FFI-opaque and stall every law (the `lean`-skill §2 rule). This is the
"work faster without FFI/compiler" tier; the "fastest possible" (compiler/`@[extern]`) is a
separate, later change.

**The compiler/`@[extern]` tier: two `@[extern]` forms, and prefer the one with an
elaborating body.** To splice trusted, GC-less C into an already-proved run model without
touching the extraction pipeline, `@[extern]` has *two* shapes: (1) `opaque`/`constant`
(no Lean body — pure trust, nothing reduces in proofs), and (2) **`def` with an elaborating
body** — the stdlib `ByteArray` pattern (`@[extern "lean_byte_array_fget",
implicit_reducible] def get … | ⟨bs⟩, i, _ => bs[i]` in `Init/Data/ByteArray/Basic.lean`:
`size → lean_sarray_size`, `get! → lean_byte_array_get`, `copySlice → lean_byte_array_copy_slice`,
`hash → lean_byte_array_hash`). Shape (2) is the right tool for a proven codec: the Lean body
still elaborates and reduces, so refinement lemmas keep closing `[propext, Quot.sound]`-only,
and the C symbol is a *named, isolated trust seam* (the F\*/KaRaMeL `[@@noextract_to "krml"]
// primitive` posture). Verify the emitted `.lake/build/ir/<Module>.c` actually calls the
symbol (not the body).

**"GC-less C" is a type-mapping decision, not a runtime you write.** Lean's one C generator
(`Lean.Compiler.LCNF.EmitC`) emits a boxed/GC'd representation unconditionally (`Nat`→bignum
`lean_object *`, `List`→cons cells + RC, closures→`lean_alloc_closure`), and `EmitLLVM.lean` is
the other backend — there is no stock "unboxed C" target. F\*'s KaRaMeL shows the no-GC shape:
generated C links only `krmllib.h` (macros + typedefs), machine ints → `uint8_t`/`uint32_t`/…,
`Prims_string` → `const char *`, byte slice → `{uint32_t length; const char *data;}`, heap =
libc `malloc`/`free`, stack `push_frame` = plain C stack, **no GC anywhere**. The mechanism is
primitive *type mapping* (`[@@noextract_to "krml"] // primitive`), which is exactly Lean's
`@[extern]` idea applied to types. A real Lean equivalent = a new backend (`EmitNoGC`/`EmitCStar`
+ a representation/boxing pass + a driver flag) at the `EmitC`/`EmitLLVM` seam, i.e. a *compiler
backend*, not a `lake` library; the `@[extern]` fast path (shape 2) is the stopgap that lands
first. **Where those files are** (`Lean/Compiler/`): emission is per-`Decl` at the end of the LCNF
pipeline (`PassManager.run` in `LCNF/Main.lean` → `IR.toIR`/`IR.compile`); the C backend is
`LCNF/EmitC.lean`, the LLVM one `IR/EmitLLVM.lean` (+ `LLVMBindings.lean`); the representation
decisions a no-GC target must replace live in `LCNF/ExplicitBoxing.lean`, `LCNF/ExplicitRC.lean`,
`LCNF/MonoTypes.lean`, `LCNF/BaseTypes.lean`. A new emitter sits **parallel to `EmitC.lean`**
and is selected by a driver flag — it is a patched `lean`, not a post-pass over the `.c` that
`EmitC` already emitted.

**`WellFounded.fix` + an outer `match` on the input produces an unreducible two-arg
`match s, ih` — and the `ih` argument type fixes `s` to the scrutinee.** A `fix` body
written `(fun s ih => match s with | [] => … | b :: rest => … ih rest …)` elaborates to
`match s, ih with`, and `rw [WellFounded.fix_eq]` then `cases s` leaves `match [], …`
*not* reduced — the `ih`'s relation type mentions the match-scrutinee (`head✝ :: tail✝`), not
the outer `s`, so subsequent `simp`/`change`/`rfl` stall. Fixes that work: (a) avoid the outer
match entirely — write the `[]` base case as the *empty-list* branch of the recursion's own
list argument (as a `fold`-style repetition does with an empty-list seed); or (b) if the match is
authentic, pass the *scrutinee term* (`b :: rest`) — not the outer binder `s` — to the helper
so the `ih` type and helper's `s` parameter are syntactically the same term. Test the base
leaf (`some [] ≠ none`) with `unfold …; rw [WellFounded.fix_eq]; change some [] ≠ none; simp`
rather than `rfl`, because the negated/monadic goal does not reduce the `match` on its own.

**`List.mem_attach l a : a ∈ l.attach` takes the whole Subtype, not the proof.** To show
`⟨(x, s₁), hm⟩ ∈ l.attach`, write `List.mem_attach l ⟨(x, s₁), hm⟩` where the argument is the
`{ p // p ∈ l }` element; it is a *theorem* (not a constructor or iff), so do not project
`.2` off it. Conversely `List.mem_flatMap`/`List.mem_map`/`List.mem_filterMap` are **not**
`[simp]` — `rw` them explicitly when destructuring an `attach`-ed `flatMap`.

**`Except.ok a >>= f` reduces to `f a`** by `rfl` (`Except.bind` is a `match`)
— but only if you are *not* in `do` notation. Use it to keep roundtrip proofs
mechanical.

**`@`-notation makes instance-implicit constructor args explicit in patterns.**
Matching a constructor that stores an instance (e.g. `pure {α} [DecidableEq α]`)
with a bare `| .pure _ => …` can stall on "typeclass instance problem is stuck
(DecidableEq ?m)". Write the `@`-prefixed form (`| @List.cons _ _ _ => …`) to match the
instance positionally. Conversely, the stored instance is *recovered* in a `match` branch,
so a decoder/encoder needs no `[DecidableEq α]` in its own signature — the
constructor supplies it.

**`induction` auto-generalizes trailing hypotheses; still pass them as IH args.**
`generalizing x` is flagged "Unnecessary" when `x` already appears in the goal,
but the induction hypothesis then binds them in order (`∀ x (h : P d) …`), so
invoke it as `ih a h hs r` (value first, then hypothesis), never `ih h hs r`.

**Well-founded recursion over a measure: the `WellFounded.fix` idiom.** To define a
function that recurses on a `measure : α → Nat` rather than a structural argument:

```lean
noncomputable def go (measure : α → Nat) (h : ∀ a a', step a = some a' → measure a' < measure a)
    (a : α) : β :=
  WellFounded.fix (InvImage.wf measure Nat.lt_wfRel.wf) (fun a ih =>
    match ha : step a with
    | none => …base…
    | some a' => …ih a' (h a a' ha)…
  ) a
```

The recursion equation is **not** `rfl` — it is `WellFounded.fix_eq` (`unfold go; rw
[WellFounded.fix_eq]`). The `measure`/`h` pair is the honest replacement for a bare
"it terminates" prose claim, and keeps the result `[propext, Quot.sound]`-only.

**Don't `simp [defWithTerminationBy]` — it loops on the recursion equation.** A `def` with
`termination_by`/`decreasing_by` becomes `@[irreducible]` and `simp [f]` on its recursion
equation loops (the RHS contains the recursive call). Use `rw [f.eq_1]` (the auto-generated
equation) or `unfold f` + `rw [WellFounded.fix_eq]` instead.

**Dependent `match h : e with` won't reduce under `simp`, but `rw [h]` does.** A
`match h : e with | none => … | some (x,y) => …` (the dependent, hypothesis-carrying form)
resists `simp`/`rcases` when `e` is a free term. To reduce it in a hypothesis `hf`:
`rw [propEq] at hf` (rewrite the scrutinee to a constructor literal, e.g. `none`), then the
match reduces. For the proof-carrying `getLast h`-style arguments, prefer the `Option`
variant (`getLast?`) and `List.getLast?_eq_some_iff : xs.getLast? = some a ↔ ∃ ys, xs = ys ++ [a]`
to avoid a `List ≠ []` proof argument that breaks `rw`'s motive.

**A rewrite under a *dependent argument* is not a `rw`, `subst`, or `generalize`
(2026-11-06).** Rewriting inside `f h (size) (cast … x)` — where the index and the value
are both arguments — fails three ways: `rw [show size = n from …]` reports "motive might
not typecheck"; `subst hs` reports "Dependent elimination failed" when the equation is in
the wrong orientation; `generalize hk : size = k at *` does not capture the occurrence
inside the argument at all. The fix is the same one this section states: **change the
statement, not the tactic.** Prove a helper whose arguments are *abstract*
(`(k : Nat) (hk : k = n) (a : Sig k) (ha : a = cast (congrArg Sig hk.symm) s) :
f h k a = f h n s := by subst hk; subst ha; rfl`), then feed it the concrete terms. Two
`subst`s in the orientation the hypotheses were stated in do what no `rw` can.

### 2b-ter. A tactic refusing a goal is not a tactic being broken — check the goal's truth value first

**Measured 2026-11-29, and it cost a session.** The conclusion reached was "`omega` is broken
for `<` on `Nat`", from goals like:

```lean
example (n : Nat) (h : (0:Nat) < n + 1) : False := by omega   -- omega refuses
```

`omega` is **correct**: `0 < n + 1` holds for every `n`, so that goal is **false** and has no
proof. The same tactic closes the true sibling in one step:

```lean
example (n : Nat) : (0:Nat) < n + 1 := by omega                -- passes
```

**The rule.** When a tactic reports "could not prove", establish whether the goal *is* true
before suspecting the tactic. A false goal produces exactly the same message as a goal
outside the tactic's fragment, and the two have opposite fixes:

| the goal is | the message means | fix |
| --- | --- | --- |
| **false** | the tactic worked | fix the statement — you inherited a false premise |
| true, in the fragment | a real tactic bug or an unsimplified subterm | `generalize` (§2b-bis), or `simp only` to expose it |
| true, outside the fragment | out of scope | nonlinear → §2b-bis; else a manual proof |

The concrete trap that produces this: a hypothesis you were **handed by a plan or a spec**.
`List.range (n + 1)` reads like `1 .. n` and is `0 .. n`; a bound stated as "false at the
boundary, true for `1 ≤ n`" is then false everywhere. When a plan hands you a hypothesis,
check that the hypothesis is not the thing that is wrong — the compiler will refuse the
proof and look like the suspect.

**And the sibling failure from the same session:** a theorem was reported as "proved and
compiling" that had been lost in an edit and was never in the tree. `grep` for a declaration
before claiming it exists; do not reason from a scratch file you remember having seen build.

---

### 2e. A gate that classifies by body *shape* will mis-read a structural recursion — spell it `by induction`

**Verification-design, next to §2d.** An axiom gate that decides "is this declaration a
structure-field projection?" by inspecting the **body** reads a structural recursion written
to the equation compiler as though it were a projection.

```lean
-- the elaborated body is `fun ps h => List.brecOn ps …`
theorem f {α : Type} : ∀ (ps : List (Codec α)), P ps → Q (choice ps)
  | [], _ => …
  | p :: ps, h => …        -- recurses on `ps`
```

`List.brecOn`'s own body does not peel to `Expr.proj`, but the classifier's *operand
recursion* does not stop at the root, so the declaration gets classified as a
projection — after which a completeness arm demands it be allowlisted, which **removes a real
theorem from the gated universe with no `#print axioms` check**. The arm firing is the arm
working; the classification is what is wrong.

**Two fixes, and the first is better:**

```lean
-- preferred: a `by` block. The body roots at `List.rec` and classifies correctly.
theorem f {α : Type} (ps : List (Codec α)) (h : ∀ p ∈ ps, P p) : Q (choice ps) := by
  induction ps with
  | nil => …
  | cons p ps ih => …
```

1. **Write such theorems with `by induction`**, not as `∀ x, … | pat => …` pattern matching.
   It is also the more readable spelling for anything with a hypothesis to thread.
2. If the classifier must be fixed instead, exclude recursion machinery (`brecOn`, `recOn`,
   `rec`, `casesOn`, `fix`, `below`) **at the root** of the body only — a value recursion
   nested *inside* a projection handoff is still the projection it is.

**Then measure whether your exclusion does anything.** After rewriting the theorem, the
exclusion reclassified **0** declarations on that tree. A gate exclusion is a filter, and a
filter needs a denominator (see the "three numbers" rule below): report *how many bodies it
matches*, *how many real projections exist*, and *how many it hides*. An exclusion with no
firing case is dead code — keep it, document it as dead, and **do not claim a mutation test
that does not fire**. The same session's companion check: removing leaves from another
projection predicate looked like cleanup and was refuted by the **validity** arm in one build,
costing five declarations their classification. **Every two-sided gate predicate should be
mutated with both arms listening before it is changed.**

---

### 2b-bis. `omega` cannot do nonlinear — and the workaround is `generalize`, then `omega`

Not a leak row (it does not produce `Classical.choice`); it produces **"omega could not
prove the goal"** on a goal that is true and whose parts are all in `omega`'s fragment, because
the goal contains a *product of two variables*. Measured 2026-11-15, in the
`beVal` bridge). Concrete goal, after `Nat.div_add_mod` has been rewritten in:

```lean
-- true, but omega cannot: `p` and `acc` are multiplied
(acc * 256 + b) * p = acc * (p * 256) + b * p
```

**The recipe that works**, in order:

1. `generalize <nonlinear-subterm> = p` so the *remaining* goal is linear in the new name;
2. keep the two `Nat.div_add_mod` equations as hypotheses (`have hA := Nat.div_add_mod n 4`);
3. `omega` now closes the linear residue.

**Two failures worth not repeating.** `ring` and `ring_nf` **do not exist** without mathlib, so
a nonlinear `Nat` identity has no one-tactic close in stdlib-only code. And `generalize … at *`
on a `Nat` literal with nested numerals can hit "maximum recursion depth has been reached" —
prefer `generalize h : expr = x` without `at *`, or `congr 1`-free `show …` restatement.

**Related, and the more common form:** a `List.foldl`-based definition whose recursion starts
from a **carried accumulator** cannot be characterised by an induction at `acc = 0`. Write the
lemma as `f (bs) (acc) : bs.foldl g acc = acc * k ^ bs.length + <from-zero form>` with
`induction bs generalizing acc`. Measured failure: the `acc = 0` form proved fine for `[]` and
then could not reach the `cons` step, because the step needs the lemma at `acc = b.toNat`.

---

### 2d. A theorem written to satisfy a coverage gate is not a law

This is a **verification-design** lesson, kept next to the leak catalogue because both are
about "the check is green and the thing it checks is hollow".

**The shape.** A def-coverage arm requires every public `def` to be *mentioned* by some gated
theorem's type. A `def` whose content is a **structure projection already proved at the
definition site** cannot be mentioned honestly, because any theorem mentioning it is `:= rfl`.
The shape is always the same:

```lean
structure S where apply : α → β
def s : S := { apply := f }
theorem s_apply (a : α) : s.apply a = f a := rfl
```

**No edit to `f` can break `s_apply`** — the projection moves with the field — so the
theorem constrains nothing. (Measured 2026-11-15, when seven such theorems were written
to satisfy one coverage arm; the shape above is the general form.) They were written
because the arm refused an allowlist drop, which is fitting the measurement rather than
proving something.

**The rule.** When a gate demands a mention and the honest statement is `rfl`, the answer is
**not** to write the `rfl`: it is to leave the `def` on the allowlist **with the true reason**
("`Iso`-law-as-field; the ties constrain the `apply` projection, which *is* named by a gated
theorem"). That reason is checkable and true. Writing the theorem instead converts "the proxy
can be satisfied vacuously" (documented, acceptable) into "the gate was actually gamed"
(not acceptable), and it inflates the public-theorem count, making the law surface *look*
better while it is unchanged.

**Detection:** `grep -n ':= rfl' ` over the new theorems. A `rfl` proof of `X.proj = f` where
`X := { proj := f }` is this defect. The tell in review is a commit message that explains the
theorem by the *gate* ("so the allowlist could drop N entries") rather than by a fact about
the program.

---

### 2c. "Motive is not type correct" — change the *statement*, not the tactic

A rewrite fails when it must abstract over a term that other hypotheses or the
goal's own type depend on. The three shapes below account for nearly all of it,
and the fix is always structural.

1. **Rewriting under a `List.attach`.** `l.attach` carries a `Membership` proof
   per element, so any term mentioning `x ∈ l` depends on `l`; `rw [h]` on `l`
   then fails. Fix: take the list as a **parameter** and `cases`/`induction` on
   it — never rewrite it. (`cases d` then
   `simp only [List.attach_cons, List.cons.injEq, Subtype.mk.injEq]` reduces both
   sides, and the pair is then proved by transitivity.)
2. **Rewriting an index that a dependent type packs.** `rw [hk]` inside
   `f ⟨n, s⟩` cannot abstract because `s : Carrier n` mentions `n`. Fix: state the
   lemma with the index **abstract and the equality as a hypothesis**
   (`∀ k t, k = 0 → f k t = …`), so the caller supplies the arithmetic and no
   in-place rewrite is needed.
3. **Rewriting a length inside an indexed type.** `T (n - m)` and `T k` with
   `k = n - m` are numerically equal but **not definitionally equal in the
   `T (·)` position**, so an induction hypothesis at one cannot be used at the
   other. Fix: write the *lemma's statement* using the form the recursor actually
   produces; the mismatch then never arises. Do not try to transport it.
4. **A `simp only` goal containing a dependent `if`/`dite`.** `simp only [f, g]`
   unfolds `f`/`g` **inside the scrutinee's type**: `if h : i.val < f n then a else b`
   becomes `if h : i.val < 0 then a else b`. Verified minimal reproducer — with
   `def mylen (n : Nat) : Nat := 0`, the goal `(if h : i.val < mylen n then i.val
   else 0) = i.val` shows `i.val < 0` after `simp only [mylen]`. A lemma stated at
   the `f n`-spelling still has the right *term*, but the goal no longer resembles
   it, so `rw` reports "did not find the pattern" while the hypothesis you hold is
   literally the right equation. Fix: prefer `unfold` + targeted `rw` (or `conv`)
   over `simp only` in such a goal, or state the helper **at the variable length**
   (`∀ k, …`, with `k := f n` supplied by the caller) so nothing gets rewritten
   inside a scrutinee's type.

**Diagnose with a failing `example`, not with a remembered error message.** When a
rewrite is stuck, the first thing to write is a two-line `example` isolating the
mechanism you think is responsible, asserted with `fail_if_success`, and check
that it *does* fail. A plausible root cause is a hypothesis with a cheap test;
"the eliminator rejects a projection" or "`cases` cannot see through a
hypothesis" sound authoritative and are frequently false. Two sessions of a
stuck proof were spent building on a diagnosis that one `example` refuted.

**Corollary: rewrite one side at a time.** `conv => rhs; rw [eq]` reaches the
conclusion without touching a hypothesis whose type depends on the term, and is
often the difference between a five-line proof and an unfinishable one.

**For an indexed carrier, state equalities *pointwise*.** A structural equation on the
carrier itself (equating one whole `Fin n → α` value to another at a rewritten index)
forces a cast at the index, and that cast is opaque to `rw`; stating the same fact as a
pointwise equality `s i = t ⟨i.val + …, _⟩` for `i : Fin k` has **no cast anywhere**, so
every downstream `rw` fires.

**Do not develop proofs outside the repo.** A working directory is not a version
control system, a build gate, or a handoff: a `/tmp` scratch file is invisible to
`git`, identical-looking whether finished or not, and one reboot loses it. Write
new theorems into the real source and let the unfinished one carry a `sorry` that
**fails the build** — the failing gate is the honest, durable marker of exactly
what is left. Use a scratch file only when the library genuinely does not build
and you must iterate against a *built* dependency; delete it the moment the real
build is green.

**`#print axioms ModuleName` is shadowed by a type of the same name.** If `namespace Acme`
declares a type `Acme`, then `#print axioms Acme` resolves the *type*, reporting
"does not depend on any axioms" (trivially true), and `#print axioms Acme.Foo` fails with
"Unknown constant". Print axioms on **top-level declarations** (`MyType.law`, `foo_roundtrip`)
and pass a bare `import` (not the module path) to `lake env lean`. The trailing
`unknown declaration 'main'` from `lean --run` is the interpreter, not a proof failure.

**Check ONE module with `lake env lean <file>`, not bare `lean`, not `lean --stdin`.**
`lake env` is what puts `.lake/build/lib/lean` on `LEAN_PATH`, so an `import` of a
sibling module resolves.  Bare `lean X.lean` and `lean --stdin` both fail with
`object file '.../Y.olean' does not exist` on any module that imports something,
and `--stdin` cannot see the search path at all.  Measured 2026-12-10
(Lean 4.36.0): `lake env lean Codec/Iso.lean` → exit 0, 2.8s.  A module whose
imports are not yet built needs one `lake build` first.

`lean --server` is a full LSP (hover, completion, diagnostics; more capable
than F*'s), but it is not needed to typecheck one module — `lake env lean`
reports errors with `file:line:col` and a non-zero exit.

---

## 3. `partial`, coinduction, nonempty

**`partial def` requires a `Nonempty` witness for the return type.** A recursive
description/configuration value (an infinite grammar/AST over a type parameter)
must be `partial`. Lake/Lean will fail with "could not prove that the type … is
nonempty" unless you give an `instance : Inhabited (Node α)` (or `deriving
Nonempty`) — every such inductive has a base constructor to point at.

**Coinductive iso-level combinators are usually a *termination* problem, not a
"coinduction" one.** An inverse/law field is a `∀ a b, …` `Prop`; proving it for an
iterated/folding combinator needs the *iteration to terminate*, which is
**well-founded recursion**, not coinduction. Make the well-foundedness witness an
explicit `measure : α → Nat` argument plus a `Prop`-valued condition that each step
decreases it (e.g. `∀ a a' b, i.back a = some (a', b) → measure a' < measure a`),
and define the two directions by `WellFounded.fix (InvImage.wf measure Nat.lt_wfRel.wf)`.
The law then closes by `WellFounded.induction` on the measure. **This avoids
`Classical.choice`**: `WellFounded.fix` is constructive, so such combinators depend only
on `[propext, Quot.sound]`.

**Some "obvious" invertible combinators have *no* field law.** A general
`iterate (step : Inv α α) : Inv α α` (run `step` forward/back until it fails) is **not**
a true inverse pair for arbitrary `step`: the forward fixpoint (`fwd a = none`) and
backward fixpoint (`bwd a = none`) need not coincide, since `fwd a = some b ↔ bwd b
= some a` does not force `fwd a = none ↔ bwd a = none`. Encoding the law would
need a per-element "isolated chain in both directions" precondition — the paper's
own "modulo equivalence classes" glims. Prefer to **define the specific combinator
(`foldl`) directly** and omit the general `iterate`, documenting why, rather than
shipping a subtly-unsound law.

**Don't "fix" a nondeterministic (backtracking) decoder by committing `|`.** A
syntax-description `|` whose denotation is a *union* (`Rel (p | q) = Rel p ∨ Rel q`)
agrees with a *list* decoder `decode (p | q) s = decode p s ++ decode q s` **by
construction** — and that is what makes the bidirectional law unconditional. Attempting
to make the decoder deterministic (single result, committed `|`) forces a prefix-disjointness
gate that is **unprovable for repetition**: a `many p = nil | cons (p * many p)` has a
`nil` branch that always succeeds (consumes 0 units), and `nil` vs `cons` are never
prefix-disjoint because the empty string is a proper prefix of *every* non-empty string. If you hit
"the empty/non-empty choice can't be made prefix-disjoint", the fix is usually to **restore
backtracking (list-returning `decode`)**, not to pile on more structural predicates
(`NonNull`/`Disjoint`/`Unambiguous`). Keep the codec's *semantics* faithful (backtracking
union); treat efficiency (the paper's own "exponential/space-leak under unlimited
backtracking" caveat) as a *separate* later optimization that preserves the same denotation,
rather than changing the semantics to make it fast.

**A list-returning `decode` proves cleanly via `List.mem_*`, but avoid `.map` insides.**
`(x, r) ∈ decode d s ↔ ∃ s₀, s = s₀ ++ r ∧ Rel d x s₀`. Cases unfold with
`rw [decode, List.mem_append]` (`alt`), `rw [decode, List.mem_filterMap]` (`iso`), and
`rw [decode, List.mem_flatMap]` (`seq`) — note `List.mem_flatMap`, `List.mem_filterMap`,
`List.mem_map`, `List.mem_singleton`, `List.mem_append` are **not** `[simp]`, so `rw` them
explicitly. For `seq`, write the decoder as a *nested `flatMap` into a singleton list*
(`(decode d₁ s).flatMap fun (x,t) => (decode d₂ t).flatMap fun (y,s₂) => [((x,y),s₂)]`),
rather than `flatMap` + `.map`: `List.mem_map` leaves an unresolved metavariable for the
element type ("`x✝ : ?m` is not an inductive datatype") that breaks `rcases`, while
two `mem_flatMap` + `mem_singleton` steps destructure cleanly with `cases` on the pair
equality. `rcases` a pair-equality hypothesis `((a,y),s₂) = ((x₁,x₂),r)` with
`cases h` (then `subst`), not `rcases h with ⟨…, …⟩`.

**`at` is a reserved token — never use it as a binder.** `rcases h with ⟨at, hat, hm⟩`
parses `at` as the tactic keyword and fails with "unexpected token 'at'; expected '⟩'".
Name such binders `ab`/`pair`/`w` instead.

**Recursive syntax descriptions are coinductive in the *parser*, inductive in the
*denotation*.** A derived `many p = nil | cons (p * many p)` has two readings:
its denotational relation is the **least** `nil`/`cons` fixpoint — a well-founded relation on the
result list, total for *every* `p`; its *execution* into a strict `List` is total **iff** `p`
consumes ≥1 element per step (the productive guard), and is genuinely non-total (infinitely
many empty results) when `p` can match empty. This is a constructive fact, not a bug: do
**not** "fix" it with a fuel counter + productivity predicate (that fabricates wrong results
— e.g. `many (pure ())` on empty input returns a non-empty list — and is a classical gate,
not purity).
The correct constructive guard is **well-founded recursion on the consumed string**: each
`cons` step recurses on a strictly shorter remaining `s`, so `s.length` *is* the termination
measure, and the totality boundary ("terminates iff `p` is productive") is a **theorem**, not a
precondition in the statement.

**Lean 4 `coinductive` is predicate-only; a strict `List` cannot hold infinite results.**
You cannot define a coinductive *data* type with `coinductive` (it only makes `Prop`
predicates). So a "total decoder for unbounded repetition" changing the result carrier to a
lazy stream must be hand-encoded (e.g. a `Thunk`-guarded `structure`, or `Nat → Option α`);
and note that even then, `decode (p | q) = decode p ++ decode q` over an *infinite* `p` branch
is not a computable `Nat`-indexed function (you cannot compute `q`'s offset without deciding
whether `p` is finite). Decide explicitly whether you keep the strict-list carrier (and make the
totality boundary a theorem) or migrate to a lazy carrier — don't pretend a fuel index is the
lazy carrier.

**A type-changing constructor (`many : C α → C (List α)`) breaks `induction` — use `rec`.**
`induction d` fixes the index type, so a constructor whose *result* type differs from its child's
(`many p : C (List α)` built from `p : C α`) cannot be handled by it. Use `C.rec` (whose motive is
`(α : Type) → C α → Sort`) so each branch gets its recursion at the *child's* type. The `ih` in
such a branch is then already at the element type — call it, don't re-invoke the outer function.

**Cannot `mutual` a `def` with an `inductive`.** Lean mutual blocks are all-definitions or
all-inductives. If a semantics relation written as a structural `def` and a companion
least-fixpoint-over-`List` are mutually recursive, encode the list one as a **parameterized
higher-order helper** (`repList R xs s := match xs … R x s₁ …`) that takes the step relation
`R` as an argument, then call it with the description's own `Rel` — the `Rel` stays a
transparent structural `def` (so its lemmas stay `Iff.rfl`/`by simp [Rel]`), and the
recursion is on the finite list, not the description.

**A repetition constructor carrying a *denotational* productivity witness is
un-implementable — derive it, do not construct it.** Trying
`many {α} (p : Desc α) (h : Steps p) : Desc (List α)` with
`Steps p := ∀ x n s, Rel p x s → n ≠ 0` (or any witness that mentions the
semantics `rel`/`decode`) creates the definition-order cycle
`Desc → (witness) → Rel/decode → Desc`: the constructor field mentions `Rel`/`decode`,
both of which structurally recurse on `Desc`.
Lean rejects the two escapes: mixing a `def` with an `inductive` in a `mutual` block is forbidden,
and a `mutual inductive Desc (Type → Type 1) + Rel (… → Prop)` is rejected by the universe
check ("All inductive types declared in the same `mutual` block must belong to the same type
universe"). A *syntactic* productivity `def` recursing on `Desc` has the identical
`Desc → steps → Desc` cycle. **Resolution:** the repetition is a *derived* recursive
combinator, never an AST node; realize it as a **parameterized repetition relation plus its
decode/encode pair**, and surface a concrete format as a **first-class run value** (a
`structure` bundling the element description and its step witness, with
decode/encode/rel inherited from the proved repetition) rather than a bespoke per-format
function. Do **not** re-fight this: a repetition-as-constructor is not a Lean expressibility
gap to overcome, it is the wrong shape.

**`sizeOf` on a recursive inductive is opaque through its `SizeOf` instance.**
`sizeOf a < sizeOf (Node.mk a)` does not close by `simp`/`omega` because `sizeOf` uses
the `[instance_reducible]` `_sizeOf_inst`, and `MyType._sizeOf_1` (the auto-generated size
function) is not itself a `simp` lemma. Unfold explicitly: `unfold sizeOf; simp only
[_sizeOf_inst, MyType._sizeOf_1]; omega`, or define your own transparent structural measure
(`csize (Node.mk a) = csize a + 1` by `rfl`) and use `termination_by csize d`. The *transparent*
measure is usually less friction than fighting the built-in `sizeOf` for a type-changing node.

---

## 4. Notation & keyword collisions

Reserved Lean tokens that **cannot** be rebound as notations, and what breaks:

| Token | Collision |
|---|---|
| `\|` | inductive-constructor separator and `rcases` `Or` separator — redefining it as infix destroys all subsequent parsing |
| `*` | multiplication/binder; `infixr "*"` conflicts with `HMul` |
| `$` | risky; free-ish but collides with `$`-consuming macros in scope |
| `open` | reserved keyword — cannot be a binder name (`open close : Foo Unit` is a parse error); use `l r` / `op cl` |

`{α : Type}` implicit binders in an inductive's *index* (e.g.
`inductive Rel : {α : Type} → Desc α → … → Prop`) are fine, but `cases h` on the
resulting indexed inductive fails to eliminate ("Dependent elimination failed")
when the index is a non-variable constructor application. Prefer **structural
recursion defining `Rel` as a `def` over the description** (definitionally
reducible) over a standalone indexed `inductive` for provability.

---

## 5. Library ergonomics (Repr / #eval)

**`deriving Repr` only works when every field type has `Repr`.** A `structure`
with a `ByteArray`/`UInt8`-collection field fails `deriving Repr`; once the field
is `List UInt8` it succeeds. Symmetrically, `#eval` on a term whose result type
lacks `Repr` errors with "Unable to synthesize `MonadEval` instance … to adapt
<type> to `IO`" — derive `Repr` on your error/value types to keep smoke tests
evaluable.

---

## 5b. Reducibility: `split`/`unfold` vs structure projections, and `decide`'s reach

**A structure literal's projection does not reduce under `split`.** Given
`structure S where f : α → Option β` and `def s : S := { f := fun a => match … }`,
`split at h` on `s.f a = some y` fails with "could not split an `if` or `match`
expression" — and `unfold s at h` does **not** help, because it leaves the record
literal printed and the `match` opaque. `simp only [s] at h` **does** fire and
exposes the `match`. Order to try: `simp only [<the def>] at h` → then `split`/`cases`.

This is a special case of a general rule for unfolding: **`unfold` works on
`def`s whose body is directly a `match`/`if`; `simp only [f]` is what works when
the body is a record/`structure` literal or is hidden behind a projection.**

**`decide` reduces only what has a `Decidable` instance *and* is transparent.**
Three consequences, each of which cost a cycle:

- An indexed relation defined as a `def` with an existential (`∃ m, …` over a
  type family) has **no** `Decidable` instance, so `#eval` on it fails with
  "failed to synthesize `Decidable …`". Evaluate a *computable sibling* (a list of
  results) and convert memberships to the relation with principled lemmas; do not
  try to decide the relation.
- `decide` closes a goal whose definitions are all reducible — even a large
  closed literal — so prefer `unfold f; decide` over a hand-built `have`
  scaffold chain. The scaffold only adds places to get wrong.
- A goal that goes through `List.filterMap` (or any recursion the kernel will not
  unfold at a literal) does **not** reduce under `decide`; `native_decide` does.
  `native_decide` is a trust escalation — use it only where the project allows it
  (bench/example lanes, never for laws under an axiom gate), and say why in place.

**`split` cannot reduce an `if` whose scrutinee is a *variable*, and a chain of such
guards is what makes a generic proof look impossible.** A `def` shaped
`if r = 2 then … else if r = 4 then … else …` does not collapse at a symbolic `r`:
`split`, `simp`, and `unfold` all leave the whole chain intact, so every downstream
`omega`/`arith` fails on a goal that still contains it — and the failure reads as "these
parameters need more hypotheses" when the real problem is that nothing was reduced.
**The route that works is per-arm at a *literal* argument:** case on the parameter, and in
each arm `unfold theDef; simp` — every `r = 2`-style test is now decided, so the chain
collapses to one test — then case *that* test explicitly
(`ite_eq_left`/`ite_eq_right`) and finish with the arithmetic. Restating the arm's body as
one `hbody : … = (if test then some … else none) := by unfold theDef; simp` equation at
the top of the arm is what makes the subsequent rewriting work; trying to `split` the
unfolded goal directly does not.

**`have := (h).1` on a conjunction discards the second half, and the resulting `omega`
failure is silent about why.** From `h : lo ≤ c ∧ c ≤ hi`, the destructured form keeps
only the lower bound; every goal shaped `N + (c - N)` (i.e. every "the value plus its
offset is the byte" fact) then has no upper bound and `omega` reports a possible
counterexample. Keep the pair (`have hlt := h` for both bounds) rather than projecting.

**`decide` closes `isX = true` from a literal, so a `Bool`-valued predicate is the cheap way to get a decidable test out of a `Prop`.** Given

```lean
def isX (a : α) (xs : List α) : Bool := decide (normalise a xs = some xs)
```

the *outer* proposition `isX a [·, ·] = false` closes by `decide` — the inner `decide` is
what makes the outer one reduce, because `normalise` at a literal does not unfold on its
own. Two consequences:

- **A `Bool` wrapper is how you make an `Option`/`match`-shaped `Prop` decidable.** The
  bare `normalise a [·, ·] = some [·, ·]` does **not** close by `decide` (the
  `filterMap`/recursive body does not reduce at a literal) — the same limitation as the
  `filterMap` row above — while an equation in the `Bool` wrapper does, because it is a
  `Bool` equation over a *computed* literal. Wrap, then `decide`; do not reach for
  `native_decide`, and do not write `unfold normalise; decide`.
- **A `Bool` predicate also gives the `→` laws for free.** If `isY` is defined as a
  conjunction of `Bool`s rather than as a `Prop`, then
  `(Bool.and_eq_true_iff.1 h).1` is the one-liner from `isY … = true` to `isX … = true`.
  `of_decide_eq_true`/`decide_eq_true` convert at the boundary when the underlying fact is
  a `Prop`.

**`List.disjoint` does not exist in Lean 4.35.0, and `List.Perm` is not the only way to say "same elements".** For a disjointness law write `xs.all (fun x => !ys.contains x) = true` (decidable, `[propext, Quot.sound]`-only); for coverage write the concatenation **equality** against the literal, which is stronger than `Perm` and — unlike `Perm` — axiom-clean under `decide` (see the `Perm` row in the §2b leak catalogue).

**`decide` cannot see through a `have`/`let` binding introduced by the definition.** If a
`def`'s body opens with `let t := …; if t = [] then … else …`, then `unfold f; decide` on a
literal leaves a `have t := …; if …` in the goal and `decide` reports the proposition
*false* rather than reducing it — which reads as "my statement is wrong" when only the
reduction failed. Unfold to a `Bool` wrapper instead (previous paragraph), or
`simp only [f]` first so the `let` is zeta-reduced, then `decide`.

**`if_true`/`if_false` are deprecated in Lean 4.35.0** — the spellings are
`ite_true`/`ite_false`. Under `-DwarningAsError` the old names are build errors, not
warnings. The `if_pos`/`if_neg` pair is deprecated the same way in favour of
`ite_eq_left`/`ite_eq_right`, and a `cases h : p` **already rewrites the `if`'s condition
in the goal** — so a `rw [ite_eq_left …]` after it either fails (pattern absent) or is
reported as an unused `simp` argument. Case, then close; do not case *and* rewrite.

**`List.ofFn` equality across two different functions is not `rfl`.**
`List.ofFn_inj` does not exist under that name; the working form is
`congr 1; funext i; exact h i.1 i.2`.

---

## 6. Lake build customization (`@[extern]` C FFI link, script lakefile)

**Linking hand-written C into a `lean_exe` needs a script `lakefile.lean`, not
TOML.** The TOML `[[lean_lib]]`/`[[lean_exe]]` DSL has no way to *compile* a
`.c` — `extern_lib` needs a custom `getPath` build that TOML cannot express. The
script form can declare a `target` that compiles the C to an object and add it
via `moreLinkObjs`:

```lean
import Lake
open Lake DSL
open System

package codec

target externFastPathO (pkg) : FilePath := do
  let oFile := pkg.buildDir / "ExternFastPath.o"
  let srcFile := pkg.dir / "Acme" / "ExternFastPath.c"
  buildLeanO oFile (Job.pure srcFile)

lean_exe bench where
  root := `Bench
  moreLinkObjs := #[externFastPathO]
```

Key facts, each a non-obvious gotcha:

- **`target x (pkg) : FilePath := …` names the package binder explicitly** — the
  default (no binder) is `_`, so `pkg.dir`/`pkg.buildDir` (the `Package` API, e.g.
  `Package.buildDir = dir / config.buildDir`) need `(pkg)`.
- **`buildLeanO`/`compileO` (in `Lake.Build.Common`/`Lake.Build.Actions`) are the
  compile step**; `buildLeanO` takes `leanIncludeDir?`/`lean.cc`/`ccFlags` from the
  Lean install, i.e. `leanc` with `-I …/include` (so `#include <lean/lean.h>` resolves)
  and the matching flags — reusing it reproduces exactly how Lake compiles its own
  generated `.c`. `buildO` is the raw `cc` variant (you supply `-I`/flags).
- **`Job.pure srcFile` (not a bare path) is the `buildLeanO` source argument**;
  `FilePath`/`String` are `OptDataKind` so `Job.pure` works, and the result of the
  `target` body is a `SpawnM (Job FilePath)` that lifts to `FetchM (Job FilePath)`
  (the `MonadLift SpawnM JobM` + `MonadLift JobM FetchM` chain) — no manual wrapping.
- **`@[default_target]` is how you set the bare-`lake build` target in a `.lean`
  lakefile.** The TOML `defaultTargets = ["x"]` key maps to **`LakefileConfig`**
  (a TOML-only config), *not* `PackageConfig` — so `package codec where defaultTargets
  := …` warns "unknown 'PackageConfig' field" and does nothing. Tag the target
  (`@[default_target] lean_lib codec`). `PackageConfig` does have a `defaultTargets`
  field, but the attribute is the maintained path.
- **`leanc` self-resolves its C compiler.** Running `leanc --print-cflags` / `leanc -c`
  works with a minimal `PATH` (it invokes the clang wrapper baked in from the stdenv that
  built `lean4`, so `cc`/`clang` need not be on `PATH`). This means a Nix `bench`
  derivation's `nativeBuildInputs = [ lean4 ]` suffices to compile the `.c` via
  `buildLeanO` at `lake build bench` time.
- **A flake/`default.nix` `src = ./.` uses the *git tree*, so untracked files are
  absent from the Nix build.** A `lakefile.lean` (or any new module) must be
  git-tracked before `nix build`/`flake` sees it; the failure is `lake` printing
  "no configuration file with a supported extension" for *both* `lakefile.lean` and
  `lakefile.toml`.
- **`-DwarningAsError=true` cannot be passed on the `lake build` command line —
  put it in `moreLeanArgs` on the `lean_lib`.** `lake build -DwarningAsError=true`
  fails with `unknown short option '-D'`, and `lake build -- -D…` treats the flag as
  a *target*. Neither `LEAN_OPTS` nor `-K` is forwarded to the compiler invocation
  (verify with `lake build -v` and read the `trace: .> LEAN_PATH=… lean …` line).

  ```lean
  @[default_target]
  lean_lib foo where
    roots := #[`Foo]
    moreLeanArgs := #["-DwarningAsError=true"]
  ```

  This is also the *better* place for a proof gate than a Nix derivation flag: the
  setting rides on the **library**, so every consumer that compiles it (an `exe`,
  a sandboxed `nix build` check) inherits it and there is no way to build
  unguarded. Confirm it took effect from the `trace:` line showing
  `lean -DwarningAsError=true …`.
- **`lake build` only *warns* on `sorry`; it does not fail.** `declaration uses
  'sorry'` is a warning, so a CI "proof gate" that is a plain `lake build` goes
  green with an incomplete proof. The `warningAsError` setting above is what makes
  the compiler the authority — and it also catches `admit` and tactic-generated
  `sorryAx`, which a `grep`-based gate would miss. Prove the gate is load-bearing:
  stub one theorem to `sorry`, confirm the build fails *and* names the declaration,
  then restore.

---

## 7. "Work faster": carrier swap > FFI > compiler (and lean on `USize`)

**Before authoring a compiler backend or `@[extern]` C, change the *result
carrier* — it is usually the whole lever and it needs no new trust.** The
"speedup" question has a strict cheaper-to-harder order, and the first two steps
are *type-level* moves inside Lean, `[propext, Quot.sound]`-only:

1. **Carrier swap.** The hot loop is almost never the cost; the cost is the
   `List UInt8` of boxed cons cells (and bignum `Nat` boxes) the API *returns*.
   Define a packed, `USize`-indexed, slice/span-returning surface
   (`decode … : … → Option (α × USize)`, full-consumption returning the packed
   buffer) instead of `… → List (α × Nat)`, and prove it equal to the `List`
   spec by the same refinement lemma you already write for the carrier swap.
   This removes the allocation that dominates the profile.
2. **Scalar indices — with the field-position caveat.** Bignum `Nat` is always an
   `lean_object *`. **`UInt64`/`UInt32` arithmetic does *not* box**: a function
   typed in `UInt64` gets a `uint64_t` C prototype and
   `lean_uint64_add`/`_mul`/`_lt`, and Lean emits a *separate* `…___boxed`
   wrapper for the polymorphic boundary. Verified on 4.34.1 with
   `def sum64 (n : UInt64) : UInt64 := n + 1`, whose C is
   `LEAN_EXPORT uint64_t l_sum64(uint64_t);` …
   `v___x_3_ = lean_uint64_add(v_n_1_, v___x_2_);` plus
   `l_sum64___boxed(lean_object*)`. So `UInt64` is the *one* fixed-width type that
   stays scalar through arithmetic — it re-boxes only when a value crosses a
   polymorphic/`Option`/`Prod` boundary.

   `USize` is a scalar in *argument* position (and as an index into
   `ByteArray.uget`/`uset` → `lean_byte_array_uget(..., size_t, uint8_t)`), but
   the moment it is *returned/stored* in a `Prod`/`Option` field it re-boxes
   (`lean_box_usize`), and `USize.toNat` at each boundary adds a bignum
   conversion — so a result-returning interpreter (`Option (α × USize)`) does
   **not** stay unboxed end-to-end. Rewriting a parser to thread a `USize` cursor
   made it *slower* for exactly this reason. **Net:** `USize`
   helps the *index-argument* and the *bit-vector ops in C seams*, not the *pure-Lean
   scalar computation*, which remains boxed regardless of which word type you write.
3. **`@[extern]` FFI** only *if* a stdlib primitive already exists to shim — and
   verify it actually adds anything; stdlib `ByteArray.get`/`size`/`push`/
   `copySlice` are already `@[extern]` C, so a hand-written wrapper over them is a
   no-op. (Measured lesson: a `@[extern]` "fast path" that only re-wraps stdlib
   externs gives no speedup and should be recorded as such, not as a win.)
4. **A compiler backend** is the *last* resort, and its "unboxed C" story is only
   sound for a *source* subset already written in scalars (`USize`/`UInt64`) and
   first order — never "erase `Nat`/`WellFounded.fix`", which is a semantic
   change the IR cannot express (`WellFounded.fix` threads a higher-order `ih`;
   it is backtracking search, not a tail loop).

**Step 0 — before any of the above: decompose, then ask whether the *control
flow* or the *result type* is the cost.** Measured hierarchy of the same work
(one array read per element, against a `memcpy` floor of 1×): plain `Array.get` loop
~**200×** → accumulating cursor loop ~**250×** → per-step `List` **47×** → per-step
**chained lazy closures** **~10^5×**. So single-digit multiples of C are normal in
pure Lean, and anything far above that is a design choice you can name. That
"single-digit multiples of C" claim is now **measured against a real C parser**, not
inferred from a `memcpy` ratio: for a per-element decode (one value per byte, `n` =
4096, burst medians) a hand-written C parser doing the same job — including
materialising the `n`-element result array — ran at **7.0 / 6.9 ns/step** against the
pure-Lean decoder's **28.6 / 27.0 ns/step**, i.e. **~4x** across two runs. Two things
that measurement settles and one it corrects: a `memcpy` ratio is a **category error**
here (a copy moves a byte, a parser does per-element work), so no "x off C" figure may
be derived from one; most of *both* sides' time is **result materialisation**, not
parsing, which is why the carrier swap in step 1 is the biggest single lever; and the
same run showed the *bare cursor loop* (2.5 ns/step, no output array) running **faster
than the C reference** — a floor is not a C ratio, and a floor below the reference is
expected whenever the reference is allocating and the loop is not. **Re-measure
these before quoting them** — an earlier revision of this paragraph carried 8.5×/6.2×
that no lane ever printed (see the entry on measurement integrity in the Append).
Time the components in isolation before rearchitecting anything: a super-linear
composite whose *parts* are linear means the cost is in how they are **composed**,
not in any one of them. Two shapes account for most of it, and they look nothing
alike — (a) a **lazy carrier fed its own output**, where `drop k s` returns a
closure over `s` and passing it back composes closures so a read at depth `k`
costs `k` (measured 92,876 µs chained vs 139 µs re-rooted at n=4096, **668×**);
(b) a **`List` allocated per step** (47×). Naming which one it is matters: (a) is
fixed by keeping the root fixed and carrying a consumed-count cursor, (b) by
changing the result type. Decomposition tells you it is *composition*; only an A/B
that differs in exactly one dimension tells you *which* composition.

Do **not** start from "the recursion scheme must be it". Re-expressing a
`WellFounded.fix` definition with `termination_by` is a **no-op** — Lean
elaborates both to the same well-founded recursion (measured: 0.5% difference).
That rewrite changes no codegen and no specification, so it is never the answer to
a performance question. Only after decomposition rules out the parts should you
reach for the carrier swap in step 1.

**The rule:** measure *what actually costs* (the recursion scheme, then the result
 allocation, and only then the byte loop) before choosing a layer; pick the
 cheapest layer that removes *that* cost; record the measured outcome honestly
 even when it is "no speedup".

---

## Append new learnings here

- 2026-12-09 — **A bare `lean`/`lake` on `PATH` is silently the wrong version; and copying another flake's `lean4` override fails unless you copy its nixpkgs too.** Two measured traps from wiring a Lean package into a monorepo flake. (a) **The `PATH` toolchain need not be the pin.** `~/.nix-profile/bin/lean` was 4.35.0 while `lean-toolchain` pinned `v4.36.0` and `elan` was not installed, so a direct `lake build` silently built with 4.35 — a *different compiler* than the pin, with a different `#eval`/erasure surface (a top-level `#eval` of an out-of-scope def then failed with `cannot evaluate code … uses 'sorry'`, which reads like a proof defect and is a toolchain-version effect). Always build via the pinned toolchain (`nix develop --command lake build`) or `grep` the `lake build -v` line for `‑lean4-X.Y.Z`; never report a bare `lake build` as "the pin builds". (b) **Overriding `pkgs.lean4` to a source pin needs the *same nixpkgs* the override was written against.** Copying a sibling repo's working `lean4' = pkgs.lean4.overrideAttrs { src = lean4; … cadical 2.1.3 … }` into a flake on a *different* nixpkgs rev built to a different derivation whose 4.36 `postPatch` (`substituteInPlace src/CMakeLists.txt`) no longer applied — `patching file CMakeLists.txt / Hunk #1 FAILED at 80`. The fix was to pin the second flake's `nixpkgs` to the sibling's exact rev (`nixos-unstable@c555305…`), after which the `lean4-4.36.0` derivation was byte-identical and a store cache hit. Corollary: a "correct in shape" `overrideAttrs` is not a working one — the patch hunks are pinned to a nixpkgs, and "same source, different build args ⇒ different hash ⇒ rebuild", so matching the *recipe* means matching its *inputs*.

Reverse-chronological (latest first), one **entry** per lesson — entries are
paragraphs, not one-liners; keep each one focused on a single transferable fact.

- 2026-12-09 — **`Fin.append` does not exist in 4.35.0; state a length-indexed split at the `List.ofFn` level instead of doing `Fin` index arithmetic.** Writing the `seq` clause of a codec relation over `abbrev Bytes (n : Nat) := Fin n → UInt8`, the natural spelling is `s = Fin.append s₁ s₂` — but `@Fin.append` is `unknownIdentifier` in this toolchain (checked with `#check`; `Fin.addCases`, `Fin.castAdd`, `Fin.natAdd`, `Fin.castLT` do exist). The index-level workaround *does* typecheck but drags in `Nat.sub_add_cancel` casts at every read (`s ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_add_cancel _)⟩`), and the resulting `hi : i < n` vs `i < m + (n - m)` mismatch then blocks the definition itself. **The cheap formulation states the split as a list equation:** `def toList {n} (s : Bytes n) : List UInt8 := List.ofFn s` and `toList s = toList s₁ ++ toList s₂` inside the existential. It needs no index arithmetic, compiles first try, and is still a faithful rendering of the paper's `s = s₁ ++ s₂`. Corollary, same session: the `pure {α} [DecidableEq α]` constructor's arm stalls with "typeclass instance problem is stuck (DecidableEq ?m)" unless the arm names the index explicitly (`| _, @Codec.pure _ _ x₀, x, n, _s => …`) — the `@`-pattern rule from §4 applies to the **def-plus-match** spelling too, not only to `induction`.

- 2026-12-04 — **A struct field's `if` that guards a *range* leaks `Classical.choice`, and the range belongs in the type.** The leak catalogue's inline-`by omega` row covers an anonymous `by` term in a `Fin`/`Subtype` position. This is its sibling one layer out, and it was budgeted as covered when it was not: a `Nat`-valued candidate with `unapply x := if x < 16 then some (encode x) else none` has no `Fin` and no anonymous `by`, yet the *law* then proves `x < 16` inside one branch, and the assembled `def` reports `[propext, Classical.choice, Quot.sound]` — as do the helper (`hfix`-style) and the composition built on it. **Every lemma they cite is clean** (`spec`-form contract, bound lemma, alphabet round trip are all `[propext, Quot.sound]`), which is precisely why the per-lemma table did not catch it: measure the **`def`**, not only its ingredients. The fix is a type change (`Fin 16`, whose `v.isLt` is data rather than a decision), so the finding is a *design* cost to state at the declaration, never a tactic hunt. Two process corollaries. (a) **A budget that names one spelling of a leak class does not cover the class**: "inline `by omega` in a `Fin` position" and "a decided `if` at a variable" are one class, and the next session should budget the class. (b) Related, measured the same day: `show` does not unfold a struct *field* (`show (inverse i).unapply x = …` at `(inverse i).apply x` fails with "not definitionally equal"), so a struct law is edited by the equation the struct publishes, not by `show`.
- 2026-12-04 — **A clean `#print axioms` line can be a *stale `.olean` replay*; confirm a proof compiles before reading its footprint.** While building a consumer leaf, several scratch probes printed `'<theorem>' depends on axioms: [propext]` for proofs that **did not compile at all** — `lake env lean` was reading a `.olean` from a previous, different file state (the same file was edited between runs, and the module's name or a sibling import resolved to a cached build). The axioms report and the error report can disagree, and the *axioms* report is the one that looks reassuring, so it is the one believed. **The check that settles it is running the build with the error lines visible, not the axioms line alone** — grep for `error` and `sorry`, or use a fresh module name for each probe. Two corollaries. (a) **This is the "verify a theorem exists with the build" rule wearing a new hat.** Never conclude "proved and clean" from a `#print axioms` whose compile step you did not also read; the footprint of a *failed* elaboration is whatever the cached `.olean` says. (b) **A probe file that is edited in place accumulates exactly this risk.** If a scratch file is iterated on, either delete the old `.olean` (`.lake/build/lib/lean/…`) or give the file a new name per attempt; a stale `.olean` reads green and the failure surfaces only when someone imports the real module. Related: `lake build` printing `Replayed <Module>` after an imported dependency changed is reading stale artifacts — delete the `.olean` before believing a green result.

- 2026-12-03 — **Before proving `H → C`, check the *direction of implication* between `H` and the hypothesis the plan calls "weaker" — and check that `C` is a statement anything could falsify.** Two plan defects in one session, both found in the first attempt at the proof, both with the same origin: the plan named a hypothesis without checking what it implied. (a) A task asked for a law with hypothesis `U`, calling `U` "strictly weaker than" an existing hypothesis `Q`. In fact **`Q` implies `U`**, provable in a few lines — so a law taking only `U` is the *stronger* claim, and the intended theorem (`U → C`) is what should have been doubted, not the tactics. It was **false**, and the counterexample had to relate one `β` to a single input in one shape while admitting a longer, different-shaped witness of the same input — one *value* per input, several *lists* of witnesses. **The check costs one lemma:** prove `Q → U` (or read which direction a library lemma already states) *before* writing the theorem, and if `Q → U` holds, then `U → C` is a strictly stronger demand than `Q → C`. The phrase "strictly weaker hypothesis" in a plan is the single most reliable signal that the plan has the arrow backwards. (b) A second task asked for a counterexample that *violates* a law which had already been proved from a universally quantified source (`∀ a b c, … → …` instantiated at one model, `#print axioms`-clean). **No codec, structure or function can refute such a law** — the theorem is a corollary of a fully general fact, so the bug the counterexample exhibits must be violating a *different* statement, here the *committed* view (the function that takes the head of a result list) rather than the *membership* view (is the value among the results). Before building a witness, ask what the law's proof used: if it is one universally-quantified lemma applied at the case, the law is unfalsifiable and the task is describing a neighbouring theorem.

- 2026-12-03 — **A reassembly equation feeding a length- or structure-indexed argument must be carried as a `subst`-friendly *hypothesis*, not `rw`'d on the goal.** Two sessions, two occurrences, one shape: an existential decomposes an input as `s = reassemble prefix suffix` where the split index lives in the *type* of a recursive predicate (`P xs n s`), and the goal is `P xs n s` with `s` replaced by the reassembled form. `rw [hs]` fails with *"did not find an occurrence of the pattern"* even though `hs : s = …` is right there, because the occurrence sits under a dependent index and the motive is not type-correct for the rewrite. `subst hs`, `generalize` and `simp only [hs]` all fail for the same reason. **The recipe that works:** state a private helper taking the equation as a parameter alongside *abstract* arguments — `(k : Nat) (hk : k = n) (a : Vec k) (ha : a = cast … hk.symm s₁)` — then `subst hk; subst ha` inside it, where the index is no longer occuring in the goal's type; that reduces to the cast lemma (`cast (congrArg Vec e) x ↔ x`, `rfl`-adjacent) and the main proof becomes one `exact helper …`. **Two corollaries.** (a) **`n - n` is not definitionally `0`** in this toolchain, so a zero-length tail has to be transported by `(Nat.sub_self n) ▸ empty` or a `Nat.mod`-style rewrite, never by `rfl` — budget for it whenever a split is at the full length. (b) **Recognise the shape by its error message.** The same "motive is not type correct" / "did not find an occurrence" pair appears whenever a `cast`, a `prepend`/`splice` or a `Fin`-indexed vector read has to be moved across a dependent argument; the fix is always *restate with the equation as a hypothesis*, never a longer tactic block.

- 2026-12-03 — **A constructor that claims to replace two round trips with one usually removes no hypothesis; say what it actually removes, and check the claim before writing it.** A structure carried its law as a field (`law : ∀ a b, fwd a = some b ↔ bwd b = some a`). A proposal added a "partial" constructor taking a *partial* forward map and a *total* inverse with a single round-trip equation, advertised as "one law instead of two". Measured: the single equation does **not** imply the structure's law (the backward half is unobtainable), and the honest constructor takes the **two halves of the biconditional** — i.e. the same two facts, restated at the types a caller proves them at. What it genuinely buys is (i) both directions being `Option`-valued, which the total bijection constructor cannot express at all, and (ii) removing the `constructor`/`intro`/`injection` boilerplate every instance rewrites. **Three transferable facts.** (a) **"One law" is a claim about *counts of hypotheses*, so count them.** If the constructor's arguments are the halves of the law the structure already has, the count did not change and the docstring must say so — a sentence claiming otherwise is the exact defect class of "a true theorem beside a false sentence". (b) **Derive the missing direction before believing a partial-inverse schema**: from `fwd a = some b` you get `bwd b = some a`, but from `bwd b = some a` you generally do *not* get `fwd a = some b` — the latter needs the forward map to be total on the image, which is the extra hypothesis the "one law" version silently dropped. (c) **`rfl`-projection laws are legitimate for a constructor and illegitimate for a wrapper**: if the definition *is* the structure (`def mk (f g h) : S where … := …`), `mk f g h |>.fwd = f` is `rfl` and can never fail — which makes it decoration, so keep only the laws that state something, and let the definition-coverage arm name the constructor through its *real* law instead.

- 2026-11-29 — **A tactic refusing a goal is not a tactic being broken: establish whether the goal is TRUE before suspecting the tactic — and a false premise you were *handed* is the usual cause.** A session concluded "`omega` is broken for `<` on `Nat`" and burned hours on it. The goals were `example (n : Nat) (h : (0:Nat) < n + 1) : False := by omega`, and `omega` was **right** to refuse: `0 < n + 1` holds for every `n`, so the goal is false. The true sibling `example (n : Nat) : (0:Nat) < n + 1 := by omega` closes in one step. **The message "could not prove the goal" is identical for a false goal, an unsimplified subterm, and a goal outside the fragment, and the three have opposite fixes** — so classify the goal before touching the tactic: false ⇒ fix the *statement*; true-but-opaque ⇒ `generalize`/`simp only` to expose it; genuinely out of fragment ⇒ a manual proof. What produces a false goal in practice is a hypothesis you did not derive: a plan, a spec or a task hands you "the fact is false at the boundary and true for `1 ≤ n`", and the boundary is wrong (`List.range (n + 1)` is `0 .. n`, not `1 .. n`), so the statement is false at *every* `n` and the proof you were asked for cannot exist. **Check that the hypothesis is not the thing that is wrong.** Companion failure from the same session, same root cause: a theorem was reported as "proved and compiling" that had been lost in an edit and was never in the tree — `grep` for a declaration before claiming it exists, and run `#print axioms` on the file you actually ran, never from memory of a scratch file.

- 2026-11-29 — **A gate that classifies a declaration by its body *shape* mis-reads a structural recursion written to the equation compiler; the fix is to spell the theorem `by induction`.** A theorem stated as `∀ (ps : List _), P ps → Q (choice ps)` with the two cases written as pattern-matching arms (`| [], _ => … | p :: ps, h => …`) elaborates to `fun ps h => List.brecOn ps …`. An axiom gate that asks "is this body a structure-field projection?" by walking the head constant then recursing through the operand reached `List.brecOn` and classified the theorem as a projection — after which the gate's *completeness* arm demanded it be allowlisted, i.e. **removed from the gated universe with no `#print axioms` check**. The arm firing was correct; the classification was not. Rewriting the identical proof as `by induction ps with | nil => … | cons p ps ih => …` produced a body rooted at `List.rec` that classifies correctly, **with no gate change at all** — and it is the more readable spelling for anything threading a hypothesis. **Three transferable facts.** (a) **When an arm fires on a new declaration, decide whether the arm or the classification is wrong, and be able to say which** — here the arm was doing exactly its job. (b) **If you do change the classifier, exclude recursion machinery (`brecOn`/`recOn`/`rec`/`casesOn`/`fix`/`below`) at the ROOT of the body only**, so a value-level recursion nested *inside* a projection handoff is still seen as the projection it is. (c) **Then measure whether the exclusion does anything.** After the rewrite it reclassified **0** declarations — an exclusion with no firing case is dead code: keep it, document it as dead, and **do not claim a mutation test that does not fire**. The companion measurement from the same session is the reason to mutate with both arms listening: removing leaves from a *different* projection predicate looked like cleaning up a false positive and was refuted by the **validity** arm in one build, costing five declarations their classification.

- 2026-11-29 — **A gate that parses a document to check the numbers in it has two failure modes a green run cannot show: a matcher that cannot find its input *passes*, and a matcher that says "nearest" finds the wrong one.** A header-check `run_cmd` grew a reader that pulls figures out of the module docstring (`**447** public theorems are covered`, `| gated | **365** |`) and compares each with the environment. The first version's `figBefore` took "the nearest `**N**` **before** the marker", splitting on the marker and scanning backwards for a bolded number. On the clean tree it agrees. Delete the figure and it still agrees with *something* — it walked back across a table boundary into a neighbouring row's `**0**` and reported "the prose says 0, the environment has 447". Both outcomes are build failures, but the second one tells the reader to edit a number that is not wrong, while the first says *the figure is gone*. **Three transferable facts.** (a) **Every extractor returns `Option`, and `none` is a failure at every call site** — a `String.splitOn` that matches nothing returns `[]`, and a loop over `[]` compares nothing and passes; that is the "check reports nothing" class one layer down, and it reads as green. (b) **Require adjacency, not proximity.** Match the figure that *follows its label exactly* (split on the bold delimiter, take the segment nearest the marker, require it all-digit) so that a deleted figure yields `none` rather than a distant match. A matcher defined as "the nearest thing of the right shape" cannot distinguish absence from a far-away occurrence, and no amount of running it on the clean tree will reveal the difference. (c) **The mutation is what tells them apart, and the *message* is part of the test** — delete the figure and read which error comes out; if it names a different number, the matcher is not adjacent.

- 2026-11-29 — **`run_cmd do` is command syntax: a `/-- … -/` doc comment inside it is a syntax error at the *next* `let`, and a forward reference is "Unknown identifier".** Two compile cycles on the same block. (a) Writing `let figAfter (m : String) : Option Nat := Id.run do …` with a doc comment above it, inside the enclosing `run_cmd do`, fails with `unexpected token 'let'` pointing at the *first* `let` of the block — which reads as broken indentation and sends you looking in the wrong place, because a doc comment is a command-level construct and cannot sit inside a `do`. **Hoist the helper to a top-level `def`**; that is better anyway, since the extraction rule is then stated once with its comment and read by every call site. (b) The reader used `defs.size`/`defAllow` and was placed *above* the two `let`s that bind them, because it reads naturally beside the theorem checks. A `do` block has no forward references, so the error is `Unknown identifier: defs.size` — the compiler names the field you used, never the `let` you have not written yet, so **the order of checks in a `run_cmd` is part of its types**. Neither error mentions the real cause; both cost a build each.

- 2026-11-29 — **A citation to an artefact that was never authored is found by `-S`, not by `--diff-filter=D`, and the record you write to fix it is what makes deleting the citation unnecessary.** Five reviewer ids named a change directory that does not exist. `git log --all --diff-filter=D -- '*<name>*'` (deleted paths) and `git log --all --name-only -- '*<name>*'` (any path ever) both returned **nothing**; `git log --all -S '<string>'` found the commits that first *wrote* the string, and their parent was the previous change's archive commit — i.e. the fixes had landed straight on the main branch with no change directory between two neighbours. **Three transferable facts.** (a) **Measure whether the thing ever existed before recovering it**: an empty `--name-only` with a non-empty `-S` means "never a file", which rules out "lost" and selects "the record was never written". (b) **Write the record; do not rewrite the citations** — one row per cited id (what it found, the commit that closed it, where the fix lives) keeps every existing citation valid, and a check that reconciles *cited ⊕ tabled* in both directions then makes the next fabricated id a build failure by name. (c) **A two-direction check needs a visible exemption channel**: rows cited only from a sibling repository this build cannot read, or recorded from a commit message alone, carry an explicit marker and are exempt from *one* direction only. An invisible exemption is the "blind" hole again — the check would pass by not looking.

- 2026-11-28 — **An operator that lifts a normaliser inside a description is provable and can still be the wrong fix: test whether it widens the *value* set, not just the input one.** A reviewer proposed a combinator `mapIn (f : X → X) (hf : ∀ c, f (f c) = f c) : Desc → Desc` that maps a leaf predicate `p ↦ p ∘ f`, so a case-folding map lets a digit decoder accept lowercase, and claimed it comes "with the roundtrip law". **I assumed the roundtrip broke — `decode` tests `p (f b)` while `encode` tests `p b` — and I was wrong: it holds.** The decoded *value* is the raw input `b`, so `encode` re-tests `p b` on that same value and the laws line up; the measurement said "holds" and that mattered, because the operator's defect is elsewhere: **it widens the accepted *value* set.** The lifted description *produces* `b` as a value, and for an input the strict one rejects the lifted one **encodes** it — a value no strict law relates to. Over a sequencing constructor it also normalises *every* branch, including a branch where case is data. The correct answer is the same quotient-in-the-object trick applied **at the field's own type** (a fixed-width carrier field: an `Inv α (Normal (Vec k) norm)` used in place, so a mixed grammar normalises only the field that needs it). **Three transferable facts.** (a) **"Accept more inputs" and "produce more values" are different questions**, and a lifting combinator usually answers the second when you asked for the first; check what the decoder *yields*, not only what it accepts. (b) **A reviewer's "with the law" is a hypothesis about a law nobody has stated** — transcribe the operator, close the law by `decide` on one literal, and read the result before designing around it. (c) **When an obstacle is "this mechanism only applies at the whole input", check whether the *smaller* type has the same mechanism.** Here the quotient already worked at any carrier; what was missing was a *constructor* for a fixed-width field and a symbol-wise normaliser in the core, not a new composition operator at the outer type. The wrong fix was an afternoon of design and a wrong law; the right one is three small pieces.

- 2026-11-28 — **A `#eval` whose result type carries an index, and a `decide` on a *function* equality, fail in ways that look like compiler bugs and are not.** Two adjacent traps cost compile cycles chasing a kernel problem that did not exist. (a) Printing a value of a type **that carries an index and has no `Repr`** (a length-indexed wrapper, a `Sigma`) **aborts with a backtrace**, not a type error: the failure surfaces as `failed to compile definition, compiler IR check failed … unknown join point 'block_0'` — a *codegen* message for a *missing instance*. Project to the payload first (`.map (fun p => p.1)`) or add `deriving Repr`. (b) `decide` closes a `List`-valued equality but **cannot** close `f = g` when the operands are *functions*, however concrete: no `Decidable` instance enumerates a `Fin n → α`. Use `Fin.cases` under a `funext`, or restate the claim at the payload. **The rule joining them: ask what the outermost type of the goal or term is**, not what its leaves are — `Option`- and `List`-valued goals decide; function-valued ones never do, and `Sigma`/structure-valued *terms* do not even print.

- 2026-11-24 — **When a plan's stated invariant contradicts the code you just wrote, the repo's own specification is a first-class tiebreaker — check it before you stop, and do not escalate a question a document already answers.** Mid-task, a plan asserted a predicate by its definition, **and**, two paragraphs later, that a spelling the definition collapses — an instance that the definition says is *not* a fixed point — was *canonical*. Both cannot hold; the implementation was written to the definition, so the parenthetical and two expected `#eval` values disagreed with the code. The session stopped, reported a "fork" with two options, and asked for a decision — twice. **Both the definition and the parenthetical were already settled elsewhere in the same repo**: `README.md`'s departures table said the quotient *reifies a canonical representative*, and the live spec's scenario listed the collapsed spelling as a *variation presented* whose canonical numeral is `"7"`. Two documents plus the measurement agreed with each other and with the code; only two sentences in the plan disagreed. **Four transferable facts.** (a) **A definition and a sentence about it are two claims, and the definition — the thing the kernel checks — wins.** When they conflict, the correct action is to fix the sentence, not to widen the definition to match it; widening here would have made the "canonical" predicate a synonym for the existing
"accepted" one, i.e. "canonical" would come to mean "accepted", which is exactly the
conflation the plan's own section on naming existed to prevent. (b) **Before escalating, grep the project's own authority documents for the predicate's name** — README's departures/weaknesses, the live spec, the module header. A "fork" that a document settles is not a fork; it is a plan defect with a known answer, and asking costs the owner a round trip they have already paid for once. (c) **The tell that you are over-escalating is that the options you offer are "keep the definition and fix the prose" vs. "change the definition".** If one option is "fix the prose", and the prose is *not* what the gate checks, that option is almost always right and you already know it. (d) **When you do report, report the measurement, not the question** — but prefer landing the measurement-backed correction in the same session and recording it in the change ledger, so the next session reads a fact rather than an open question. The general rule this repo keeps re-learning: **a true theorem beside a false sentence is the failure mode, and the fix is to correct the sentence from a command.**

- 2026-11-24 — **Before "fixing" a library because a measurement contradicts its docs, re-derive the measurement from a literal that a *command* produced.** A planning session "established" that a normaliser's documented behaviour was wrong: the docs said one result for a two-character input, a probe appeared to return something else, and the conclusion — a live false claim plus a real bug — was carried into a design document and a subagent brief, where a reviewer built an argument on top of it. The library was correct. The probe's hand-written byte vector had one wrong ASCII digit (`[32,53,55]` is ``" 57"``, not ``" 7"``, which is `[32,55]`). Two `#eval`s with `String.toList` settled in seconds what an hour of reasoning around the wrong premise could not. **Three transferable facts.** (a) **Derive literal vectors from the string, never by hand** — `(String.toList " 7").map (fun c => c.toNat)` — because a mistyped ASCII byte is indistinguishable from a library bug in the measurement's *result*, and the ASCII digits (`'0'`=48 … `'9'`=57) sit close enough together that one wrong digit reads as a plausible neighbouring character. (b) **A wrong measurement does not stay contained**: it propagated from a probe into a design decision, then into a workflow brief, then into a subagent's "disagreement between two sources in this repo" finding. **The blast radius of a measurement is the number of artifacts that cite it, so re-run it before citing it in a third place** — and when a reviewer reports a contradiction between the code and the docs, that report is a hypothesis, not a finding, until the command is re-run in front of you. (c) **The corollary in the other direction is the real prize: the same session found a genuine defect the same way** — a biconditional `reader b ds = fold b ds ↔ normaliser b ds = some ds` that a plan had asserted confidently, and that is **false on the exact input the reader exists to reject** (`normalise("007")` collapses to `[55]`, so the right side is false while the left is `none`). A proposed contract is a claim about a *definition you have not written yet*; prove the biconditional on a literal table **before** defining the function, or you will write a definition to fit a false law. Both halves share one rule: **the command decides, and it decides before the document does.**

- 2026-11-24 — **When a distribution/induction proof gets stuck in a way that feels like a tactic problem, read the stuck goal as a statement about your *predicate*.** Proving that a predicate `P` is preserved by each constructor of a recursive datatype (`seq`, `alt`, `iso`, …) is the standard way to buy a property of a recursive function over that datatype. It got stuck on `seq`, and the stuck goal turned out to be a *true theorem*: `P` held of both sub-descriptions and failed of their `seq`. Measured concretely — `P d := f d a i = g d a i` (a function equals the "head" of another function's result list) was satisfied by `alt (pure 0) byte` and by `satisfy p`, yet `P (seq …)` was false on a two-byte input, because the committing function picked the first sub-result and that first sub-result was a dead end. **The transferable facts.** (a) **A "these two agree" predicate is usually not compositional: agreement at a point says nothing about the *other* elements of the result list, and `seq`/`bind`-shaped constructors are precisely where the *other* elements decide the outcome.** If a function *commits* (returns one result, `Option`, first-match), the correct predicate is a statement about the **whole result collection** — in this case "at most one result per index **and** the commitment returns it" — not merely "the two functions agree at the index". Guess cheaply: write the predicate, try the hard constructor *first*; if it does not close, before restructuring tactics, check by hand whether the predicate is actually **false** of a small counterexample you already have. (b) **The counterexample that motivates a hypothesis is also the witness that the weaker hypothesis is insufficient — reuse it.** The already-proved refutation ("completeness is false") was repurposed as a proof that the new predicate is *not implied* by the old one, so the strengthening is demonstrably real and not a restatement. Two corollaries follow: a leaf-only instantiation proves the predicate is **satisfiable**, and a distribution lemma that needs an *extra* side condition (here: the two branches cannot both be non-empty) is a real design fact worth stating explicitly rather than folding into the predicate. (c) **Do not delete the wrong predicate when you fix it** — keep it as the *weaker* form with a theorem relating the two (`stronger → weaker`) and the counterexample proving the converse fails; that is what stops a future session from "simplifying" back to the version that does not induct.

- 2026-11-15 — **Without mathlib there is no `fin_cases`, and a `Fin n` literal-equality goal has a working but *non-obvious* shape: `Fin.cases` under a `funext`, or `decide` on a closed instance.** Proving two *concrete* `Fin n → α` vectors equal — say `(fun i : Fin 8 => a[i]) = fun i => b[i]` for literals differing in two entries — looked trivially `decide`-able and manifestly was not: `decide` failed to reduce (the goal is an equality of **functions**, and there is no `Decidable` instance that evaluates a `Fin n →` by enumeration), `fin_cases` does not exist, and `rcases hi : i.val = 0 ∨ … with h|h <;> subst h` fails because those are `Nat` equalities and `subst` cannot rewrite the `Fin` index. Three things that *do* work, in order of preference:

  1. **`decide` on the *values*, not the functions.** State what the function returns for each side and close with the roundtrip/`rfl` lemma that already exists. An `Option`-valued or `List`-valued equation is a closed goal a proof can reach; a `f = g` function equality is not.
  2. **`refine Fin.cases h0 ?_ i` once per index**, each `hi : f <concrete> = <concrete>` closed by `rfl`, ending in `Fin.elim0`. It is verbose but purely mechanical, and the `rfl` closes because the argument is a literal. **Count the steps exactly** — a `Fin 8` needs eight `Fin.cases`, and the final one leaves `Fin 0`; an off-by-one shows up as *"`i7` has type `Fin 1` but is expected to have type `Fin 0`"*, which is unambiguous once you have seen it.
  3. **`funext i` + `Fin.cases` over a smaller domain** when the vectors can be re-expressed from a `List UInt8` with an explicit `h : l.length = n`.

  **The general lesson is the one worth keeping: "it's a concrete literal, so `decide` will do it" is only true when the goal's *type* is `Decidable`-decidable.** A function type is not, however concrete its body; a `Nat`- or `Option`-valued equality is. Before reaching for `decide`, ask what the *outermost* type is, not what the leaves are.

- 2026-11-15 — **A `Bool`-valued guard def must expose an equation lemma, or every caller unfolds into a `Decidable` mismatch.** `def f (c : UInt8) : UInt8 := if p c then g c else c` invites `unfold f; rw [if_neg h]` — which fails, twice over: `if_neg` is deprecated, and after `unfold` the goal's `if` carries a `Decidable` instance that `h : ¬P` does not syntactically match, so even `ite_eq_right h` reports *"Did not find an occurrence of the pattern"*. The fix is to state the two branches as **named lemmas proved before any caller exists**:

  ```lean
  theorem f_eq_self_of_not_p (c : α) (h : ¬ P c) : f c = c := by
    unfold f; rw [ite_eq_right h]           -- works HERE: instance is shared

  theorem f_of_p (c : α) (h : P c) : toNat (f c) = toNat (g c) := by
    rw [f_toNat, ite_eq_left h]              -- via a _toNat bridge lemma, not unfold
  ```

  Callers then rewrite with those and never see the `ite`. The same shape applies to every conditionally-defined `def` in a library — this is the authored-code counterpart of §2a's `match`-def trap: **`unfold` is not the way into a conditionally-defined body; a pre-proved branch equation is.**

- 2026-11-08 — **A check whose input is selected by *matching a vocabulary* needs a third quantity: the vocabulary's own denominator.** The two-quantity rule (report the denominator, and the removals decomposed by cause, both asserted) audits a check's *filters*. A phrase list that decides which items enter the check is a filter one level down, and nothing was auditing it. Measured: an arm recognised `` `[propext, Quot.sound]`-only `` but not the bare `` `[propext, Quot.sound]` ``, so a docstring stating the bare form **never became a claim site at all** — not checked, not skipped, not out of scope: to every count it did not exist, which is indistinguishable from a docstring that says nothing. The hole was 22 of 159 docstrings. **Three transferable facts.** (a) **The broader predicate must not be defined in terms of the list it audits**, or the check answers itself: write the denominator predicate from the *syntax* of the markup ("does this contain a backticked bracketed axiom-name list?") and reconcile the two counts (`recognised + blind + exempt = denominator`), asserting each term. Two counts that reconcile are the only evidence the vocabulary is **complete** rather than merely **un-narrowed** — a list can be audited against shrinkage and still be far too short. (b) **A vocabulary does not look like a filter**, which is why a careful author forgets it; when you write a matcher, ask explicitly "over what spellings, and who checks that list is right?" (c) **Watch for literals that wrap across a line break** — several real claims were invisible because the literal straddled a newline and no fixed-width phrase could match it. Join the text before scanning, and share *that* helper between the two predicates so "which text are we looking at" is one decision. Corollary: once the vocabulary widens, expect the newly-read sites to contain **real mis-claims** — ours held two false footprints written months earlier.

- 2026-11-08 — **Assert a matching list's *effect*, not its ordering rule — the rule is often false of the correct list.** A phrase list's docstring said "ordered longest-match-first", and nothing asserted it. The obvious assertions both fail on a list that is *right*: strict length monotonicity rejects it, and "no entry is a substring of an earlier one" rejects it too, because the short form really is a substring of the longer `-only` form that precedes it — and that is the intended semantics (a segment containing `-only` should get the `-only` label; a segment without it never matches the longer phrase and falls through to the short one). **Two transferable facts.** (a) **The checkable property is behavioural: every entry must still be able to win.** For each entry, a synthetic input containing exactly it must produce its own result. That catches a reorder, a shadowing prefix, and a wrong mapping, without encoding an invariant the data does not satisfy. (b) **When an assertion fails on data you believe is correct, the assertion is the thing to question first** — the reflex to "fix" the data would have reordered a correct list to satisfy a false rule. Third instance in one repo of a check whose *rule* was wrong while its *intent* was right.

- 2026-11-08 — **A claim scoped by a path is only as good as the path, and a fix is the most likely source of the next defect.** Two docstring claims were falsified by files their evidence command excluded: a "`grep -rn <aType> <dir>/` finds none" that a benchmark file outside that directory contradicted; and a census comment asserting a constant in a sub-namespace was "therefore walked", where the importing module pulled in the library but not the file that declared it, so the constant was in no environment at all. Separately, a five-pass review of one change found defects in the previous pass's fixes **every time**, three of them introduced by the fix for the previous defect. **Three transferable facts.** (a) **A `grep -rn <dir>` in a comment is a scope claim, and the directory is part of the claim.** Scope from the *repo root*, or from the environment the check actually walks — never from the subtree you happen to be editing. (b) **Re-read the sentence you wrote about a fix in the same commit that lands it**, and mutation-test it in both directions; a fix is written in a hurry against a measurement that is not re-run, so it is the highest-risk prose in the change. (c) **A number a reader cannot re-derive from a command will be wrong within one change.** Generate it, assert it, or delete it in favour of a pointer — and note that a *quotation* of a check's own output is a number: one README reproduction went six-of-ten values stale in a single commit while the gate it quoted stayed green.

- 2026-11-07 — **A *mirror* list is the same defect as a list with no completeness arm — and it is worse, because two copies can agree with each other and both be wrong.** A repo's gate kept a name list of `Prop`-valued structure-field projections. A *generator script* kept its own copy of the same list, because the script cannot import the library it generates for. The real list gained a fourth name during one audit; the copy still had three. Consequence: the generator emitted that name into the gate's "these are pinned" list and **never emitted the `#guard_msgs` block that would actually pin it** — so the file claimed N pinned theorems and contained N−1, for a full round, with every gate green. The reason no check caught it is the interesting part: the header-count arm derived "how many are pinned" from the pinned-name array's `.length` — *the copy's* own count — so the count agreed with itself while both disagreed with the tree. The only thing that disagreed was a **generated** table. **Three transferable facts.** (a) **Duplicated constants are unaudited constants.** Whenever a tool cannot import the thing it mirrors, the copy is a second source of truth with no check comparing the two; the fix is to make the copy carry per-entry reasons (so a reader sees *why* each is there) and to run the generator whenever the original changes — and to treat "the generator is a no-op" as a *claim to verify by running it*, not an assumption. This project had already paid three times for a name list that removes things before a check can see them; the fourth instance was a name list nobody had noticed was a list. (b) **A count derived from the same artifact it is meant to police is circular.** If a header asserts `n == pinnedArray.length`, then the only failure it can report is a mismatch between two copies of one number. Assert against an *independent* quantity (here: the environment, or the number of emitted blocks), or the assertion is decoration. (c) **Prefer generating the count over asserting a constant for it** — but keep at least one hand-asserted constant as the independent second opinion, because a generator bug is invisible to a generated table. That asymmetry is the whole design: generated tables catch rote drift, hand constants catch generator bugs.

- 2026-11-07 — **`nix fmt` is not the format gate: check whether the formatter in the dev shell can format the file type at all.** A repo runs `treefmt` in CI with `nixfmt` + `deadnix` + `statix` + `prettier`. Its dev shell put *no* `prettier` on `PATH`, so `nix fmt` there formatted `*.nix` and printed **"formatted 0 files (0 changed)"** for a tree with unformatted markdown — a green-looking command that had never touched the file type in question. Every "`nix fmt` clean" claim in that repo's history and in its archived ledgers covered only Nix. The real gate was the sandboxed check, which ran with its own prettier at a different default width, and it had been **red for days** on an archived file; nobody saw it because `nix flake check` reads the **git tree**, so any uncommitted work or a killed run (`cancelled`, which is not `passed`) hid it. **Four transferable facts.** (a) **Verify a formatter by what it changes, not by what it exits with.** `formatter <dir>` reporting "0 changed" is only evidence if the program list includes the file's type; run it with an explicit file list, or check `command -v prettier` in the same shell. (b) **In a flake, `nix fmt` and `checks.<system>.formatting` can be different *closures*.** Same config file, but the check's sandbox may resolve dependencies differently; when they disagree, the check is the authority because it is what CI runs. (c) **A per-tree cache makes an out-of-band fix look like a no-op.** After editing a file by other means, `--clear-cache` before believing the formatter. (d) **`cancelled` and `skipped` are not `passed`** — when reporting gate status, quote the symbol, and re-run to completion rather than letting a killed run stand. Corollary: when the formatter's diff lands in *archived* history, it is almost always a code-span reflow; read the diff, confirm it is whitespace-equivalent, and commit it as formatting-only rather than rewriting prose to match the formatter.

- 2026-11-07 — **A check that is green is not evidence that it runs. Mutate every new check, in both directions, before believing it.** Adding a `run_cmd` that compares each declaration's *stated* axiom footprint (a docstring saying "axiom-free" / "`` `[propext]`-only``") against `collectAxioms`' actual answer, the build came back **green on a tree with 26 wrong claims in it**. The arm was **vacuously green**, for a reason no clean build could expose: a footprint is written *in backticks*, so a naive ``splitOn "`"`` scan read the **footprint literal** as a **declaration name**; the attribution rule ("this claim names some other declaration, so it is not about this one — skip it") then fired on every claim and every one was skipped. The same bug had a second life via namespace: docstrings name declarations *short* (`lengthDet_byte`), so `env.find? 'lengthDet_byte` is `none` and a bare-name lookup silently resolves nothing — the check was doubly inert. **Three transferable facts.** (a) **The acceptance test for a checking mechanism is a mutation, not a pass.** Introduce the exact defect the check exists to catch and require a failure that *names it*; then revert and require green. For a gate, lint, or CI step this is the only evidence that separates "the check is satisfied" from "the check cannot fire" — and the two are indistinguishable from the outside, which is why this class survives review. (b) **A checking mechanism is itself a claim, and this is the *third* instance in one repo of a mechanism whose purpose was catching false claims being itself false**: a suffix classifier silently un-gating an authored theorem, a "is-derived-definition" filter silently dropping an authorial combinator, and now this. If a mechanism's job is to detect something, treat the mechanism as *unproven* until you have seen it detect that thing. (c) **Test the false-positive control too.** An attribution rule that fires on a *survey* docstring — one that legitimately states several other declarations' footprints in a table — makes the check unusable in the other direction; a clean green run does not distinguish "correctly permissive" from "switched off". Corollary worth keeping: when writing any text-scanning check, **the tokens you match on may themselves appear inside the text you are scanning**. Strip the pattern literals before extracting the identifiers.

- 2026-11-07 — **A docstring may legitimately state somebody *else's* footprint; attribution is where a "check the docs" mechanism is won or lost.** The natural reading — "the docstring attached to `f` makes claims about `f`" — is false the moment a file documents a family: a law-bundle `def`'s docstring carried a four-row implication table naming four different theorems and four different footprints, and a survey like that would be flagged against its own declaration. Splitting into *sentences* is too fine (a parenthetical claim lands in a different sentence from the name it describes) and using the whole *docstring* is too coarse (a survey then reads as claiming its own). What worked: **split into paragraphs; attribute the claim to its own declaration only when neither the segment nor its paragraph names another declaration that resolves in the environment.** Two facts that generalise beyond that check. (1) **When a check must attribute a natural-language claim to a symbol, the granularity rule *is* the specification** — write it down explicitly, because every alternative either over-fires (useless) or under-fires (vacuous) and neither shows up in a green run. (2) **Resolution must try the enclosing namespace.** Names in prose are short; `env.find?` on a bare string is almost always `none`, which converts a correct attribution rule into a silent no-op.

- 2026-11-07 — **"Enumerate the population" has a sequel: the *filter* on the population is where authored code disappears next.** The entry below closed "something relevant is not of kind K" by adding a definition-coverage check. The following audit found the check's input was itself filtered by a **last-name string match** intended to drop compiler machinery, so a definition matching the pattern left the universe *before* the check computed anything — and a silently-dropped definition is indistinguishable, to the check, from one that was never written. Measured: it was hiding an authorial combinator that a docstring advertised as part of a complete list, with the build green. **Two transferable facts.** (a) **After any fix that makes a check enumerate a population, the next question is *what removes things from that population, and is that removal recorded*.** A `Bool`-returning "is this machinery?" predicate is a place where API vanishes without a trace; the fix is the same shape as the theorem side already used — every name the filter drops must appear in an allowlist *with a reason*, and the filter's own pattern list must be verified (an entry matching nothing, or matching authored code, is a build failure rather than an unexamined default). (b) **A gate can be self-contradictory and still green.** The same file gated three `Prop`-valued structure-field projections as laws and allowlisted three identically-shaped ones as "not a theorem proved about it", while its prose argued that gating them proves nothing. No check reads its own prose, so the contradiction is only visible by grepping the gate for one construct twice. Corollary: **an asymmetry is the cheapest audit signal you have** — if the same shape is classified two ways, one of them is wrong.

- 2026-11-07 — **`#print axioms` reporting *no axioms* is neither necessary nor sufficient for "this is a restatement"; `#print` the body.** A docstring used footprint-emptiness as the *signature* of a vacuous law. Measured both directions wrong: one declaration that genuinely **is** an identity unfold reported `[propext, Quot.sound]` (the pattern-match compiler contributes `propext`), while three `rfl`-identity `*_spec` laws reported **no axioms** and were the load-bearing referents of a documented trust contract. **The reusable test for "is this law vacuous?" is to look at its body, not its axiom list:** `#print <name>` and ask whether the term is the identity. An axiom footprint answers "what does this proof trust", which is a different question from "does this statement say anything".

- 2026-11-05 — **A gate's *universe* is a different defect from its *mechanism*; enumerate the population.** A repo hardened an axiom gate over two audit rounds until its partition over public **theorems** was airtight (every theorem either footprint-checked or explicitly allowlisted as compiler-generated). The next audit still found six public `def`s shipping with **zero** theorems — a dead `take` helper with no callers, an alias no theorem named, a `manyUpTo` with no law at all, three derived combinators with no `Rel` characterization — because a `def` is not a `thmInfo`, so it lived *outside the partition entirely*: not un-gated, but never enumerated. Two transferable facts. (a) **When a check enumerates "all the things of kind K", the next audit's finding is always "something relevant is not of kind K".** Before trusting a checker over a population, list the population by a *different* method (a `grep` of declarations) and diff it against the checker's universe. The gate was green and correct; the question nobody asked was "what is not a theorem". (b) **A *decidable* proxy is worth more than an undecidable ideal, if you say it is a proxy.** "Does this definition have a law?" is not decidable. "Does any gated theorem's *type* mention this constant?" is, and it closes the practically-present failure mode (silence) without pretending to be soundness. State the proxy as a proxy in the gate's own header — the value is that a lapse becomes a build failure, not that the property is certified.

- 2026-11-05 — **Before acting on a linter, check whether its output is a *failure* or a *warning*, and whether the project's documented gate even includes it.** Asked to "make the spec absolutely correct", a `--strict` run of a spec linter reported 26 issues, and the response restructured working requirement documents to satisfy them — splitting requirements and re-wrapping prose across several files. The project's own documented gate was the **non-strict** invocation, which had been passing 10/10 the whole time; the 25 "requirement text is very long (>500 characters)" messages were style advice, and exactly **1** of the 26 was a real defect (a `TBD` placeholder that had shipped into a live document). Two things made it worse rather than merely useless: (a) splitting an edited requirement **renamed** it, so a change's MODIFIED delta no longer matched the live title and the tool began reporting "archive would refuse this delta" — a regression *created* by the fix; (b) the re-wrapping silently dropped load-bearing clauses ("the sentence exists to steer a caller's proof effort"). All of it was reverted except the one real fix. **The rule: a linter's severity level is the project's statement of intent — `ERROR`/failure is a mandate, `WARNING` is advice you may raise, never assume.** When you do decide to satisfy a style lint, satisfy it *additively* (add the missing scenario, fill the placeholder) and never by restructuring text that other artifacts reference by name. And when a re-wrap is unavoidable, diff the result against the original for *dropped* content, because condensation is lossy in exactly the clauses that carried the reasoning.

- 2026-11-05 — **A checker's *prose* is not checked by the checker; assert the numbers the header quotes.** Two sibling repos each had an axiom gate whose docstring carried a "current state" table (`N gated / M allowlisted / K total`), and in both the table was stale by a full regeneration — one said `292` vs the actual `310`, the other `446 / 437 / 9` vs `483 / 437 / 46`. The gate checks compared set *membership*, so nothing read the prose, and a regeneration left it wrong silently; worse, one of the two was a genuine *authoring* error (the author wrote `9`, then added 37 more entries, and only updated the array). **The general lesson: a verification gate that describes itself in prose needs that description to be an assertion, not a comment.** The fix is three lines — a `run_cmd` comparing the environment's size and the two list lengths against constants, plus the sum — and it converts a class of silent documentation rot into a build failure. Corollary for how to read a gate: **whenever a checker reports a count in its output, compare it to the count in its header.** If the header is not machine-linked to the output, assume it is stale. (Same family as the universe-vs-mechanism entry above: a gate can be green and correct while the sentence *about* it is false.)

- 2026-11-05 — **Audit theorem *names* against their *statements*: a law can be true, gated, and still be the wrong claim.** Three independent reviewers of one codebase converged on the same defect class, in five different laws: one rejecting lemma proved a single arity while its name promised a modular condition; a "lowercase rejected" lemma proved a rejection whose cause could equally have been arity, so it could not discriminate case from length; a "both cases" lemma was `rfl` — an unfolding of its own definition, asserting nothing about both cases; and a `rejects_*` family sat beside siblings that *did* prove the general form, which is what made the gap invisible. **The check is mechanical and cheap: for each law, read the name, read the statement, and ask what a reader will cite it for.** Three failure shapes to hunt: (a) a name claiming a general law over a single-point witness (`n = 1`, one concrete vector) — fix by renaming to the witness (`rejects_single_char`) and recording the general form as *open*, not by quietly keeping the stronger name; (b) a theorem that cannot discriminate its stated cause from a confounded one — fix by choosing an input where only the stated cause applies (here an even-arity pair, where the only defect is the letter case); (c) a statement that is true by `rfl` because it restates a definition — that is an unfolding lemma, not a law, and it burns gate coverage for nothing. Corollary: **an asymmetry is the signal.** If five modules prove witness `X` and two prove general `X`, the five are the ones to audit — a proof shape transfers between twins, but the statement's *strength* does not, and a copy that "compiles" reads as parity.

- 2026-11-05 — **A fork pin is a bet on a sha; drop its scaffolding with the goal.** A repo pinned `cauli/lean4@62b6a229` (a 117-commit community fork of leanprover/lean4) with a hard "Do NOT move this pin" comment, because it was compiling a Lean kernel to WASM and needed `leanc` to emit C whose ABI matched a *prebuilt* link kit published at exactly that sha. The WASM path never produced a working success path — the link-kit archives are `-m32` cross-compiled while the emitted `Kernel.c` is not (runtime OOB crash inside `l_Lean_Json_parse`), and rebuilding Lean itself to wasm32 to match hit an `emscripten`/`lld-22` archive-parsing wall. Nothing needed the fork: the *shipping* package had always used nixpkgs `lean4`; the fork existed only for the two experimental packages. Three transferable facts. (a) **Distinguish what a pin protects from what it merely accompanies.** Read which attributes consume the input, not the comment arguing for it: here `packages.kernel` used `pkgs.lean4` and the fork fed only `lean4-native`/`lean4-wasm`, so removing it cost one build nothing and the other everything it never had. (b) **A cross-artifact ABI match is the expensive kind of pin.** Matching a *prebuilt binary blob's* build identity forces you to reproduce the entire toolchain at one sha — versus matching source-level behaviour, which a version range usually tolerates. When the only reason for a fork is matching a published artifact, price the alternative (drop the WASM goal) before committing. (c) **Delete the scaffolding, not just the goal.** Removing the input, both packages and the devenv script took one pass and left zero dangling references; leaving them "for later" would have kept `nix flake update` pulling an unmaintained fork forever. Corollary for docs: a 400-line investigation log is worth keeping as *history* (real measured detail if the goal returns) but must be capped with an explicit "ABANDONED — describes what was tried, not what builds" banner, or the next reader treats it as the current design.

- 2026-11-05 — **A toolchain bump makes *some* proofs version-dependent; measure first.** Moving a two-library Lean project 4.34.1 → 4.35.0 broke exactly **one** theorem out of ~430: a `conv => lhs; rw [f.eq_def]` that 4.34.1 left with a goal the following `simp only`/`split`/`injection` tail had to close, which 4.35.0 now closes outright — so the tail died with "No goals to be solved". Three transferable facts. (a) **Measure the breakage before touching a pin.** Compile every library against the new toolchain in a scratch copy *first*; here that turned "a version bump" from an unknown into "one line", which is what made the decision cheap. (b) **Make the fix portable, not just green.** The obvious fix (delete the now-dead tail) is green on the new version and **red on the old**; `try`-wrapping is red on the old in a different way (`try simp only` does not admit the `split` the old version still needs). What works on both is `first | (tail) | skip` — run the tail when there is work, no-op when there is not. If a fix must survive both toolchains, test **both directions**, not just the target. **But treat that guard as temporary**: once the old toolchain is dropped, delete it and keep the one-line proof — and then **check the one-liner is not vacuous** by mutating the statement and confirming it fails. A proof that collapses to a single tactic is indistinguishable from one that closed for the wrong reason until you do. (Measured: here the mutation gave `unsolved goals` as it should, and the axiom footprint was unchanged at `[propext, Quot.sound]`.) (c) **A `lake build` segfault right after a bump usually means stale build state.** `lake build bench` aborted with `lean::exception: unsupported IRType` (exit 139) and printed nothing; `lldb` showed the exception on a worker thread, which reads like a toolchain bug. It was `.lake` artifacts from the old toolchain. `rm -rf .lake` and the same command is green. **Clean the build dir before diagnosing any crash that follows a version change**, and treat "prints nothing at all before dying" as evidence about build state rather than about your lakefile.

- 2026-11-05 — **`lean-toolchain` is decorative in a Nix flake; check `lake build -v`.** A repo can pin `leanprover/lean4:v4.30.0` in `lean-toolchain` while every build actually uses nixpkgs' `lean4` at a different version, because `nix develop` puts that `lean` on `PATH`, `default.nix` takes `lean4` as an argument, and **nothing reads the file**. Elan being installed does not change this — its toolchains are shadowed by the `PATH` entry. The check is one command: `lake build <target> -v` and read the `trace: .> LEAN_PATH=… /nix/store/…-lean4-X.Y.Z/bin/lean` line. So before reasoning about "which Lean are we on", distinguish the three independent things: the `lean-toolchain` text, the `flake.lock`'s nixpkgs rev, and the binary that ran. They can all disagree, and only the third one is the build. Corollary for reporting: saying "there's a newer Lean release" when the pin is 18 days behind is noise — check whether the pin has any effect *before* calling it a problem.

- 2026-11-04 — **`lean --run` is the interpreter; the compiled exe is not.** The same call measured **~850–1050 ns/call under `lean --run`** and **86 ns/call** compiled into a `lean_exe` by `lake build` — a **10x** gap, in the direction that makes the *interpreter* look like a finding. Two rules follow. (1) Never paste a `lean --run` figure next to a compiled one, and never quote one as "the cost" when the other is what ships; `#eval`/`lean --run` are for *value* checks and quick reduction, `lake build` + running the binary is for timing. (2) A `probe.lean` compiled ad hoc still links the toolchain's optimized runtime, so "it's just a probe" does not excuse an unlabelled number. This bit hard: a session nearly published "the lane is 10x wrong" on the strength of an interpreter reading, when the lane was right.

- 2026-11-04 — **A sink that is a constant measures nothing: check it varies.** A benchmark whose result is folded into a sink like `(…).length` is *folded away entirely* when that length is constant — for a fixed-arity decoder the candidate count is always `1`, so the optimiser keeps only the fold and reports **3 ns/call for a call that really costs 86**. The failure is silent and it survives a coarse "is the sink zero?" guard, because a nonzero constant passes. **The check is invariance, not non-zero-ness:** evaluate the lane's function over several *distinct inputs* and assert the sink actually differs (`List.eraseDups`, or compare two calls); if it does not, the closure is loop-invariant and the number is not a measurement. Corollary specific to the other facet: varying only the *seed* of the sink while keeping the data argument fixed is **not** enough — the optimiser keeps the computation and only the seed moves. Vary the data. (Companion to the interleaved/burst and per-call-vs-per-byte entries above: all three are ways the harness, not the code, produces the number.)

- 2026-11-04 — **A `simp only` list must be re-minimised after you change the goal's shape, and the linter tells you the answer.** Moving a proof from a probe into the library — where `-DwarningAsError=true` holds — turned ten `linter.unusedSimpArgs` *warnings* into ten build *errors*, and the honest fix took five rounds: delete the flagged arg, rebuild, read the new hint, repeat, because **each removed argument changes which of the remaining ones fire**. `Lean` prints the exact corrected list in its hint (`[apply] simp only [Bool.or_eq_true, Bool.and_eq_true]`), so the fastest correct loop is literally: copy the hint into the file, rebuild. Resist the alternative of setting `set_option linter.unusedSimpArgs false` — a file-wide switch that hides the *next* one too, which is how a `simpa` set silently grows to 90 arguments. Worth naming because the error text ("This simp argument is unused") points at a *stylistic* problem while the consequence is a non-zero exit, so it reads like a spurious gate failure when it is the gate working.

- 2026-11-04 — **Spike both approaches before choosing one, and let the compiler rank them.** Asked to pick the "most correct" of two proof strategies, and having argued confidently for the more general one, the spike reversed the answer: the *generic* lemma needed characterising an `if`-ladder decoder for arbitrary valid inputs (six attempts, one goal still open), while the *per-vector* one at the lower definition closed in four because that definition's body **is** the property being asserted (`if reencode bs = some cs then some bs else none`), so `split` on the guard is a direct reading. Two transferable rules. (1) **Prefer the lemma whose statement matches a definition's own shape.** If a `def` is written as a guarded equality, the law you want is a `split` on that guard plus `decide` per branch — near-free. If the law must be stated at a *higher* level, you are first obliged to characterise the lower level in general, and that characterisation, not the statement, is where the cost lives. (2) **Generality argued on the whiteboard is a hypothesis; measure it.** "The general version is more correct" is often true *and* irrelevant when the specific fact is already derivable by composing two existing lemmas — check whether the generic statement is *reachable* before proving it anew. Corollary on consistency: if every sibling law in the file is per-vector, a lone generic one is a uniformity cost that a reviewer will (rightly) flag; the repo's own conventions are evidence about which shape earns its place.

- 2026-11-04 — **Well-founded recursion does not reduce under `decide`.** A `def` carrying `termination_by`/`decreasing_by` is opaque to the kernel's evaluator, so `example : decode … = some x := by decide` (or `rfl`) **fails** even for a tiny literal input — while the same definition evaluates fine under `#eval`. The tempting fix, `native_decide`, is **not** available in an axiom-gated project: it closes goals via `Lean.ofReduceBool`, which `#print axioms` reports as an axiom and which breaks a `[propext, Quot.sound]`-only discipline. So the split is forced: **proofs** state the law abstractly (no evaluation), and **executable value checks** go in a runtime lane or `#eval`, never into the kernel-checked statement. Decide which you need *before* writing the example, and if the file is axiom-gated, label the runtime check as a value check rather than letting it look like a proof.

- 2026-11-04 — **`obtain ⟨-, rfl⟩` silently eliminates the name you need.** Destructuring a pair equality `(y, t) = (x, tr)` with `rfl` for the second component makes Lean *substitute one side away*, so a later `exact h a s tr …` fails with the confusing `unknown identifier 'tr'` — the hypothesis you meant to rewrite now has no name. Fix: keep it as an equality and transport explicitly — `obtain ⟨-, htr⟩ := hf` then `exact h a s t (htr ▸ hmem')` — and if you need the original spelling, say so in a `have`. Same family as the `cases`-substitutes-vs-rewrites confusion, but this one is caused by *success* (the destructuring worked) rather than by a refusal, which is why the error text points at the wrong place.

- 2026-11-04 — **`Nat.add_mul_div_left` divides by the *multiplier*.** Its statement is `(x + y * z) / y = x / y + z`, so to prove `(lo + 256 * hi) / 256 = hi` the `256` must already sit **second** in the product — applying `Nat.mul_comm` first (a natural reflex) turns the goal into `(lo + hi * 256) / 256`, after which the lemma no longer matches and the error is a pattern-not-found at an apparently identical-looking goal. Sibling shape traps in the same family: `Nat.mod_add_div m k : m % k + k * (m / k) = m` versus `Nat.div_add_mod m n : n * (m / n) + m % n = m` — the *mod* comes first in one and second in the other, and picking the wrong one silently fails on an argument order, not on substance. Also note `UInt16.toNat_ofNat` is stated at `OfNat.ofNat` while `UInt16.toNat_ofNat'` is stated at `UInt16.ofNat`; a `rw` against the unprimed one does not fire on `UInt16.ofNat` and the goal prints identically.

- 2026-11-03 — **Interleaved benchmarks are cold; a "floor" needs a burst lane.** A harness that interleaves a reference operation (a same-size `memcpy`) with each measured call is *correct* for a ratio to that reference — both sides see the same cache state — and it also **evicts the input between calls**, so what it prints is memory-bound cost. Measured on the identical loop: `arr.getD k` + a `Nat` cursor over 4 KiB is **6 ns/step in a burst** (200 back-to-back calls, input varied per call so nothing hoists) vs **15–16 ns/step interleaved**, a ~2.5× gap that is entirely cache state. A doc had been calling the interleaved figure "the achievable pure-Lean floor" and dividing a cold decode by it, which turned an ~11× gap into a claimed ~3×. **Rule:** a *floor* is a compute claim, so quote it from a burst (input L1-resident, span ≫ the clock's ~41 ns granularity); a *throughput* figure comes from the interleaved lane; report both, label which question each answers, and never divide one by the other. Two corollaries: (a) a single small-buffer call inside an interleaved lane is timing noise, not a measurement — always batch; (b) adding a burst lane will move a previously-quoted floor, and that movement is a finding about the *old* number, not a regression in the code.

- 2026-11-02 — **A benchmark number is sourced because the lane prints it.** A benchmark number is sourced because the lane, run, prints it — not because a lane exists. Three performance rows in a doc were each labelled with the name of a `benchRatio` lane and none of them matched what that lane printed; the rows had been written from an earlier ad-hoc probe and the lanes added later. Worse, two of the lanes were *themselves* wrong, in ways that are generalisable: (a) a "floor" lane that `Array.push`-ed every element into a fresh output array measured the floor **plus n elements of growth** and then quoted the total as "the achievable floor" — it read ~15 ns/step with the push and ~15 without it only once the push was replaced by a `Nat` sink, so the allocation was most of the number; (b) a "per-step" term that built its list **once over the whole input** and let the harness divide by `n` reported ~12 ns/"step" — *below* the 48 ns/step decode it was a component of, an arithmetic impossibility that was visible for several revisions to anyone who compared two rows. **Three checks catch both, and they are cheap:** (i) after adding a lane, paste its literal output next to the quoted figure in the same session — if they differ, the doc is wrong, not the number; (ii) sanity-check every per-step term against the whole it composes — a component cannot exceed its composite unless the composite amortises it, and if it does, it is not a per-step quantity; (iii) read the lane's own body for allocation and for a divisor that does not match what one call does. `benchRatio`'s per-byte division is a footgun for anything that is naturally per-*call*: report those through a plain `ns/op` print instead of manufacturing a denominator.

**Toolchain note (re-verified 2026-11-05).** This file was written against
Lean 4.34 and our projects are now on **4.35.0**. Every version-pinned claim
below was re-tested on 4.35.0 and still holds: `split_ifs` is still
`unknown tactic`; `conv_lhs`/`conv_rhs` still do not exist while `conv => lhs`
does; `Array.toList_extract`/`Array.getElem_extract` still carry
`Classical.choice`. So the 4.34 qualifiers are floors, not ceilings — but the
lesson of 2026-11-05 (first entry in the Append) is that a *proof* can be
version-dependent even when *these* facts are not, so re-measure rather than
assume either way.

**Scope, stated once so it can be checked:** everything here is **stdlib-only**
(no mathlib — so no `split_ifs`, no `omega` extensions, and `exact?`/`apply?` are
weak) and **pinned to Lean 4.34** where a fact is version-dependent. Cite the
version when an entry names one.

**This file holds only the *generic* half** — see the binding rule at the top of the
file, and `scripts/check-generic.py`, which enforces it. Domain-specific entries (a
project's carriers, its relation and suffix types, its `Iso`- or law-bundle shapes, its
`@[extern]` seams, its block/padding encodings) live in that project's own notes file,
not here.

**The authoritative summary of the axiom-hygiene
family is §2b's table, not these entries** — add a row there when you learn a new
leak shape.

**Convention for entries:** open with a bold lead-in of **at most ~70 characters**
so the entry is greppable, then the detail. Every entry now complies — all 60 were
brought under the cap on 2026-11-02 by shortening the *title* and moving the
original long phrasing into the entry's first sentence, so nothing a reader would
quote was lost (verified: line count and bullet count unchanged, zero original
titles dropped). If you add an entry, keep the cap; if you must exceed it, shorten
the title rather than truncating the body.

---

- 2026-11-03 — **Two `Classical.choice` leaks: `omega` `Nat`-sub; `cases <;> simp_all`.** Two more `Classical.choice` leak shapes, both found by bisecting a proof that looked clean: `omega` on a `Nat`-subtraction bound, and `cases … <;> simp_all` over two lists. (a) `omega` proving `n - m < n` from `m ≠ 0` and `m ≤ n` leaks (it goes through the subtraction trichotomy). Fix: `Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hne) hm) (Nat.pos_of_ne_zero hne)` — axiom-free. This is the same family as the known `Nat`-subtraction-trichotomy entry and is the *most likely* place a well-founded recursion's `decreasing_by`-style bound gets written by hand. (b) `cases xs <;> cases ys <;> simp_all`, used to dispose of `[]`-vs-`cons` list cases, leaks — the leak is `simp_all` doing case analysis, not the `cases`. Fix: state the length facts explicitly (`simp only [List.length_nil, List.length_cons] at h` then `omega`) or use `Nat.succ_inj`. **The bisection recipe that actually isolates these:** extract the proof's hardest sub-argument as a standalone `theorem` taking the induction hypothesis as an ordinary *parameter*, then `#print axioms` that theorem alone. If the standalone version is clean and the enclosing lemma is not, the leak is in the *wiring* (recursor motive, `subst` chain, list cases), not the mathematics — which halves the search space immediately. Do not bisect by inserting `sorry`; `sorryAx` masks the footprint you are trying to read.

- 2026-11-03 — **`Array.toList_extract`/`getElem_extract` carry `Classical.choice`.** `Array.toList_extract` and `Array.getElem_extract` both carry `Classical.choice` in Lean 4.34 — so *every* proof route through `Array.extract` leaves an axiom-clean-only gate, and the readback is where it enters, not `Array.ext'`. Trying to prove the two spellings of a suffix copy equal, i.e. `a.extract i a.size = (List.drop i a.toList).toArray`, a proof that went through `apply Array.ext'` *compiled* and then reported `[propext, Classical.choice, Quot.sound]`. Bisecting the footprint (`#print axioms` on each cited lemma in turn) found it is not `Array.ext'`: `#print axioms Array.toList_extract` and `#print axioms Array.getElem_extract` **both report `Classical.choice`**, so any route that reads an `Array.extract` back as a list inherits it. Consequences worth planning around: (a) if you are writing a refinement between an `Array.extract`-shaped body and a `List`-shaped spec, **check the footprint before believing the proof** — the statement looks clean and elaborates fine; (b) the honest fallback is a *measurement plus a recorded decision* (the fast transport is real and N× faster; it also cannot be connected inside the gate), not a weakened statement and not a `sorry`; (c) check the individual lemma, not just the tactic — `Array.ext'` was the obvious suspect and was innocent.


- 2026-11-03 — **A per-call micro-benchmark of a pure function is CSE'd.** A per-call micro-benchmark of a *pure* function is CSE'd by default: `timeBatch reps (fun _ => f a)` measures the optimiser, not `f`, when `f a` does not change between reps. Two implementations of the same pure transport, timed with `timeBatch 30 (fun _ => impl a)` on the same buffer, reported a **2×** ratio; the same comparison with a *different* input per sample (`pool.getD (i % 4)`) reported **42–44×** — the true figure. The loop-invariant call is common-subexpression-eliminated (or hoisted entirely), so the timed window contains the *first* evaluation only and the rest is a register read. Mitigations, in order: (a) give each sample a different input from a pre-built pool, never a shared closure; (b) never divide a single-call span by `reps` (a real bug — `timeBatch 1 f` divided by `reps` scales a correct measurement down by `reps`); (c) a wall clock with ~40 ns granularity cannot resolve a ~20 µs call from one sample, so take a **median of interleaved samples** rather than one shot; (d) assert a **data-dependent, non-zero sink** of the result, because a constant-folded or dead result collapses the window to `0 ns` (seen as literally `0 ns/op`). The tell that you have been fooled: a number that is *impossibly* good for the work described (`0 ns` for a megabyte, or a backend-shaped `41 ns` flat across sizes).


- 2026-11-02 — **`split` on a `match`-with-a-named-equation leaks `Classical.choice`.** `split` on a `match`-with-a-named-equation is itself a `Classical.choice` source, and an *anonymous `by <tactic>` proof inside a `match` arm* is the other half of the same leak — the two make an unfolding lemma leaky while its statement (and every lemma it cites) looks clean. A recursive `def` whose body is `match _hm : n - m with | 0 => … | _ + 1 => f … (by omega) …` compiles its successor arm's bound as a tactic proof over facts only the arm knows. Proving the unfolders by `rw [f.eq_def]; split` then reports `[propext, Classical.choice, Quot.sound]`, and so does the same proof of the *zero* case — even though the surrounding file's other unfolders are clean. Bisection that names it fast: `#print axioms` on each lemma in turn and on the definition; if all are clean but the theorem is not, stub the theorem's body in halves (each `<;> sorry`) and see which half reintroduces `Classical.choice` — here one `rw [fast_succ …]` did, and `#print axioms` on *that* lemma showed the leak was already in it. **The durable fix is structural, not tactical:** make the bound an ordinary parameter of both the function and its search sibling (the candidate subtype already carries the `≤` field, so it is passed through rather than invented), after which `conv => lhs; rw [f.eq_def]; dsimp only; rw [h]` — the *other* recipe, which a previous entry says "does not transfer" — works cleanly. So the earlier entry's conclusion was a symptom of this leak, not an independent fact: **when `split` "works but `dsimp only` makes no progress", check the axiom footprint before adopting `split` as the recipe.**


- 2026-11-02 — **Two `List.attach` lists, same provenance: don't rewrite `attach`.** To relate two `List.attach` lists of the *same* provenance, do not rewrite `attach` — read both positionally through `List.getElem?_attach` and prove the correspondence at an index. Two attached candidate lists (one `{pr // pr ∈ decodeArray …}`, one `{pr // pr ∈ decode …}`) are element-for-element the same sequence, but stating that as `(a).attach = (b).attach.map f` and `rw`-ing the underlying list dies with "motive is not type correct": the `Membership` proof in each element mentions the list. The proof that does go through states the fact **at an index**: `∀ i c s, xs.attach[i]? = some c → ys.attach[i]? = some s → c.val.1 = s.val.1 ∧ …`, and opens both sides with `rw [List.getElem?_attach]` (which turns the read into `Option.pmap Subtype.mk xs[i]? _`), then `cases xs[i]?` and `Option.some.inj`. Two useful corollaries: `simp only [h] at hc` works where `rw [h] at hc` fails when the hypothesis is under an `Option.pmap`'s proof argument; and `List.length_attach`/`List.getElem?_attach`/`List.mem_of_getElem?` are the three lemmas the whole route needs. Pair this with an *alignment* record (`same length ∧ ∀ i, aligned`), which is what makes an induction over one list usable against the other.


- 2026-11-02 — **`decode_cast`-shaped transport lemmas are needed for a `dite`.** A transport lemma is needed for *any* index-carrying function `f : (n : Nat) → Carrier n → α`, and the cheapest one is `subst` + `rfl` — but it must be proved as its own lemma, because inlining the transport hits the index's dependent motive. Wanting `f n s = f m (cast (congrArg Carrier e) s)` from `e : n = m`, every attempt to `rw [e]` or `subst` at a use site fails on "motive is not type correct" (the carried argument's index). Proving `theorem f_cast (e : n = m) (s : Carrier n) : f n s = f m (cast … s) := by subst e; rfl` takes one line, and every later `rw [f_cast … e …]` then fires. Same pattern as the pointwise-equality rule for indexed carriers: **state the transport as a lemma at the type the consumer's motive wants, then rewrite with it** — do not try to make the consumer's goal reduce. Also: when the equation is `Nat.sub_zero`-shaped (`n - 0 = n`), `rw` on it in a `B`-indexed goal is blocked exactly the same way, and the cast lemma is again the way through.


- 2026-11-02 — **`mutual` is a command: no doc comment or `set_option` can attach.** `mutual` is a *command*, so a `/-- … -/` doc comment cannot attach to it — and a `set_option … in` placed between the doc and `mutual` is a parse error, not an option. Writing a documented mutual block, the doc comment above `mutual` fails with "unexpected token 'mutual'; expected … 'def' … 'theorem' …". The cause is that `mutual` is a command form with no declaration to attach a doc to, so the doc comment has nothing to bind and the parser expects a real declaration next. Two spellings work: use a **plain `/- … -/` block comment** (which is what the file's existing, compiling mutual pair already does — check before "fixing" it), or move the doc onto the first `def` inside the block. A `set_option foo in` must go *inside* the block or *before* the doc comment, never between the doc and `mutual`. Cheap to fix, but the error text points at `mutual` and reads like a syntax catastrophe when the real problem is the doc comment.


- 2026-11-02 — **A bound is often one-sided for a reason: `≤ n`, not `< n`.** A bound you want is often one-sided for a real reason: `≤ n`, not `< n`, because a zero-consumption step exists. A natural-looking candidate invariant ("every decoder result consumes strictly fewer than the remaining bytes") is **false**, not merely awkward: a `pure`-like leaf returns the *same* cursor (`c = i`), so the honest statement is `c ≤ n`. `lt` there fails with a goal that looks like an arithmetic difficulty but is a false theorem. The general lesson: when an arithmetic goal in a well-foundedness proof "will not close" despite plausible hypotheses, first ask whether the bound is *actually* what you wrote — check an exhaustively-`#eval`'d statement of it, or find the degenerate constructor (`pure`, `empty`, identity suffix) that refutes it. Correcting `<<` to `≤` in both the subtype *and* the lemma took one edit; raising the priority of the exhaustiveness check is the durable fix.


- 2026-11-02 — **An unfold recipe is not transferable to a sibling definition.** An "unfold recipe" that worked for one definition is not transferable to a sibling that differs only in *what its body mentions*, and the failure looks like "motive is not type correct". A recursive definition's unfolding lemma was proved with `conv => lhs; rw [f.eq_def]; dsimp only; rw [h]`. The sibling definition — same recursion scheme, same `match _ : n - m with` shape — fails this recipe twice over: `dsimp only` reports "made no progress", and without it `rw [h]` reports "motive is not type correct" because the discriminee has been generalized to a fresh binder (the body mentions an extra parameter, so `.eq_def` abstracts it). The fix is `rw [f.eq_def]; split` with the branches closed directly (and, for a `match`-in-`match` body, `simp only` to force the inner one, then `split`, then `injection` on the discriminant equation to realign `split`'s freshly-named binders with the ones in the statement). **The diagnostic:** when a copied recipe fails with "motive is not type correct", do not hunt for the right lemma — print the *unfolded* goal (`trace_state` after `rw [f.eq_def]`) and look for a `⟨x✝, c✝⟩`-style generalized binder; then choose `split` over `rw`.


- 2026-11-02 — **`filterMap` lists need a length bound: `List.length_filterMap_le`.** `filterMap`-based candidate lists need a *length* bound lemma, and `List.length_filterMap_le` already exists with its arguments in `(f, l)` order. An auxiliary list built by `(l).attach.filterMap (fun p => …)` is the right shape for "keep the membership witness while dropping the ones that fail a decidable test", but a well-foundedness measure that counts its length then needs `(filterMap f l).length ≤ l.length`. Writing that by hand (`induction`, `List.filterMap_cons`, `split`, `omega`) works but is unnecessary: `List.length_filterMap_le` is in the stdlib and takes **`f` first, then `l`** (`List.length_filterMap_le f l`), unlike most `List.*` lemmas — a `_ le _`-style argument order is the trap. Compose with `List.length_attach` (a lemma, not a function: use `List.length_attach` bare, not `List.length_attach _`) for `attach`-based lists.

- 2026-11-02 — **A "discharge for a concrete case" task is a test of the definition.** A "discharge this hypothesis for a concrete case" task is a *test* of the definition, so make the test able to fail. Adding `instance`-style base facts (`unambiguous (byte)`, `functional (byte)`) for predicates that had only ever been *hypotheses* is worth doing even when the proof is trivial, because it is the only thing that can catch a typo in the definition — but only if you **verify load-bearingness by mutation**: temporarily weaken or re-spell the definition (e.g. quantify over two independent byte strings instead of one) and confirm the instance's proof then *fails*. If the mutated version still proves, the instance is vacuous and tests nothing. This is the same discipline as proving a `sorry`-gate is real by stubbing a theorem and watching the build fail — the check is cheap and it is the difference between "we have a test" and "we have a ceremony".


- 2026-11-02 — **`USize`/`Array` proof obligations: verify by exhaustive `#eval`.** A proof obligation stated at `USize`/`Array`-level arithmetic must be *verified by exhaustive `#eval`* the same way a `Nat` identity is, and the answer is often "equal because `min` is AC, not because the code matches". Two implementations of the same clamped-window update were documented as agreeing "term-for-term"; they do not — one computes `min len (min (n-dc) (slen-sc))` and the other clamps sequentially (`len` against `n-dc`, then the result against `slen-sc`). They agree **value-for-value** by associativity and commutativity of `min`. That distinction is the whole content of a trust-seam argument: a reader who compares the two line by line will "fix" a difference that is not a bug, and a reviewer who is told "identical" will not look for the real invariant. Write the *reason* (AC) and the *order actually used*, and check it exhaustively over small values (`n, slen < 6`, offsets/`len < 9` is 2.3M tuples and runs instantly). Same entry point as the `Nat`-identity rule: one `#eval` line, before writing the prose.


- 2026-11-02 — **`rw [f.eq_def]` failing: unfold, don't hunt for a lemma.** When `rw [f.eq_def]` fails with "did not find an occurrence of the pattern `n - m`" on a `match`-defined function whose scrutinee is *plainly* present, the missing step is a bare `dsimp only` between the two rewrites — not a `cases`, not a `split`, not a restatement. A structurally recursive `def` compiled from `match n - m with …` elaborates to `match n, s, m, acc with | n, s, m, acc => match _hm : n - m with …`, i.e. an outer **tuple-of-all-arguments** match. `conv => lhs; rw [f.eq_def]` produces that wrapper; the inner `n - m` is then not syntactically reachable, so `rw [hk]` reports the pattern as absent and the error reads like a wrong-lemma or wrong-type problem. The working recipe is exactly three steps: `conv => lhs; rw [f.eq_def]`, then `dsimp only`, then `rw [hk]`. Same shape at a *successor* scrutinee and at a *zero* one. **Package it as a named lemma the moment it works** (one for each constructor form of the scrutinee) rather than re-deriving the recipe at every call site — this is a proof-engineering step that took several failed sessions to name, precisely because every failure mode looks like a type error. Corollary: if `split` keeps producing case tags that do not match (`h_1` alone, or a binder named `heq`), and `cases n - m` renames the equation out of the hypotheses, you are in this situation — reach for `dsimp only` first.


- 2026-11-02 — **A typeclass argument can make a lemma un-rewritable.** A typeclass argument (`Membership`, `DecidableEq`, `LE`) is selected on the *syntactic head* of a type, so two definitionally-equal spellings of the same list type get *different* instances — and the error looks like a wrong-type error, not an instance error. With two aliases whose element subtype is spelled `decode p (drop m s).bytes` in one place and `decode p (drop 0 (drop m s).bytes)` in another (`rfl`-equal, verified), passing a list of one to a function expecting the other fails with `Application type mismatch: The argument List.instMembership has type Membership (α × S (drop 0 (…)).rem) (List (…)) but is expected to have type Membership (α × S (drop m s).rem) (List (…))` — the complaint names `List.instMembership`, not your term, which is why it reads as nonsense. **Rule: when two spellings of a list/scalar type are only *definitionally* equal, do not mix them** — pick the spelling the consuming function's own signature produces, and state any helper lemma at that spelling. This is a distinct trap from rewriting under `List.attach`: nothing here is a `rw` motive problem, it is instance resolution, so `cases`/`rfl`-per-branch does not help and the fix is purely to unify the spelling.


- 2026-11-02 — **`#eval` a `Nat`-subtraction identity exhaustively first.** `#eval` a `Nat`-subtraction identity *exhaustively over small values* before writing a lemma for it, and treat any `omega` counterexample report as evidence that the identity is false rather than that `omega` is weak. Two sessions were lost to identities like `n - (m + (n - m - r)) = n - m - r` that "looked right" and are **false** (`r = 0, m = 0, n = 1` refutes it), while the true statement was `… = r`. The check costs one line and settles it:

  `#eval (List.range 8).all (fun n => (List.range 8).all (fun m => (List.range 8).all (fun r => if r ≤ n - m then decide (<candidate identity>) else true)))`

  A `false` tells you to re-derive the identity; a `true` tells you the statement is right and only the proof is missing. Relatedly, `omega` cannot derive `m ≤ n` from a hypothesis mentioning `n - m`: truncated subtraction collapses both `n ≤ m` and `m > n` to `0`, so **any lemma about `n - m` must be case-split on `Nat.le_total m n` first**, with the degenerate branch closed by `n - m = 0 → r = 0`.


- 2026-11-02 — **`conv_lhs`/`conv_rhs` don't exist in Lean 4.34.1.** `conv_lhs`/`conv_rhs` do not exist in Lean 4.34.1 — use `calc`, `nth_rewrite`, or a named `have` — and there is no `List.bind` (it is `flatMap`) nor `List.filter` returning `Option` (it is `filterMap`). A tactic block written from memory with `conv_lhs => rw […]` fails with a bare `unknown tactic`, which reads like a missing import; likewise `l.bind` fails with `Invalid field 'bind': the environment does not contain 'List.bind'`. Neither is recoverable by `open`, so grep the toolchain rather than assuming the mathlib-era spelling. `conv => lhs; rw […]` (the non-suffixed form) is also unavailable here, so prefer `calc` chains — they are clearer anyway when the goal is a multi-step `Nat` identity.


- 2026-11-01 — **A diagnosis of why a proof won't close is itself a claim to test.** A *diagnosis* of why a proof will not close is itself a claim to test with a counterexample — a plausible-sounding missing hypothesis can be false, and re-recording it as "the fix" costs the next session a duplicated refutation. A task was recorded as "the derivation needs hypothesis H alongside the ones we have"; a later session built a two-line counterexample showing the original hypothesis set **already satisfies H** and still fails, so the recorded diagnosis was wrong and had to be overturned in place. **Rule:** when you conclude "we just need H", prove `¬ (existing → goal)` *and* `existing ∧ H` is satisfiable-without-goal — i.e. exhibit a witness that has `H` and still refutes. Otherwise you have replaced one false statement with another. Corollary for handoffs: a refutation written as a theorem in the source is durable; the *same* refutation written as prose in a notes file drifts, so amend the prose entry in the same commit that lands the theorem.

- 2026-11-01 — **A `Prod.Lex` ranking that elaborates can still break proofs.** A `termination_by` `Prod.Lex` ranking that "works" for the definition can still make the theorems unprovable — check the *proof* shape before committing to the measure. A `mutual` pair where the caller is ranked `(·, n + 1)` and the callee `(·, n)` type-checks fine, but `Prod.Lex` then has **no reflexive case**, so when you want to prove *both* members' congruences at the same state, neither can call the other at an equal key: the induction hypothesis is only available *strictly below* the current key. Symptom: the base cases and all the unfolding go through, and the only failure is the hand-off ("expected `Prod.Lex … (state) key`, got `Prod.Lex … (a, b) (a, b.succ)`"). Fixes, in order of preference: (a) state the two facts so that the one that needs the other is ranked *lower*; (b) prove the pair at one key in a single statement whose induction hypothesis is the *conjunction* (the recursor then hands you the sibling at the same key); (c) re-rank the definition so the *descending* direction is the one that carries the `+1` tick. Do not try to discharge an equal-key edge — there is nothing to discharge it with. **Follow-up (2026-11-02), because this entry's framing sent a later session down the wrong path for hours: prefer (b) *first*, and treat it as the intended route rather than a last resort.** When you are proving *two* facts about a `mutual` pair, put **both** in the caller's motive (`motive1` = `fast ∧ search`) and let the recursor's own callee-hypothesis (`motive2`, which the `mutual_induct` already hands you at a strictly shorter sub-measure) supply the sibling. That works with **no** re-ranking, **no** change to the `termination_by`, and **no** change to any declaration's shape — so fixes (a) and (c), which both mean editing the definition, are usually unnecessary. The tell that (b) is available: `#check @f.induct` shows two motives, one per member; if so, the pair is already reachable and the "ranking obstacle" is not real.


- 2026-11-01 — **`rw [f.eq_def]` misses an applied occurrence under a nested `match`.** `rw [f.eq_def]` does not fire on an applied occurrence when `f`'s body is a `match` nested inside another `match`; `cases` the scrutinee first. For a function written `| args => match x with | … => match y with | …`, `rw [f.eq_def]` on `f a b c` fails with "did not find an occurrence of the pattern" even though the term is plainly there. Two working routes: `cases` the outer scrutinee (so the application reduces structurally), or state the unfolding as an explicit `have h : f a b c = (match …) := by rw [f.eq_def]` (this form *does* elaborate when the goal is the bare equation) and then `rw [h]`. Related: a `def` compiled from a `match` with a `_hm :` proof binder produces a *dependent* `match`, and `generalize`/`rw` on its scrutinee then fails with "motive is not type correct" — reduce it with `cases`/`rfl` per branch rather than rewriting.


- 2026-11-01 — **In a `mutual` block the first item must be a `def`/`ind`-family.** In a `mutual` block the first item must be a `def`/`inductive` — a `/-- … -/` docstring immediately after `mutual` is a parse error ("unexpected token '/--'"), and putting the docstring *before* `mutual` attaches it to the block, not to the definition. Write the documentation as a plain `/- … -/` or `--` comment above `mutual`, and leave the per-definition docstring out (or `add_decl_doc` it afterwards). The error message is unhelpful because it lists *every* command head as "expected", which reads like a missing keyword rather than a misplaced comment.


- 2026-11-01 — **After 3-4 failed rewrites, question the *statement.** * When a proof keeps failing on rewrite shapes after 3-4 attempts, stop and question the *statement*, not the tactics. A bridge lemma `fastRoot = spec` was pursued for dozens of tactic iterations ("did not find an occurrence", "motive is not type correct") before it was tested empirically — and turned out to be **false**: the fast path committed to the first candidate while the spec backtracked. The tell is that the failures are *all about index alignment and match-shape*, never about mathematics; that pattern means the two sides of the equation are not the same function. **Cheap falsification test for any "these two decoders/parsers/evaluators agree" lemma: build a tiny input where they differ structurally, `#eval` both, and compare.** Do it *before* the proof, not after; a `#eval` line costs seconds and can save a session. This is the same class as the earlier "refuted diagnosis" entries, but the lesson is sharper: a *statement* can be wrong in a way no amount of tactic work reveals.


- 2026-10-31 — **For an indexed carrier, state equalities pointwise.** For a `Sig`-like indexed carrier (`Sig : Nat → Type`, an `n`-vector), state equalities *pointwise* (as reads at indices) to avoid a length cast that then blocks everything. The natural carrier-level lemma (`x.vec = drop …`) forces a cast at the index (`drop o s : Sig (n - o)`, not `Sig j`), and that cast is opaque to `rw`: every downstream rewrite fails with "motive is not type correct". Stating the *same* fact pointwise (`x.vec i = s ⟨i.val + …, _⟩` for `i : Fin j`) has **no cast anywhere**, and the downstream proof becomes `Fin.ext` + `omega`. This was the single decision that unblocked a month-long stuck proof; the cast form was a dead end attempted many times.


- 2026-10-31 — **`omega` can't use a hypothesis containing an unreduced projection.** `omega` will not use a hypothesis whose type contains a projection that hasn't reduced. A hypothesis shaped `h : x.len ≤ (drop m s).len` looks usable, but `omega` sees the `drop` and gives up. Fix: **restate it numerically first** — `have h' : x.len ≤ n - m := h` — then `omega` closes immediately. Same class as the modulo rule: `omega` wants a plain numeric hypothesis, not one wrapped in a definition.


- 2026-10-31 — **`congr 2` can be the whole proof of a recursion equation.** `congr 2` can be the entire proof of a `WellFounded.fix` recursion equation, and is load-bearing when it is. To unfold a `WellFounded.fix`-defined recursive function at a `Nat.succ` index: `rw [f, WellFounded.fix_eq]` then `simp only [Nat.add_one]` then `congr 2`. The last step discharges the residual comparison of the fix's `ih` against the function itself — which *is* the fix point, definitionally — so the goal does not close without it. Do not delete it as "redundant"; a `congr` that seems to do nothing may be doing the only step that matters.


- 2026-10-31 — **A `match`-based recursion's `.eq_def` rewrite is often complete.** A `match`-based recursion's `.eq_def` rewrite is often a complete proof, so follow it with nothing. `rw [f.eq_def]` on a `match`-defined function whose scrutinee is already a known constructor form reduces the goal entirely; appending `cases`/`simp` to be safe then errors with **"No goals to be solved"**. If a tactic line errors that way, the fix is to *delete the following lines*, not to add `try`.


- 2026-10-28 — **A lazily-composed *input* is the same trap as a lazy result.** A lazily-composed *input* is the same trap as a lazily-composed result: feeding a "dropped prefix" function its own output builds a closure chain, and reading through it is Θ(depth). A decoder returned its remainder as a function (`drop k s` is a *closure over `s`*, cheap and non-copying) — which is the right design for memory, and the wrong one for iteration. Passing that remainder back in as the next step's input **composes** the closures, so reading byte 0 at depth `k` applies `k` closures: O(1) per step becomes O(k), O(n) becomes Θ(n²). Measured on otherwise identical work (n `decode` calls, same helpers): **chained remainder 92,876 µs vs re-derived from the root 139 µs at n=4096 — 668×**. Fix: keep the **original** input fixed and carry a consumed-count cursor, re-deriving each step as `drop m root`; the composition lemma (`drop m (drop k s) = drop (k+m) s`, up to the length cast the type index forces) is what licenses it. Effect: 24.9 s → 2.75 ms at n=65536, and the walk goes linear. **Diagnostic**: if a "fast" lazy carrier is O(1) per step yet the whole run is super-linear, time `chained` vs `flat` over the same helpers — a large gap is the chain, not the algorithm. Corollary: this is invisible to `#print axioms` and to any per-operation profile; only an end-to-end A/B that differs in *exactly* this one dimension finds it.

- 2026-10-28 — **The result type decides the order of magnitude.** The *result type* decides the order of magnitude, and the gap between a `List`-returning and a cursor-returning step is ~5× on the same reads. Same data, same machine, same run, one process — measured against a `memcpy`-class bulk op as the C reference:

  | path | MiB/s | vs `memcpy` |
  | --- | --- | --- |
  | `memcpy`-class bulk op | 1,891 | 1× |
  | **bulk cursor decode** (read a byte, `Array.push`) | **222** | **8.5×** |
  | plain `Array.get` loop | 307 | 6.2× |
  | per-step `List` decode (`[(a[i], i+1)]` per byte) | 40 | 47× |
  | backtracking *search* decoder | ~0.01 | ~10^5× |

  **Rule: a small single-digit multiple of C is reachable in pure Lean** (`Array UInt8` + an integer cursor + an `Id.run do` accumulating loop, ~8.5×), so "Lean is 20-40× off C" is an *architecture* statement, not a language one. A path that is 47× is returning a `List` per step (a cons cell + `Prod` + boxed `Nat` for what is one array read); a path that is 10^5× is doing a **search** where a single pass would do. Diagnose by measuring one step in isolation: 6,100 µs for n steps of "one array read" vs 767 µs for the same reads in a plain loop is a 8× that no scalar-type change can touch. Corollary: assert the **ratio to a same-run `memcpy`**, never an absolute MiB/s floor — an absolute floor is machine-dependent and gets tuned down the first time CI is slow, while the ratio is the property you actually mean. Corollary 2: when the requirement is "within N× of C", make the *result type* the first design question, before any FFI or backend work.

- 2026-10-28 — **Measuring Lean performance: three traps that report `0 us`.** Measuring Lean performance has three traps that all report `0 us` or a plausible-but-wrong number; force the value or you measured nothing. (1) **`lake env lean file.lean` *interprets*** — it does not compile, and a `main` defined there **does not run at all**, so timings from it (or from `#eval` on a large computation) are meaningless; you need a real `lean_exe` (`lakefile.lean`: `lean_exe foo where root := \`Foo`) and run the built binary. (2) **Dead-code elimination**: if you time `(f x).length` or `(g x).1`, the compiler can compute only the length/index and elide the payload — a function that *should* take seconds reports `0 us` while printing a correct-looking answer. Force the whole value through a returned tuple, e.g. `let (out, dt) ← timeBatch 1 fun _ => f x` where `timeBatch` returns `(α × Nat)`, exactly the shape a bench harness should have. (3) **A warm-cache first call is not a measurement**, and neither is one run — batch `reps` and divide, and sanity-check by scaling `n` (a clean 4× time for 2× size means Θ(n²), which is usually a bug, not a constant factor). **Acceptance test: if any of your lanes reports `0 us`, treat it as "not measured" and fix the forcing — never as "instant".** Corollary: an A/B must differ in *exactly one* dimension; hold the types, the helpers, and the input identical, so the delta is attributable.

- 2026-10-27 — **`decide_eq_true (by omega)` on a *disjunction* leaks.** `decide_eq_true (by omega)` on a *disjunction* leaks `Classical.choice` — `omega` closes a `∨` by case analysis (trichotomy), so building the disjunct explicitly is the fix. `Classical.choice` — `omega` closes a `∨` by case analysis (trichotomy), so building the disjunct explicitly is the fix. `#print axioms` on `theorem t (n : Nat) (h : 65 ≤ n ∧ n ≤ 70) : decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 70)) = true := decide_eq_true (by omega)` reports `[propext, Classical.choice, Quot.sound]`, while `decide_eq_true (Or.inr h)` on the same goal is clean. `decide` is not the problem — the *disjunctive* proof handed to it is. This is the same `Nat.lt_or_gt_of_ne`/trichotomy family as the earlier `omega`-disjunction entry, but the composition trap is far more common and is easy to miss because the goal looks like plain arithmetic: **rule — in a `Classical.choice`-gated law, never hand `omega`/`by_contra`/`decide_eq_true` a disjunctive goal; build the disjunct with `Or.inl`/`Or.inr` and let `omega` close only the conjunctive/arithmetic leaf.**

- 2026-10-27 — **A `match`/`if` on a `Bool` in the goal is a dependent match.** A `match`/`if` on a `Bool` *in the goal* (with `h : b = true` in context) is a dependent match: `subst h; rfl` and `cases b` both fail. The symptoms are "`rfl` failed: the left-hand side `match true, ⋯` is not definitionally equal to …" and, for `cases`, "Dependent elimination failed". Neither is a `Classical.choice` leak — it is the motive mentioning the discriminee. Fix: `cases b <;> simp_all`, or restate so the match is not dependent (move the discriminee into a hypothesis), or prefer `if h : p then` to keep the fact in the branch. Recorded separately from the leak catalogue because the *fix* is different: no axiom problem, just a motive problem.

- 2026-10-27 — **`if_pos`/`if_neg` deprecated: use `ite_eq_left`/`ite_eq_right`.** `if_pos`/`if_neg` are deprecated in favour of `ite_eq_left`/`ite_eq_right` — and the replacements are *applied*, not `rw`-able and not `Iff`s. Both halves are deprecated (not just `if_neg`), so a repo-wide `if_pos`/`if_neg` habit emits warnings that a `-DwarningAsError` gate turns into build failures. The shapes are `ite_eq_left : c → (if c then t else e) = t` and `ite_eq_right : ¬c → … = e` — functions of a proof argument. Write `exact ite_eq_left h` or `rw [show (if P then a else b) = a from ite_eq_left h]`; `rw [ite_eq_left]` bare and `.mpr` **do not work** (no `Iff` projection to take).

- 2026-10-26 — **Bisecting a proof: extract the sub-argument, don't insert `sorry`.** When a proof refuses to compile and you want a clean slate, never `git stash`/`git reset`/`git checkout --` the file — move the broken *theorem* to a `sorry` instead, so the library still builds and you can iterate in a scratch file. Debugging a hard lemma, the library is unbuildable, so `lake env lean` on a scratch probe fails too ("olean does not exist") — which tempts a "revert and start over". Reverting broadly destroys verified sibling work (it did, mid-session). The cheap, safe move is to stub the one declaration (`:= by sorry`), let `lake build` go green, then iterate the real proof in `/tmp/probe.lean` against the built library — with `sorry` you also get the *goal state* printed, which is usually the fastest way out. Commit incrementally (one base / one law family per commit) so a revert is never tempting.

- 2026-10-26 — **`simp [f] at h` needs `f`'s match depth to match `h`'s.** `simp [f] at h` where `f` matches on a list *nested one level deeper* than `h` shows will leave an unreduced `match` — `rcases` the list down to a concrete length first. a `def` whose `match` covers lists of 1–4 elements will not reduce on `x :: y :: rest` until `rest` is known to be `[]`/`[_]`/`[_,_]`; `simp only [<the def>, Option.some.injEq] at h` then `subst h; rfl` per arm is the reliable pattern, and the *impossible* arms (5+ elements) reduce to `none = some a` and close by `simp [unapply] at h` alone. Also: a `simp` argument reported "unused" in one arm is usually needed in the *other* arms — don't delete it globally, delete per-arm, or you trade a warning for a compile error.

- 2026-10-26 — **`dsimp only []` is not always a no-op.** `dsimp only []` is NOT always a no-op; "remove the no-op" can break the proof.
  A cleanup ticket called `dsimp only []` a no-op, but deleting it made a later `rw` fail
  "did not find an occurrence of the pattern". `dsimp only` with an empty list still performs
  beta/iota/zeta reduction — here it unfolded a `Sigma`/`Option` wrapper so the goal was
  stated in the arithmetic form the next step matched (a `a + b - b`-shaped index and a
  concatenation spelling that only appears after zeta-reduction). Before "cleaning up" any `dsimp`/`simp only []`, delete it and recompile; if a
  later step stops matching, it was load-bearing — then replace it with an explicit
  `dsimp only` plus a comment saying why, rather than restoring an opaque `[]`.


- 2026-10-25 — **A *dependent* `cases`/`match` on a list whose .** equation** (not a bound) sits in the context is itself a `Classical.choice` leak — restate the hypothesis by *number* (`≤`/`<`) before matching.** Proving `exists cs, unapply bs = some cs` with the hypothesis `bs.length = 1 ∨ bs.length = 2` in scope and `match bs with | [v0] => … | [] => simp at h`, the proof term goes through `Eq.ndrec`/`noConfusion` (the `match`'s motive mentions `bs`), and `#print axioms` reports `Classical.choice` **even though every lemma you cite is `[propext]`-clean and the same proof with no hypothesis at all is clean**. Swapping the disjunctive equation for numeric bounds — `(hlen : 1 ≤ bs.length) (hlen2 : bs.length ≤ 2)`, then `match bs, hlen, hlen2 with` — makes the elimination non-dependent and the law `[propext, Quot.sound]`-only again. Diagnostic shape to remember: `#print axioms` says `Classical.choice`; bisect the *skeleton* (drop the body to `⟨_, rfl⟩`) and it still leaks ⇒ the leak is in the `match`/`cases`, not the arithmetic. Corollary: the same trap hits `Partial`-style length hypotheses `ds.length = k`, so **derive** the index from the term (`count ds.length …`, not `count k …` plus `ds.length = k`) rather than threading an abstract `k`. The general rule unifying all the `Classical.choice` entries in this file: a hypothesis whose *type mentions* the variable you are about to eliminate makes that elimination dependent, and dependent elimination reaches `Decidable`/`noConfusion` machinery that is not axiom-free.

- 2026-10-25 — **`simp at h` cannot close a list-length contradiction.** `simp at h` on a hypothesis `h : (a :: t).length = k` (or any list-length contradiction) can pull in `Classical.choice` (it reaches `List.length_eq_zero`/`Nat`-`Decidable` instances in the full context) — same family as the `omega`/`decide` leaks. In a `Classical.choice`-gated law, replace `simp at h` with an explicit `simp only [List.length_cons] at h; omega` (or `simp only [List.length_nil] at h; omega` for the `[]` case), where `omega` stays constructive on the resulting `Nat` arithmetic. Diagnose exactly as usual: `#print axioms <your theorem>` is the only authoritative gate; each cited lemma being clean is necessary but not sufficient, because the leak lands in a generated `_proof_*`.

- 2026-10-25 — **Proving two `Sigma`s equal across a length rewrite.** To prove `⟨n - k + k, cat x y⟩ = ⟨n, z⟩` (two `Sigma`s at *definitionally different but equal* lengths) you cannot `apply Sigma.ext` then `apply heq_of_eq` — `heq_of_eq` demands both sides in the *same* type, so it fails on `n - k + k` vs `n`. Three working shapes, in order of preference: (1) `have hlen : n - k + k = n := Nat.sub_add_cancel hle` and assemble `hsig : (⟨n-k+k, cat x y⟩ : Sigma fun m => Sig m) = ⟨n, z⟩ := Sigma.ext hlen (by have h1 : HEq (cat x y) (cast (congrArg Sig hlen.symm) z) := heq_of_eq hbytes; exact h1.trans (cast_heq (congrArg Sig hlen.symm) z))`, where `hbytes : cat x y = cast (congrArg Sig hlen.symm) z` is the pointwise equality — `cast_heq` supplies the `HEq` across the differing lengths; (2) better, `subst` the length away first so no `Sigma.ext` on unequal lengths arises; (3) `cases hlen` **fails** with "dependent elimination" when `n` is also the carrier's index — do not reach for it. A residual `cast ⋯ x.vec` in the goal after rewriting means the two `fst`s are not syntactically equal, and you are fighting the wrong shape.

- 2026-10-25 — **`omega`'s disjunction search leaks `Classical.choice`.** `omega`'s *disjunction* search (`k < n ⊢ k = 0 ∨ k = 1 ∨ … ∨ k = n-1`) leaks `Classical.choice` via `Nat.lt_or_gt_of_ne` (trichotomy); the clean fix is nested `cases k` + `omega` only** for the `False` contradiction.** The rejection/`hall`-style byte case commonly wants `k = 0 ∨ k = 1 ∨ … ∨ k = n-1` from `hk : k < n` for a free `k`. `omega` discharges it, but `#print axioms <.theorem>` reports `Classical.choice` because the generated proof turns `Nat.lt_or_gt_of_ne` / `Nat.lt_trichotomy` (both `Classical.choice`-dependent) — even though `#print axioms` on an *isolated* `theorem t (k) (hk : k < 4) : k = 0 ∨ … := by omega` is clean (context-dependent). The `#print axioms` gate is the *only* authoritative check; each named dependency being clean is necessary but **not** sufficient (the `_proof_*` subproofs like `YourThm._proof_1_4` are where the leak lands, visible via `#print axioms YourThm._proof_1_4`). Fix: `cases k with | zero => simp | succ k1 => cases k1 …` down to `n-1`, then the final `| succ k₍ₙ₋₁₎ => exfalso; omega` (a `False` goal, where `omega` stays constructive). Spell this once per width as a reusable `nat_lt_four` / `nat_lt_eight` in `Common` rather than inlining.


- 2026-10-25 — **`List.ofFn` head extraction: `List.ofFn_succ` + `List.head!`.** The clean `List.ofFn` head extraction is `List.ofFn_succ` + `List.head!`, *not* `List.getElem_ofFn` on a `Fin` index. To prove `s ⟨0, ·⟩ = c0` from `htail : List.ofFn s = [c0, c1, c2, c3]`: `have hsucc : List.ofFn s = s ⟨0, by decide⟩ :: List.ofFn (fun i : Fin 3 => s i.succ) := List.ofFn_succ; have hcons := … (rw [← hsucc, htail])…; have hhead := congrArg (fun l : List UInt8 => l.head!) hcons; simp [List.head!] at hhead` — `rfl` then closes `s ⟨0,·⟩ = c0`. The `List.getElem_ofFn` route fails because `(List.ofFn s).length` is **not** definitionally `n` (`List.length_ofFn` is a theorem, not `rfl`), so `by decide` on `0 < (List.ofFn s).length` reports "Expected type must not contain free variables"; `List.ofFn_succ` exposes the head as a raw `cons` and `head!` projects it with no `Fin`-length proof. **Corollary (2026-11-05): `List.length_ofFn` cannot be `▸`-applied at a `Fin`-index type at all.** `List.length_ofFn : (List.ofFn f).length = n` has the *length* as its RHS, so using it to transport a proof `hi : i < (List.ofFn sb).length` into `i < 8` fails with "invalid `▸` notation, expected result type of cast is `i < 8`, however the equality `List.length_ofFn` of type `(List.ofFn ?m).length = ?m` does not contain the expected result type on either the left or the right-hand side" — the implicit `?m` is not yet `8`. State the fact at the index instead: prove a `∀ k (hk : k < 8), sb ⟨k, hk⟩ = s₀ ⟨k, hk⟩` helper and use it inside `List.ext_getElem`, which never needs the length cast. When `sb : Sig 8` is literally `Fin 8 → UInt8`, `(List.ofFn sb).length = 8` is *definitional*, so `simp` closes that sub-goal with no lemma at all.


- 2026-10-24 — **`decide`/`omega` on a goal whose `Decidable` must be synthesised.** `decide`/`omega` on a goal whose `Decidable` must synthesize `∀ i : Fin n, P i` leaks `Classical.choice`; close the *free-`Fin`* byte case with `rcases i with ⟨k, hk⟩; rcases (k = 0 ∨ … ∨ k = n-1) with rfl | … <;> rfl`, never `decide`. When a rejection/roundtrip proof needs "byte `k` of this literal list is `b`" for `i : Fin n` with `i` a free variable, the naive `rw [hi]; decide` (with `hi : i = ⟨0⟩` via `Fin.eq_of_val_eq`) forces instance search for `Decidable (∀ i : Fin n, s₀ ⟨i…⟩.toNat = b)`, whose candidate list starts with `Classical.propDecidable` — the synthesized proof carries `Classical.choice` even though *every named lemma* you cited is `[propext, Quot.sound]`-clean (`#print axioms` on each will agree, while `#print axioms` on your theorem reports `Classical.choice`, and `Expr.getUsedConstants` shows no culprit — the leak is in an auto-generated `_proof_*`/`Decidable` instance, invisible to theme-pretty-printer). The clean spelling is `rcases i with ⟨k, hk⟩; have hk4 : k = 0 ∨ k = 1 ∨ … ∨ k = n-1 := by omega; rcases hk4 with rfl | rfl | … <;> rfl` — `rfl` reduces the `List.getElem` of the literal list at the now-concrete index with **no** `Decidable` search, and `#print axioms` is then `[propext, Quot.sound]`. (The proof of "`[65,65,65,65][i] = 65` for `i : Fin 4`" thus closes by `rfl`, not `decide` — and `simp [theByteList]` first `drop`s the literal prefix down to `[65,65,65,65][…]`.)


- 2026-10-24 — **`omega` on a `Nat`-subtraction trichotomy (`n - j = 0 → j = n`) leaks `Classical.choice`.** Use `Nat.sub_eq_zero_iff_le.mp` + `Nat.le_antisymm` instead. To pin `j = n` from `n - j = 0` given `j ≤ n`: `have hle : n ≤ j := Nat.sub_eq_zero_iff_le.mp hz; exact Nat.le_antisymm htle hle` (`Nat.sub_eq_zero_iff_le` is `[propext]`, `Nat.le_antisymm` is axiom-free). Similarly a `4 ≤ n - t.remaining` over a `hm : m ≤ n - t.remaining` + `hm₄ : m = 4` is `simpa [hm₄] using hm`, not `by omega`; and a `4 ≤ 2` contradiction is `Nat.le_trans h4 h2` → `False.elim ((by decide : ¬ (4:Nat) ≤ 2) h42)` or `cases h42`. The rule generalizes the skill's earlier "`Nat.mul_lt_mul_left` is `Classical.choice`-dependent" note to **sub-trichotomy**: `omega`/``decide`` on `Nat` `n-m` triggers `ofNat_sub_dichotomy`→`Classical.propDecidable` in the full dependent context even though an isolated `#print axioms` of the *same* `omega`/`decide` goal reports clean. The `#print axioms <your theorem>` is the only authoritative gate check; `#print axioms <each lemma>` being clean is necessary but **not** sufficient.


- 2026-10-24 — **Stdlib `Nat` `<`-cancellation lemmas are `Classical.choice`-dependent; the `≤`/`=` forms
  are clean.** `Nat.lt_of_mul_lt_mul_left`, `Nat.mul_lt_mul_left`, `Nat.lt_of_mul_lt_mul_right` all
  `#print axioms` to `[propext, Classical.choice, Quot.sound]` (they route through `Decidable`-`by_cases`),
  while `Nat.mul_le_mul_left`, `Nat.le_of_not_gt`, `Nat.lt_of_le_of_ne`, `Nat.succ_le_of_lt`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.sub_sub_self` are `[propext]`-or-less. **For an
  axiom-gated law, `#print axioms <lemma>` *before* using any stdlib arithmetic lemma** — one `Classical.choice`
  in a single `Nat` step silently pushes the whole theorem off the `[propext, Quot.sound]` gate, and only
  `#print axioms <your theorem>` (not a green build) surfaces it. Replace `4*a < 4*b → a < b` with a tiny
  `private theorem … (h : 4*a < 4*b) : a < b := by omega` — `omega` is constructive.

- 2026-10-24 — **`omega` doesn't see field projections: surface them as `have`s.** `omega` does not see field projections (`t'.hle`, `i.isLt`): surface them as explicit `have`s.
  `omega` only uses *local binder* hypotheses, so `t : S` contributes no `t.field ≤ n` and `i : Fin k`
  contributes no `i.val < k`. Before `omega`, write `have hle : t.field ≤ n := t.hfield` and
  `have hi : i.val < k := i.isLt`. The trap is worse in a **theorem statement's** `(by omega : i.val + L < m)`
  index annotation: that `omega` elaborates in the *statement* context (no `have`s in scope), so either inline
  the facts (`(by have hi := i.isLt; have hle := t'.hle; omega)`) or drop the annotation and pass the index proof
  as a named `(hidx : …)` parameter — the caller then closes the proof-term mismatch by proof irrelevance.

- 2026-10-24 — **`omega`'s Int-model emits *spurious* "counterexample may satisfy the constraints" on Nat
  subtraction inside a large context** (e.g. `m₁ + m₂ - j` with `j = 4·|rest|` and
  `m₂ < j`; the model lets `a - b` go negative, so its `a - b ≤ -1` constraint violates the real
  hypothesis `h`). Fix: don't hand `omega` the whole context with Nat-sub terms — first `rw` the equality hypotheses
  *into the goal* (`rw [← hL, ← hm₁len]` is safe on a plain Nat inequality, since only the goal's occurrences are
  rewritten), which leaves a clean `4*a < 4*b` / `4*a + 4 ≤ 4*b` fact, then finish with a minimal `omega` or a
  constructive `Nat.mul_le_mul_left` step. (`rw [hL]` fails differently when `hL`'s LHS is itself a *type index* —
  see the dependent-index entry below.)

- 2026-10-24 — **`rw [hm₂ : m₂ = 0]` fails with a dependent-motive error when `m₂` occurs in the *type* of a
  projection the goal mentions** — `x.len` for `x : Sig (m₁ + m₂)`, even when the goal
  `(m₁ + m₂ - x.len) + 4 ≤ m₁` is a plain Nat inequality. `rw` abstracts `m₂` everywhere in the goal,
  including inside `x`'s type, and refuses. Use `simpa [hm₂] using x.hle` (simp rewrites at the `Nat` level
  without abstracting the projection's type) or assemble the arithmetic explicitly (`Nat.sub_add_cancel t'.hle`,
  then `rw [h] at hsub`, then `Nat.add_left_cancel`) instead of `rw`-ing the equality.


- 2026-10-24 — **Do not fabricate paper provenance for your own derived combinators; verify the source
  actually defines them before writing "paper §X" in a docstring or README.** A faithful port adds
  combinators *in the spirit of* the source, but the paper only defines `many` (§3.4) and `chainl1` (§6.1);
  `sepBy`/`chainr1`/`optional`/`maybe`/`choice`/`count`/`manyUpTo` are the *port's own* additions and must be
  labeled as such ("not in the paper"), not cited to a section (§6.2 is the paper's *Abstract Syntax*,
  which defines no combinators at all). `grep` the source paper for each combinator name before citing it;
  a reviewer will.


- 2026-10-22 — **`termination_by` on a `where`-nested recursive proof must name the *helper's own* parameter, not the
  outer theorem's binder.** A `theorem f (bs) : … := exact go bs where go : (l : List α) → …` with `go` recursing
  three-elements-deep (`b0 :: b1 :: b2 :: t2 ↦ go t2`) needs `termination_by l => l.length` **inside `go`'s
  definition** (`decreasing_by …` right after the `where` cases) — writing `termination_by bs.length` after the whole
  theorem errors `Unknown identifier bs.length`. Also: `decreasing_by simp_arith` is **deprecated** (shorthand for
  `simp +arith +decide`); write `decreasing_by simp +arith` to stay zero-warning. A 3-deep/short-block-length recursion
  is the classic case where plain `induction` gives an IH only on the *immediate* tail, not the `t2` you need — use the
  `where` helper with its own `termination_by`.


- 2026-10-20 — **`simp` applies `or_self` (`p ∨ p ↔ p`), so `rcases` on a *deduplicated* disjunction after
  `simp` needs fewer patterns than the list length.**  `b ∈ [c0, c1, 61, 61]` simplifies to `b = c0 ∨ b = c1 ∨
  b = 61` (the duplicate `61` disjuncts merge), so `rcases hb with rfl | rfl | rfl` (3 arms), not 4.  This bites
  when a tail builder emits repeated `=` pads of the same literal; count *distinct* disjuncts after `simp`,
  not input list elements.


- 2026-10-20 — **`l ++ []` is not `rfl`-equal to `l`; in an induction step that emits `chars ++ []` vs the
  lemma's `chars`, `rw [← List.append_nil chars]` first (it rewrites `chars` to `chars ++ []`).** A total
  char-emitter `chars : B → List UInt8` leaves the `full/tail` case goal as `parse (chars)`, while the helper
  lemma is stated as `parse (chars' ++ rest) = …`; for the `rest = []` base, `simpa`/`rw` do not see the `++ []`,
  so insert `rw [← List.append_nil <chars>]` to align, then `rw [helper … []]`. (`List.append_nil : l ++ [] =
  l`; the `←` direction is `l = l ++ []`.


- 2026-10-19 — **`Nat.div_add_mod` puts the *divisor* first.** `Nat.div_add_mod m n` returns `n * (m / n) + m % n = m` — the *divisor first*.
  To get the `(m/n) * n + m%n = m` form a digit-sum identity needs, `simpa [Nat.mul_comm] using
  Nat.div_add_mod m n`.  `omega` does *not* commute it for you, and an `omega`-only digit reconstruction
  (`(v/64)*64 + ((v/8)%8)*8 + v%8 = v`) closes with just `have h1 := Nat.div_add_mod v 64; have h2 :=
  Nat.div_add_mod v 8; omega` — but **only** when the divisor-first form is in the local context; `omega`
  alone does not unfold `(v/8) % 8`.


- 2026-10-19 — **`decide` lemmas:.** the iff is `decide_eq_true_eq : (decide p = true) = p`; the one-direction
  forward is `of_decide_eq_true : decide p = true → p`; there is **no** `decide_eq_false_eq` (the mirror is
  `decide_eq_false : ¬ p → decide p = false` / `of_decide_eq_false`).  For a *left-associative* `&&` chain
  `(P && Q && R) = true`, decompose with `(Bool.and_eq_true_iff.mp hv).1 : (P && Q) = true` then
  `(Bool.and_eq_true_iff.mp that).1 : P = true` / `.2 : Q = true`, and `(Bool.and_eq_true_iff.mp hv).2 : R =
  true` — `hv.1`/`hv.2.2` on a `Bool` equality is an "invalid projection" (a `Bool` equality has no fields).
  Close a `(true && true && true) = true` residual (the `if (b : Bool)` desugars to `if b = true`) with
  `have hh : (true && true && true) = true := by decide; rw [hh]` — `simp`/`#reduce` do **not** reduce `=
  true` on its own.


- 2026-10-19 — **`by_contra` needs `Classical` (or a `[Decidable]`/`Fintype` instance).** In a
  stdlib-only, `[propext, Quot.sound]`-only library (`no mathlib`, no `Classical.choice`), `by_contra` is
  **not** available; proving `octToVal e ≤ 7 ⇒ 48 ≤ e` from `octValid e = true` must be done with `by_cases
  hle : e ≤ 55 <;> by_cases hge : 48 ≤ e` and `omega` in each branch (the invalid branches yield
  `octToVal e = 8`, contradicting `≤ 7`).  Do not reach for `by_contra`/`classical` in such a library — it
  breaks the axiom gate.


- 2026-10-19 — **A partial-`Iso`'s `law` for a fixed-`k` digit↔byte grouping needs *two* directions the
  forward-only `roundtrip` never stated: the converse bijection `valToX (xToVal e) = e` for *valid* `e`,
  and a digit-decomposition *uniqueness* lemma** (`d0·64+d1·8+d2 = b`, each `di ≤ 7`, ⇒ `di = b/…`) —
  proved with plain `omega` once the per-digit bounds are in scope (integers `di ∈ [0,7]` force
  `b % 8`, `(b / 8) % 8`, `b / 64`), but only after `omega` is given the bounds as separate `have`s; the
  nested `%`/`/` in `(b / 8) % 8 * 8 + b % 8 = b` needs `Nat.div_add_mod b 8` and `Nat.div_add_mod (b / 8) 8`
  as hypotheses — `omega` alone does not unfold `(b/8) % 8`.


- 2026-10-19 — **`UInt8.toNat_inj` is an `iff` (`a.toNat = b.toNat ↔ a = b`), not a function — `apply
  UInt8.toNat_inj` fails "function expected" — and `UInt8.ofNat_toNat` is a *closed* proposition
  (`UInt8.ofNat x.toNat = x`) that `exact UInt8.ofNat_toNat c` also rejects ("function expected … applied
  to c").**  To lift `toByte n = b` (`toByte n := UInt8.ofNat n`) to `n = b.toNat`, use
  `have hb' := congrArg UInt8.toNat hb; simpa [toByte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hb'`
  with `hlt : n < 256`; to close `toByte x.toNat = x` use `by simp [toByte]` (which folds
  `UInt8.ofNat_toNat` internally) rather than naming the theorem.


- 2026-10-18 — **Inject a Lake dependency into a Nix flake as a *local path* dependency so the
  sandboxed `lake build` never `git clone`s it: rewrite `require foo from git "…"` → `require foo from
  "./foo-src"` (path form resolves directly, no git/network) and `cp -r` the dependency source into the
  build dir first — a flake input's `.outPath` is a *read-only* store snapshot, and Lake writes its `.lake`
  into the package dir, so without the copy you hit `permission denied (error code: 13) … .lake`. The
  dependency's own `lake-manifest.json` is gitignored (`No copy is made of local dependencies`), so Lake
  builds the dep from source in place — no pre-built `.olean` needed. (`substituteInPlace` in the buildPhase
  does the `require` rewrite; the source path is relative to the requiring package's dir.)

- 2026-10-18 — **A *private* GitHub repo as a `github:` flake input is fetched *purely* by a token, never
  `--impure`.** Anonymous fetch of a private `github:owner/repo` 404s (GitHub hides private repos from the
  API/archive endpoints), while `git clone https://github.com/owner/repo` succeeds *only* via the macOS
  `osxkeychain` credential helper — that success is a misdirection, not proof the repo is public. The correct
  fix is `access-tokens = github.com=<token>` in `nix.conf` (or `nix --extra-access-tokens
  "github.com=$(gh auth token)" …`): the shorthand fetches the private repo with no `--impure` and no
  `path:` workaround. `git+https://…`/`git+ssh://…` are not the answer — the former still needs the keychain
  (impure), the latter needs an SSH key that may not exist.


- 2026-10-18 — **`omega` does NOT expand `if`/`ite` branches, and a stdlib-only project (no mathlib)
  has no `norm_num`/`nlinarith`/`ring`/`fin_cases`/`interval_cases` — so finite-alphabet bijections and
  closed-range arithmetic must be proved by `by_cases` on each range + `simp only […, ite_true,
  ite_false]` + `omega`, never by letting `omega`/`simp` reduce a nested `if` chain on its own.**
  Three concrete patterns for a `valToX`/`xToVal` bijection over a 4-range alphabet: (a) per-range
  `by_cases` with the char as a single arithmetic expression (`65 + i`, `71 + i` instead of `97 + i - 26`),
  then `simp only [h, ite_true, ite_false]` + `omega`; (b) a "never the sentinel" fact (`isPad (valToX i)
  = false`) closes with `exact decide_eq_false_iff_not.mpr (by omega)` after the same `by_cases` (the
  `Bool`/`decide` goal is a Prop-negation in disguise); (c) a final finite tail (`i = k ∨ i = k+1` from
  `¬ i ≤ k-1` and `i ≤ 63`) closes with `rcases (show i = k ∨ i = k+1 by omega) with rfl | rfl <;> decide`.
  `decide` is `[propext, Quot.sound]`-safe on closed `Decidable` goals; `native_decide` is NOT (it leaks
  `Lean.ofReduceBool`).

- 2026-10-18 — **A `ByteArray`-vs-C comparison against a semantic parser must be apples-to-apples;
  C `strptime`/`date`-style parsing is ~10 ns/op on a 23-byte record, vs ~200-400 ns for the boxed
  pure-Lean equivalent.** When someone asks "can Lean parse as fast as C", the concrete answer is a
  head-to-head: a hand-written `clang -O2` RFC 3339 parser (uint32 registers, no alloc) is ~10 ns/op,
  and no pure-Lean reshaping gets under ~20x that because the per-digit `acc*10+d` is bignum-boxed.
  The honest framing is a *ratio to the same-machine C baseline*, not an absolute MiB/s number.

- 2026-10-17 — **An `Option`-returning refinement's `bind`/`map`/`orElse` skeleton bridges via a
  "`none`-iff" derived from the `map`-equality, not by `rw` on the bare scrutinee.** Proving
  `(f d x).map toList = (g d x).map ofFn` by induction, the `seq`/`alt` cases need to know
  `f d x = none ↔ g d x = none`; derive it once as `map_none_iff (h : (f d x).map p = (g d x).map q)`
  — `constructor <;> intro hne <;> cases the other option; rw [hne, the-other-cases-lem] at h;
  simp only [Option.map] at h; cases h`. Then `cases ha : f d₁ x₁` and `rw [none_iff.mp/mpr ha]`
  to line up the `bind`/`orElse` structure (use `Option.orElse.eq_def` only via `simp only
  [Option.orElse]` — bare `rw [Option.orElse]` fails). In the `some`/`some` leaf, extract the
  pointwise equalities with `Option.some.inj h` after `simp only [Option.map] at h`, and lift the
  leaf (`ofFn_concat`, `Array.toList_append`) with `congrArg some`.

- 2026-11-07 — **When a finding claims the toolchain misbehaves, run the reproducer on data whose answer you can state independently.** A review reported a MUST-grade defect: "in this Lean build, `!(a) || !(b)` written inline in a `filter` lambda evaluates as `!(a) && !(b)`", supported by a reproducer — `[1,2,3].map (fun n => !(n == 2) || !(n == 1))` gives `[true,true,true]` but `.filter` gives `[1,2,3]`. Executed, the predicate is **true for all three elements** (`n=1`: `true||false`; `n=2`: `false||true`; `n=3`: `true||true`), so `filter` returning all three is *correct*: `map` and `filter` do not disagree. The analogy that catches this instantly is to pick data where the right answer is a strict subset — with a predicate true on only one element, `filter` returns exactly that element — and two seconds settles it. **The general rule:** a claim that a tool evaluates `X` as `Y` is a claim you can check with a literal, so check it *before* reading the analysis built on top of it. Reporters who reason from a `map`/`filter` comparison rather than from per-element values will produce this class of false positive, and it is expensive to inherit: it would have sent a session hunting a non-existent compiler bug.

- 2026-11-07 — **An attribution rule that takes "the nearest resolving name" silently discards claims; restrict the candidates to names that could *be* the subject.** Attributing a natural-language claim (a docstring's stated axiom footprint, say) to a declaration needs a rule. Taking the **last backticked token before the claim that resolves in the environment** looks principled and is wrong in one direction: a docstring reading *"provable by `funext` (left) and `congrFun` (right), both `<footprint>`"* has `congrFun` as its nearest resolving token, so the claim is filed under `congrFun` and the declaration the docstring is *attached to* is never checked. In the project where this was found, two live declarations were in exactly that state and one carried a genuinely false claim that had survived two review rounds. **What works instead:** a token is a *subject candidate* only if it resolves to a declaration of the kind that can own such a claim (here, a theorem in the package's own namespaces — nobody writes "`congrFun` is `[propext]`-only" *about* `congrFun`); then "self wins if named anywhere", and attribute away only when some other *subject-capable* name appears. **And log the count of claims read**, because the whole defect is invisible from a green build: a narrowed rule and a rule that reads nothing produce the same silence.

- 2026-11-07 — **Distinguish "the build failed" from "the check you are mutating failed".** Testing whether a name-list's entries are validated, a mutation (adding a non-qualifying name) made the build red — so the check looked load-bearing. It was not: the failure came from two *other* arms (an "unclassified name" sweep and a header count) that fire on any mistyped name whatever the list's semantics. A mutation proves the check when **the arm you are testing prints the failure**; when a different arm fires, the mutation has proved only that the build is guarded somewhere. Read the message, identify which `run_cmd` produced it, and if it is not the one under test, design a narrower mutation — in that case, one that removes every other reason for the name to be caught (a genuine theorem of the right shape, present in the other sets) so only the list's validity rule can reject it. This is the mutation-testing discipline's own failure mode, and it is the reason "I mutated it and the build went red" is not by itself evidence.

- 2026-11-07 — **Every check must print its denominator *and* its removals decomposed by cause — and both must be asserted.** Ten adversarial review rounds against one 15k-line Lean library found **zero** soundness defects and **fourteen** instances of a single class: *a check whose input has a filter that nothing audits*. The instances were a name list dropping an authorial combinator, a `getPrefix == \`Ns` filter removing 139 declarations, a `(…).length` sink letting the optimiser delete the work, an attribution rule discarding real claims, a constant-kind nobody matched, and a validity rule that existed for one list and not its twin. Each was fixed individually and the class survived, because **fixing an instance does not change the rule a new check is written against**. Two generalisations are worth carrying to any project: (a) **a check that reports a count must also report the universe that count is drawn from** — an arm printing "146 checked" is indistinguishable from one whose walk found 146 items out of 9,000 or out of 146; and (b) **a single removal total is not a decomposition.** One gate printed `skipped = 8`, and the denominator was present and consistent (`146 + 8 = 154`) — so nothing looked wrong. But the eight summed a legitimate survey paragraph together with two claims that had *no resolvable owner at all*, and the two were load-bearing. A total cannot show that a particular cause of removal is rare or absent; only a per-cause count can. **Make both numbers asserted, not logged**: a printed number rots silently, an asserted one fails the build. **And the rule must cover prose enumerations too** — the same round's own task file listed six call sites where there were eight, because the list was written from reading rather than from `grep`; a short list is a completeness claim that fails silently. The durable form of this lesson is a *precondition on adding a check*, not a trap entry: a project where "ask what removes things from your input" is advice accumulates the same defect; one where it is a merge requirement does not.

- 2026-11-07 — **To decide "is this theorem's body a projection?", inspect the *operand*, not the head constant or the arity.** A meta-level check that classified `Prop`-valued structure fields as "not a law" matched `Expr.proj`, and therefore missed every projection Lean elaborates to a *constructor application*: `hal.1` on an `And` is `And.left hal`, and `(i.law a b).1 h` is `Iff.mp`. The obvious repair — accept a spine whose head constant is in `{And.left, And.right, Iff.mp, Iff.mpr, Prod.fst, Prod.snd}` — is **wrong and dangerous**: measured, it also captures a library's central `roundtrip` theorem, whose body is `(bidir d x n s).mp (encode_rel d x he)` — the same head and the same arity as a genuine field selection. **What actually separates them: whether the head constant's *own body* peels to a bare `Expr.proj`.** Every real projection constant in a Lean library is a `proj` (`Iso.law`, `And.left`, `Subtype.property`, `Normal.fixed` all peel to `proj#0`); a proved theorem that merely *has* an `↔`/`∧` in its **result type** is not (`bidir`'s body is a `let`; `Option.ne_none_iff_exists'` is `Iff.trans`). So the working test is: peel `lam`/`mdata`, decompose the spine, and accept when the head is a *projection constant* applied, at its **first explicit declared argument** (read the telescope, `forallE`'s `BinderInfo`), to something recursively a selection from a bound/free variable. Two traps found alongside it: **`args.getLast?` agrees with the correct accessor on a clean tree** — the operand of `And.right h x y` is the *second* argument, so a last-argument rule passes every test and misclassifies any case where a later argument is constructed (this is the "rule that agrees by luck" shape); and **the same predicate written twice five lines apart under a comment saying "one definition, so they cannot drift apart"** is the classic two-copies defect — `run_cmd` blocks cannot share a `let rec`, so hoist it to a top-level `def` before extending it, or the extension lands in one direction only.


- 2026-11-15 — **Totalising a partial normaliser by defaulting to its input is the natural move, and it can be semantically wrong.** Given a quotient codomain "the fixed points of `norm : S → S`" and a normaliser that is *partial* (`S → Option S`, because some inputs denote nothing), the obvious totalisation is `normT s := (norm s).getD s` — identity on rejection. It is wrong whenever the corresponding decoder is *also* total, because then every rejected input becomes a fixed point **and** something the decoder reads, so the inverse law demands `rejected = canonical` for values that differ. Measured in a numeric codec: the fold has a by-product `decode [] = some 0` while the normaliser rejects `[]`, so `normT` made `[]` a fixed point and the inverse law demanded `[] = "0"`. The fix is to make the fallback a **canonical value the codomain actually contains**, which turns "every fixed point is a decodable element" into a lemma rather than a hidden assumption. **The reusable question:** for a fallback `f`, if `x` is a fixed point only because `norm` rejected it, is `x` still in the image of the encoder? If not, the fallback is wrong. Idempotence holds either way, so **no test of `norm`'s idempotence can see this defect** — only the inverse law does.

- 2026-12-04 — **`nlinarith` may simply not be imported, and `omega` treats `(m / k) * k` and `m` as unrelated — so a `Nat` division bound is an *existing lemma plus a commute*, not a tactic search.** A goal `m / k < k ^ n` from `m < k ^ (n+1)` failed three ways in a stdlib-only file: `nlinarith` was "unknown tactic"; `have hle := Nat.div_mul_le_self m k` then `omega` failed with a counterexample listing that showed the product and `m` as independent variables; and `Nat.div_lt_iff_lt_mul` rejected the hypothesis. The last is the instructive one — its signature is `x / k < y ↔ x < y * k` (so the rewrite must be in *that* order), and `Nat.pow_succ` produces `k ^ n * k`, i.e. `x < y * k` with `y := k ^ n` **only** if you instantiate it as `Nat.pow_succ k n`. Two argument-order traps stack here and both present as "cannot find the pattern": `Nat.pow_succ` is `(n m) ↦ n ^ (m+1) = n ^ m * n`, whereas `Nat.pow_succ'` puts the successor on the *base*. **The working shape is `rw [Nat.pow_succ k n] at hm` then `exact (Nat.div_lt_iff_lt_mul hpos).2 hm`.** General lesson: when `omega` reports that it sees two unrelated variables, the missing fact is an *equation between them*, and in `Nat` that equation is almost always a stdlib lemma — read its `#check` output rather than guessing the argument order from its name.

- 2026-12-04 — **A generalisation whose parameter must shrink in the recursive call cannot be stated at the constant you actually need.** Two shapes that look like a local convenience and are really library lemmas: "`m < b ^ k` implies the base-`b` digit list of `m` has at most `k` digits" (proved inline in a consumer probe, ~18 lines) and, in an earlier project session, a numeric round trip at a fixed radix. Writing the first at `k = 3` (the consumer's actual width) **does not induct**, because the step's hypothesis needs the bound to shrink with the quotient `m / b`; the statement must keep *both* the radix and `k` free. **The tell is a proof that needs an induction and whose statement has no variable that decreases** — that is the signal the statement is over-specialised, not that the proof is hard. And the payoff is real: the consumer's 18-line block became one citation, which is the difference between a library that states its bounds and one where every consumer re-derives them.

- 2026-12-04 — **A probe file carrying `sorry`s is not one kind of debt — classify each one before writing a task.** In a single consumer probe, two `sorry`s sat a few lines apart. One was a **missing lemma** (the digit-count bound above) and was closeable in a day. The other was a **scope fact**: the reader the probe calls is deliberately *lax* (it accepts `"010"` as 10), while the law it is proving needs a *strict* spelling, and the strict reader is a **different function**. Closing that second `sorry` would have required passing a different codec — i.e. it would have changed what the probe measures, and a "finished" probe that measures something else is worse than an open one that says why. **The rule: for each `sorry`, ask which of two things would close it — a theorem the library is missing, or a different call site.** The first is work; the second is a *finding about the API*, and turning the second into a task produces a green file that no longer tests anything. Record it at the goal, with the reason, so the next session does not "finish" it.

- 2026-12-04 — **A `show` on a structure's field does not reduce, and reaching the field through the struct's own `rfl` equation is the fix.** At `(inverse i).apply x`, `show some (unapply x) = some s` failed with "not definitionally equal", even though the composite's `apply` *is* its argument's `unapply`. A structure literal's projection is exactly what `split`/`unfold`/`show` do not penetrate — this is the same fact as "a `def`'s structure-field projection defeats `unfold`", wearing the goal-side hat. Use the equation the struct publishes (its own `rfl` equation for the composite), or restate the shape as a `have` at the reducer that *does* fire. **The worse failure mode is when `show` succeeds**: it sometimes accepts a goal you did not mean and then closes it, so a struct-law branch that "just worked" deserves a re-read of the goal it printed.

- 2026-12-04 — **A docstring or skill note that describes the *history* of a claim re-fires the claim.** Writing "this used to say `[propext, Quot.sound]`-only" inside a declaration whose footprint is asserted makes the footprint arm read the historical phrase as a live claim. The general hazard is larger than that project: **any checker that scans prose for patterns cannot tell narration from assertion**, so an explanatory sentence must describe the history *without reproducing the claim's spelling* ("used to state two different footprints two sentences apart" rather than the literal axiom list). This is worth carrying wherever prose is machine-read — the fix is never "teach the scanner about history", because the set of phrasings for "this used to say X" is unbounded and the set of phrasings for "this says X" is what the checker exists to catch.

---

## 8. Porting a spec tier between two provers: the OTHER language is not the reference

Measured 2026-12-12, porting an F\* codec spec tier into Lean.  This is about the
*boundary* between the two languages, not the proof tactics — §2/§2c assume you
are already inside Lean and know what the statement should be.

### The rule: state the shape from the contract, not from the other language

An F\* → Lean port tempts you to mirror the F\* *spellings*, because they are the
only spelled-out version in front of you.  Do not.  When a contract file pins the
names, the carriers and the law statements (a `SHARED.md`-style document), the
port's statements come from **that**, and the other language is evidence about
*how a goal was reached*, not about what the statement is.

Concrete: the pinned Lean statement

```lean
def decode {α : Type} (d : Codec α) {n : Nat} (s : Bytes n) : List (α × Suffix n)

theorem decode_spec (d : Codec α) (x : α) {n : Nat} (s : Bytes n) (r : Suffix n) :
    (x, r) ∈ decode d s ↔
      ∃ (s₀ : Bytes (n - r.remaining)), s = r.prepend s₀ ∧ Rel d x s₀
```

came from the contract, verbatim-shaped.  The F\* version has the *same
proposition* with a refined `byte_seq` and a `suffix` record instead of an index.
Copying the F\* *syntax* would have produced a Lean file with a bag of
`Seq.length` hypotheses to compensate for an index that Lean already has — work
that exists only because the port ignored its own carrier.

**The tell that you are copying spellings rather than the shape:** you are proving
`length s = n` side conditions that the Lean type should have made unnecessary.

### Enumerate what does NOT transfer, before you start

Two languages with the same word can differ in whether it is a *constructor*, a
*function* or a *notation*, and a port that does not check collides or silently
shadows.  Check each name in **both** trees before writing it:

```bash
grep -nE '^(def|theorem|abbrev|inductive|structure) +NAME\b' path/one path/two
```

Measured case: `empty` is an **inductive constructor** in both libraries
(`Codec.empty : Codec α`), so "add an `empty` combinator" is a *second spelling of
a name that already exists*, not a missing function.  A catch-up task phrased
"add `X`" is wrong whenever `X` is already a constructor — the parity gap is in
the *laws over* `X`, not in `X`'s existence.

### A green build is not a parity check

A multi-language gate (`checks.<sys>.<pkg>`) runs **each prover's own** proofs and
the formatter.  It has no notion of "the two trees must carry the same names", so
it stays green while one tree is three tasks ahead.  When the two trees are
supposed to match, the check is a **grep of the symbols that must exist in both**,
run before any claim of completion:

```bash
grep -rnE '^(def|theorem|lemma) +(decode|encode|SPEC_TIER_NAMES)\b' other/tree/
```

An empty answer is a failure.  This is the one gate that does not exist unless you
write it, and its absence is silent.

### Report the un-portable part; do not absorb it

Some differences are the *carrier* and are expected (a length index vs a refined
value; see §2c item 3 — rewriting a length inside an indexed type).  Others are
not.  If a statement cannot be reproduced above the carrier, that is a finding
about the **contract**, and the honest move is to stop and report it with the
minimal goal that fails.  Absorbing it — weakening the Lean statement to fit, then
"documenting the difference" — converts a design question into a quiet divergence,
and the divergence is exactly what the port existed to remove.

## 9. An indexed carrier costs a lemma library the unindexed side does not need

Measured 2026-12-12, the same port as §8.  This is the *mechanism* behind
"§8's carrier difference", and it is the single largest surprise in a port from
a refined-value carrier (`Seq byte` + a `length` refinement) to a length-indexed
one (`Fin n → UInt8`).

### What happens

With `abbrev Bytes (n : Nat) := Fin n → UInt8`, **every** operation that changes
the length carries a `Nat` equality inside a `cast`:

```lean
def splice {n m : Nat} (hm : m ≤ n) (s₁ : Bytes m) (s₂ : Bytes (n - m)) : Bytes n :=
  cast (congrArg Bytes (splice_add hm)) (concat s₁ s₂)
```

and a `structure Suffix (n : Nat)` with `bytes : Bytes remaining` makes its
`prepend` a `splice` whose prefix length is `n - t.remaining`, i.e. a term full
of `Nat.sub`.  The laws are then stated over `r.prepend s₀ = s` and every proof
obligation is `n - (n - t.remaining) = t.remaining`-shaped.

**The source side needed none of this.**  `Seq.append` on an unindexed sequence
is total, so its SMT sees `Seq.length s` directly and no cast ever appears.

### The rule

**Budget the lemma library, and do not mistake it for sloppiness.**  The port
needed ~800 lines of `Nat`/`Fin` facts before the first law would close:
`cast_fun_apply`, `cast_fin`, `cast_bytes_val(′|_symm)`, `concat_eq_splice`,
`splice_apply`, `sub_sub_add`, `prepend_assoc`, `bdrop_drop_eq_bytes`, …
They are arithmetic about `Fin n → UInt8` with exactly one spelling; they are
not library design, and deleting them re-breaks the law statements.  Write them
as their own section of the carrier module, with a header that says *"this is the
measured cost of the index"*, so the next reader does not try to remove them.

**The tell, differing from §8's tell:** §8's is *"you are proving `length s = n`
side conditions the type should have made unnecessary"* (that means you copied
spellings).  This one is *"you are proving `Nat.sub` identities"* — that means
the index is doing its job and the tax is due.  Both look like busywork; only the
first is a mistake.

### Two `cast` traps inside this work

- `cast` at `Bytes n` lives at the **function** level (`Fin n → UInt8`), so it
  does not reduce pointwise on its own.  You need
  `cast (congrArg (fun X => X → γ) h) f x = f (cast h.symm x)` named as a lemma,
  then `simp only [cast, Fin.cast_mk]` per index.
- `cast (congrArg Fin e) i = Fin.cast e i` is what lets a `Nat` equality discharge
  an index; for the **reverse** direction use `Fin.val_cast` and `Fin.ext`.  A
  `subst`/`cases` on the equation often fails with *"dependent elimination
  failed"*; `Fin.ext` + `omega` on the `.val` goes through.

## 10. `lake env lean FILE` reads the `.olean`; `lake build` writes it

Measured 2026-12-12, cost: ~20 minutes of confusing "unknown identifier" on
names that were plainly in the imported file.

`lake env lean Codec/X.lean` puts the package's `.olean` search path on PATH, so
`import Codec.Y` resolves — **but it does not rebuild `Codec.Y`.**  If you edited
`Y.lean` and then check `X.lean`, you are checking against the *old* `Y.olean`
and the edit appears absent:

```
error: unknown identifier 'splice'      -- but splice is in Codec.lean, line 98
```

**Rule: `lake build <Dep>` (or `lake build`) before `lake env lean <File>`**, any
time the file you changed is an *import* rather than the file you are checking.

Corollary, and the reason `lake env lean` is still the right loop: **`lake build`
applies `-DwarningAsError=true` and `lake env lean` does not.**  A file can pass
`lake env lean` and fail `lake build`.  The warnings that become errors are not
only `sorry` — they include linter warnings:

```
error: This simp argument is unused:  foo
error: `if_pos` has been deprecated: Use `ite_eq_left` instead
error: `dif_pos` has been deprecated: Use `dite_eq_left` instead
```

So: iterate with `lake env lean` for speed, but **never report green until the
`lake build` (or the nix check) has passed**, and read its output — a deprecated
`if_pos`/`dif_pos`/`if_neg` will fail the real gate while the fast loop is silent.
Prefer `split` over `if_pos`/`if_neg`, and `Fin.cast`/`Fin.ext` over `dif_pos`.

## 11. The staging trap: an untracked file is not in the nix sandbox

Measured 2026-12-12, twice in one project (`Codec/LeafProbes.lean`, and
`Data.Codec.Spec.LawProbes.fst` in F\* before it).

A nix package whose `src = ./.;` sits inside a git flake resolves through the
flake's **git filter**, so the sandbox sees the *tracked* tree plus staged files.
A newly created file that is not `git add`-ed is therefore **absent**, and the
build fails with `no such file or directory` for a file that plainly exists on
disk.  The check then "passes" against a tree that does not contain your work.

**Rule: `git add` a new module before building it.**  If a nix build says a file
you can `cat` does not exist, this is the reason — not a nix bug.

## 12. "Unconditional" is NOT a portable property — a law ports with hypotheses on one side only

Measured 2026-12-12, grading a ported law set row by row.  Section 8 says *state
the shape from the contract*, but the contract may describe the **source** tree's
property, and a port can legitimately violate it **without** violating the law.

### The case

The contract said "the six laws, **every one unconditional**".  In Lean all six
were.  In F\* one of them was not:

```lean
-- Lean: no hypothesis beyond the encoder's own result
theorem decode_encode (d : Codec α) (x : α) :
    ∀ {m : Nat} {s : Bytes m}, encode d x = some ⟨m, s⟩ →
      ∀ {q : Nat} (r : Bytes q),
        (x, Suffix.drop m (concat s r)) ∈ decode d (concat s r)
```
```fstar
(* F*: two extra conjuncts *)
let decode_encode (#a: Type) (d: codec a) (x: a) (#m: nat) (s: byte_seq) (r: suffix m)
  : Lemma
  (requires encode d x = Some s /\ Seq.length s = suffix_consumed r /\
            m = Seq.length (Seq.append s r.bytes))
  (ensures memP (x, r) (decode d (Seq.append s r.bytes)))
```

**Why.**  The remainder is `Bytes q` in Lean and a `suffix m` **position** in F\*.
A position must know how many bytes it consumed, so the *length of the encoded
prefix* becomes a hypothesis — `byte_seq` has no index to read it from.  `Bytes m`
already carries it.  The consequent is the same sentence; only the hypotheses
appear.

### The rule

**Before repeating "unconditional" as a parity claim, open both statements.**  A
missing hypothesis on one side is not automatically a weakening — check which
carrier fact replaced it.  Two grades are both wrong here:

- `SAME` — the statements are not literally the same;
- `FAR` — the difference is the carrier, which is the one kind of difference a
  carrier-aware contract permits.

The right grade is `CLOSE` citing the carrier row.  **The tell:** the extra
hypotheses are all `Nat`/length equations about the *input the value was encoded
to*.  A carrier tax looks like that; a real weakening looks like a hypothesis
about the **description** (`Functional`, `Unambiguous`, `Deterministic`) — which is
what "unconditional" was actually protecting.  Re-read the word that way:
*no hypothesis about the description*, and the port is fine.

### And grade only what exists

The same exercise surfaced a law `ABSENT` from **both** trees (it belonged to a
runtime tier neither had ported).  A row that is absent on both sides still needs
a grade and a citation — `ABSENT` with the scope section that excludes it — and
if no section excludes it, **the table's gate is unreachable and that is the
finding**.  Do not grade it `SAME` because "nobody is worse off"; the table
exists to record exactly this.

## 13. Mutation-testing a probe: the mutation may force you onto the silent path

Measured 2026-12-12, on a golden test that asserted "`alt` emits no tag byte".

You want to know a probe *binds* — that a mutation of the definition turns it
RED.  So you mutate the definition and re-check the probe.  **The trap is that
the mutation usually breaks the mutated file's own proofs**, so the ordinary
`lake build` refuses to produce a `.olean` for it:

```
error: Codec/Encode.lean:134:22: This simp argument is unused: hp
error: build failed
```

The tempting next step is `lake env lean Codec/Probe.lean` — which *succeeds*,
and is **green** — because per §10 it read the **old** `.olean`.  The mutation
was never linked.  Reported naively, this says "the probe does not bind", which
is the opposite of the truth.

**Rule: in a mutation test, make the mutated definition build, then confirm the
`.olean` is fresh before reading the probe.**

```
lake build Codec.Encode          # or `rm -f .lake/build/lib/lean/Codec/Encode.olean` first
ls -la .lake/build/lib/lean/Codec/Encode.olean     # mtime must be from this run
lake env lean Codec/Probe.lean
```

Making the definition build is easy and honest **when the proofs are the thing
you are not testing**: cut the law-proof section out of the *copy* (never the
repo), so the mutant is just the definition.  It is a negative control, not a
commit.

**The cheap instrument: a timestamp check.** `ls -la … .olean` costs nothing and
distinguishes "probe does not bind" from "probe bound the old code", which are
opposite conclusions from identical output.

### Two more things this measurement produced

**Per-witness isolation, because a file stops at the first error.**  A module
with six probes reports **one** failure.  If you conclude "all six bind" from
that, you are wrong about five — you have not run them.  F\* stops at the first
error; Lean reports all its own.  Emit each probe into its **own module**
(header + one lemma, `module` name matched to the filename, else `Error 141`)
and check them in a loop.

**The mid-result is the finding.**  Mutating **one branch** of `alt` gave:

| mutation | left-arm probes | right-arm probes |
|---|---|---|
| *(shipped)* | GREEN | GREEN |
| left branch tagged only | RED | **GREEN** |
| both branches tagged | RED | RED |

The right-arm probes are green under a left-branch-only tag because that path
is never taken.  So the right-arm group looked *redundant* under the first
mutation and is in fact the only thing that catches a tag on the fall-through
branch.  **A one-sided mutation does not measure coverage; it measures coverage
of one side.**  State which mutation each group is sensitive to, and do not
delete the "equivalent" group until you have run the mutation that separates
them.

## 14. The axiom gate's module list is the gate: an unlisted module is unchecked, and it still prints OK

**The setup.**  `Codec/NoEscape.lean` walks the environment and reports any
declaration from "our" modules whose axiom set escapes `allowedAxioms`.  The
module set was a **hand-written list**:

```lean
def ourModules : Array Name := #[`Codec.Iso, `Codec.Codec, …]
```

**The failure, measured.**  A new module `Codec/BenchOps.lean` was added,
imported by `Codec.lean`, and proved three theorems with `native_decide`.  The
gate printed `NOESCAPE-OK`.  It was not lying about what it checked — it simply
never looked: `Codec.BenchOps` was not in `ourModules`, and
`Codec.Combinators` (added earlier, with five proved laws) was missing too.

```
lake env lean Codec/NoEscape.lean   ->  NOESCAPE-OK        (before)
# after adding `Codec.BenchOps` and `Codec.Combinators` to ourModules:
lake env lean Codec/NoEscape.lean   ->  NoEscape: the following declarations rest on an axiom:
  Codec.Ops.roundSum_satAccept depends on axiom …native_decide.ax_1_1
  …
```

**The rule.**  A gate whose coverage is a hand-maintained list must be *tested
by planting*: put `axiom sneaky : 1 = 2` (or a `native_decide` proof) in a
**new** module, confirm the gate fails, then remove it.  If the gate is green,
that proves nothing about a module nobody listed.

**And the fix is not "allow `native_decide`".**  It was replaced by
`simp`/`decide` in every case.  Two recipes that did the work:

- `native_decide` on a concrete arithmetic statement → `simp [def, def, …]`
  from the definitions, closing by computation in the kernel.
- a `foldl` over a list of **enumerated constructors** resisted both `simp`
  and `decide`; `simp (config := { decide := true })` discharges it, because the
  guard is `BEq`-shaped (`if op == Op.satAccept then …`) and the default `simp`
  leaves those standing.

## 15. `decide` fails on a goal whose `Decidable` instance is an unreduced `BEq`; `simp (config := { decide := true })` is the tool

Reproduced shape:

```lean
def digestOf (a : Array UInt8) : Nat := … (if op == Op.satAccept then i else 0) …
example : digestOf fillBuf = 13620 := by
  unfold digestOf; simp only […]; decide      -- ✗ "failed to reduce"
```

`decide` must produce `Decidable` for the **whole** goal; an `if … == … then`
inside it is not reduced on the way.  The linter is also load-bearing here:
under `-DwarningAsError=true` an unused `simp` argument is an error, so the
argument list must be trimmed to exactly what fires (the linter names them).

## 16. A hand-written list check must also report what it does NOT cover

Related to §14, and the general form of the lesson: a parity or coverage
checker that reports "N rows, all present" without printing its **denominator**
cannot be distinguished from one that is not looking.  The fix that made the
checker trustworthy was to print

```
247 declarations in Lean, 209 in F*, 129 names covered by 63 rows
Lean covered 58, exempt 106, REQUIRED 0, test/probe/bench 73, not-API 10
ABSENT ROWS (1) -- declared gaps, and NOT parity: row 6
```

and to fail on an unrowed name in an API module **and** on a dead exemption
(an exemption naming a declaration no tree has — "an exemption for an absent
name excuses nothing and hides the next drift").  A green run that cannot say
what it did not check is worse than a red one.

---

## 17. A stale `.olean` makes a mutation test lie, and a *fresh* one is a timestamp check

Measured the same day as §13/§14, and it is the sequel they describe.  You
mutate a definition to prove a probe binds, the mutated file's own proofs stop
closing, `lake build` refuses it — and the probe still runs **green**, because
`lake env lean Probe.lean` read the *previous* `.olean`.  So a "probe does not
bind" conclusion can be exactly backwards.

**The instrument is a timestamp, not a guess.**  `ls -la .lake/build/lib/lean/…
/X.olean` after the build; the mtime must be from this run.  Two rules:

- If you are mutating to test a probe, **make the mutant build** — cut the
  law-proof section out of a *scratch copy* (never the repo) so the definition
  alone compiles, and then read the probe.
- A module that reports one error stops there: **per-row isolation**.  Emit each
  probe into its own module (header + one lemma, module name matched to the file)
  and check them in a loop — a single failure says nothing about the others.

**The one-sided mid-result is the finding:** mutating one branch of a
two-branch definition made the left-branch probes RED and the right-branch ones
GREEN (they never take that path).  So a one-sided mutation measures one side;
state which mutation each group is sensitive to, and do not delete the
"redundant" group until you have run the mutation that separates them.

## 18. A `let`-bound identity at a literal is not a `decide`-goal — reduce it or restate it

Two shapes that read as "obvious", both measured:

- **`decide` does not close `f = g` on functions**, however concrete.  No
  `Decidable` instance enumerates a `Fin n → α`.  Close the *values* (a
  `Nat`/`Option`/`List` equality) and lift with the roundtrip lemma, or
  `funext` + `Fin.cases` per index.
- **`#eval` of a `Sigma`/indexed type with no `Repr` aborts** with a *codegen*
  message (`compiler IR check failed … unknown join point`), which reads as a
  compiler bug and is a missing instance.  Project to the payload
  (`.map (fun p => p.1)`) or add `deriving Repr`.

## 19. Two provers, one proposition: the cross-language check is a *value* table, not a name grep

A name-presence checker (grep each tree for the same identifiers) stays green
while two implementations **compute different answers** — the two are different
objects, and the checker's own output should say so.  Measured in a two-prover
project: `decode`/`encode` agreed in both trees on every tested input, but
**no check compared the values**; the agreement held by clause-for-clause
coincidence (an `if` guard present at leaves of one tree and absent at composite
nodes of the other), so nothing would have failed if an edit broke it.

**The shape that makes it a property rather than a hope:**

- One **shared instance list** and one **golden table**, compiled against in
  both trees, each row a **proved theorem** (`decide` / `assert_norm`), never a
  `#eval` printout compared by eye.
- **Failure rows are mandatory.**  A table of successes cannot distinguish
  "agrees" from "agrees on the easy half" — the same reason §15 exists.
- **State the domain of the proposition, including its boundary.**  For a
  cursor-indexed decoder that means the cursor *past the end of the input*: the
  case where the two agree only by accident is precisely the one to put in the
  row.
- **Mutate the decoder, not the row**, and read which rows go red — per row,
  because a module reports one failure and certifies nothing about the others
  (§17).
- **Make it package-generic.**  A mechanism written inside one package is not
  inherited by the next; the package supplies a golden file, the driver is
  stock, and a package with no table **fails** rather than going unchecked.
  Print the denominator (rows read, proved, graded `N/A` and why) because a green
  run that cannot say what it did not check is worse than a red one (§16).

## 20. Cross-language value tables (conformance): `decide` on projections, per-row mutation, and the cursor you must state

Measured 2026-12-14 (a two-tree codec conformance table; the F* twin is the F*
skill's fstar-build §25).

- **`decide` works on *projections*, not on the indexed carrier.**  `decode d s`
  returns `List (α × Suffix n)` and `Suffix`/`Bytes` have no reducing
  `DecidableEq`; define
  `decodeProj d s := (decode d s).map fun p => (p.1, p.2.consumed)` and
  `encodeProj d x := match encode d x with | some ⟨n, bs⟩ => some ((List.finRange n).map bs) | none => none`,
  then every row is `decodeProj … = <literal> := by decide`.  For a plain
  `Option (α × Nat)` result (`decodeOne`) `decide` works directly — no projection.
- **The cursor domain is part of the row, and `|bytes|−1` for an empty input is
  `−1`** — state it `N/A` (not a `Nat`), never silently drop it.  For a 1-byte
  input `|bytes|−1 = 0` coincides with cursor 0: say so in the table.
- **A per-row mutation needs a *definition-only* build of the mutated module.**
  Mutating `decode`/`decodeOne` breaks the module's own `decode_spec`/`decodeOne_mem`,
  so `lake build` refuses the `.olean` and the probe silently reads the old one
  (the §13/§17 trap).  Cut the *scratch copy* to the definition (no theorems),
  `lake build` it, then check each row in its **own** module (importing the
  definition modules, re-stating only that row) and read the output per row.
  Measured: a byte leaf's past-the-end answer changed to `some (0, i)` → 35 RED
  / 32 GREEN, the same 35 rows in both trees; the cursor-0 row stays green.
- **A round-trip row is one theorem** (e.g. `row20_forward` / `row21_backward`
  asserting both `encode` and `decode`), not a `_decode`/`_encode` pair — a
  golden-file driver must accept it (and a row's literal is found in the
  statement after normalising `uy`/`(n : T)` annotations).
- **The stock driver prints its denominator** (`23 rows read; Lean 23/23`) and a
  package with its golden file deleted must FAIL (`--self-test` → exit 1).
  A driver that reads rows by `splitOn`/regex returns `[]` on a non-match and
  passes green — make the missing row a failure, not a skip (§16).

## 21. Lean `decodeOne` already IS the F* `decode_one` (same option (a × nat) answer)

Measured 2026-12-14 (the F* runtime tier `Data.Codec.Spec.Runtime.decode_one` is
Lean's `decodeOne` clause for clause: `match d with | .iso … | .seq … | .alt …
| .empty | .pure x | .byte | .satisfy p`, `option (a & nat)` in F* /
`Option (α × Nat)` in Lean).  No new Lean API was added for the F* C-tier
`ans a` record: `ans` is the *C* spelling of the same answer (`ok : bool`,
`value : option a`, `next : U32.t`), and the correspondence is the iff
`some (x, c) ↔ ok = true ∧ value = Some x ∧ next = c`; `none ↔ ok = false`.

So when the F* Pulse tier adds a composite entry point (e.g. `decode_iso_p`,
the `iso` node over a byte leaf — 2026-12-14), the Lean counterpart already
exists: `decodeOne (.iso j d) a i` = `(decodeOne d a i).bind fun (x, c) =>
(j.apply x).map fun y => (y, c)`; the pairing probe (Lean `decide` theorem +
C harness on the extracted `fn`) is what extends, and `#print axioms
decodeOne_mem` is already `[propext, Quot.sound]`.

## 22. A flat, extractable arena for a polymorphic description: the **bytes carrier**, and why the indexed GADT does not extract (measured 2026-12-15)

The problem: a spec description is polymorphic in its value type
(`Seq : desc a -> desc b -> desc (a & b)`).  A flat, monomorphic node array
answering `UInt8` cannot represent it (`desc (UInt8 × UInt8)` ≠ `desc UInt8`),
so a soundness law stated on the flat arena would have to be restated per
concrete shape (`ans2`/`ans1`).  Two alternatives were measured:

- **Typed/indexed arena** — a GADT `desc : Type -> Type` with
  `ASeq : desc a -> desc b -> desc (a & b)`, or a flat `cell = C2 : a : Type ->
  icodec a -> cell` with an index-recovery `cell_a : cell -> Type`.  This gives
  the general law in one line (`decode_one_mem` at the projection) and closes
  all seven constructors — **but it does not extract to C**: a GADT constructor
  that stores a `Type` is an existential package (`Error 368`), and the `nat`
  child index is `Prims.int` (`Error 368`).  Spec tier only.
- **Bytes carrier** — the arena answers a fixed carrier `seq U8.t` (the decoded
  value's bytes); `Seq` appends the two carriers; the description is **derived
  from the arena** (a `Type`-valued ghost `{ gd : Type; g : desc gd }`), and the
  ONE law is `decode_arena … = Some (c, ci) ==> ∃ x. rel (arena_desc).g x c`.
  Flat node array with `UInt8`/`UInt32` fields and function fields (the `iso`
  node's `apply`), so it **extracts**; one induction over the node index.
  `Iso` returns the child's own bytes (guarded `length c = 1`); `Alt` needs the
  two arms' descriptors equal (`dl == dr`) — an encoding-side image fact does
  not supply that (it is a different condition).
- **Termination measure** on a flat node array: children are numbered
  *strictly greater* than their parent (pre-order), so `length nodes - kk`
  decreases on the recursive calls; a cycle is outside the semantics' domain.
- **Non-vacuity is a mutation of the semantics**: change the `Byte` clause's
  next cursor `i+1 -> i+2` and the law goes RED; that is the test that the law
  constrains the runtime and is not trivially true.
- **The driver cannot recurse** (`fn` not in scope in its own body; a
  self-recursive struct does not extract `Error 368`): the recursion lives in a
  `Tot` **ghost semantics** (a continuation stack, `Alt` saving/restoring the
  stack, `Iso` a frame) with a **tie** `dec_st == decode_arena`; the `fn` loop
  invariant is that equation at the current state.  The alt/iso tie clauses need
  their own frame lemmas (the machine walks the child *with* the frame on the
  stack, and the ghost semantics' alt/iso clauses are not recursions).
- **Two Pulse/`SizeT` faults, measured** (F* side, but the lesson is portable):
  `uint32_to_sizet x` needs `fits x` (a ghost `Seq.length` has no fits — get it
  from `A.pts_to_len a` *outside* the loop), and adding a length conjunct to a
  loop invariant can make a ghost `list nat` witness `Error 228` — use the
  `with` witness directly instead of `Ghost.reveal`.

## 23. A tie lemma that fails 4× is a false STATEMENT — and the runtime Alt/Iso shape is a uniform entry record (measured 2026-12-15/16, F* side; portable)

- **After the 2nd `Error 19` on the same statement, stop proving it and check
  the statement.**  A frame-carrying runtime machine (`FAlt`/`FIso` frames on a
  ghost stack) tied to the ghost semantics failed 4×: the statement is FALSE
  with a frame on the stack (the ghost semantics' Alt recurses on an empty
  stack).  The tie that holds is to the *decoder's* answer (`decode_arena`),
  not to the stack semantics — and the chain `decode ⇐ arena_ok ⇒
  decode_arena ⇐ dec_st_root ⇒ dec_st` makes the composite law a 3-line
  composition.
- **The runtime shape for Alt/Iso** is one uniform 3-word stack entry
  `{fk; fa; fi}` (plain scalars): seq → decode `fa` at the answer; alt → on
  FAILURE backtrack to `fa` at the saved cursor `fi`; iso → POST-CHECK
  `answer = fi + 1 && apply s[fi] <> None`.  No frame kinds, no ghost frame.
- **The genuine-bytes lemma** (`decode_arena … == Some (c, ci) ⟹ i ≤ ci ≤ |s| ∧
  c == Seq.slice s i ci`) closes by splitting cursor/slice halves, stating
  per-tag answers as EQUATIONS (not `match` premises), and proving
  `slice s i j ++ slice s j l == slice s i l` by extensionality.  It unblocks
  the iso arm: the spec iso clause succeeds only if `length c = 1`.
- **A worker's "CLOSED" is a claim** — check its `ensures` is the tie, not
  `pure True`.  And **put `timeout 300` on every prover run**: an unguarded
  Z3 query ran 90 min and ate the machine.

## 24. A benchmark whose arms disagree: check WHAT each arm PRINTS before blaming the compiler (measured 2026-12-16)

Three defects made a Lean-vs-C bench's sinks disagree, and none was a Lean
compiler bug:

- **The arm printed the running sink, not the round's digest.**  An
  accumulator printed *after* `sinkAdd` is the CUMULATIVE total — after the
  first row it is the SUM of all rows so far (row2 read `61 000 000 + 61 700 000
  = 122 700 000`; ÷ repeats = 2454, the recorded "1313" was the same bug).  Print
  the round's own delta (`d`), not the running `sink`; and do NOT conclude the
  Lean compiler miscompiled until you have compared the *printed* quantity with
  a native call of the generated object.
- **`none` is lossy — a `satisfy` row's refusal still carries the byte.**  The
  F* Pulse struct sets `value = b[i]` on BOTH arms; Lean's `Option` answer
  (`none` on refusal) drops it.  The fold must re-read `a[i]` on the `none`
  path of the *satisfy* rows only (`foldSat`); `pure`/`empty` refusal keeps `i`.
  When you add it, re-derive every closed-form theorem (`simp`/`decide`, never
  `native_decide`): the old values were the dropped-byte values.
- **The hand-written C baseline lacked a term the F* reference has** (the
  accept row's `+ i`).  Compare the two baselines (`fstar/bench/*.c` vs
  `lean/bench/bench-ref.c`) before declaring the Lean arm wrong; port the term
  from the reference.
- **The C `one_round` warms up with `op(0u)` before `sink0 = g_sink`** — the
  warm-up is NOT in the printed digest but IS in the final `sink=`.  Mirror it
  in the Lean arm (`sinkAdd seed (benchOp op a 0)`) or the `sink=` comparison
  is off by the warm-up sum (525 = five ops on this buffer).
- **Use a native tester against the generated object** to settle "compiled vs
  interpreted": `cc -O1 -o tester tester.c <objects> -e tester_main` calling the
  exported `lp_…` symbol (the Lean `#eval` runs the interpreter and can agree
  with the source while the binary differs — and vice versa).
- Lean-side build note: `lake build` only links with the nix clang wrapper on
  PATH (bare `/usr/bin/cc` fails `ld: library 'c++' not found`); the Lean
  binary is in the flake's lean4 store path.

## 25. When a proof stalls, check the OBSTACLE is a missing invariant, not a tactic (measured 2026-12-17; F* side, portable)

A `while` loop's invariant after a branch failed to re-establish one conjunct
(`U32.v sp - U32.v pn <= U32.v rcv`, the descent case).  Four things were
learned and they are language-independent:

- **The failing conjunct names what the invariant lacks.**  `ent_ok_r` gives
  `fa < length nodes` (the frame is a valid node), NOT `fa > position` (the
  child precedes the parent in the array).  The fix is a STRONGER stack
  invariant (`ent_pos`: frame at array index `j` has `fa > j` for non-ISO
  frames), not a different tactic.  Check whether the needed fact is derivable
  from the conjuncts you have; if not, add it to the invariant.
- **A "position" predicate over a top-at-head list is the wrong shape.**  Push
  shifts list positions by one; the index into the array is stable and is what
  the pre-order wf property talks about.  State the invariant over the array
  index, not the list position.
- **A ghost reference used by a termination measure is an invariant witness.**
  Updating it at ONE site (push) and not at another (descent) breaks a LATER
  branch's assert, not the site itself.  Every site that changes the measured
  quantity must write the ghost consistently.
- **An extra invariant conjunct can push a recursive `let rec` lemma out of
  SMT's reach** (auto-application to `assert (pure (…))` stops; an explicit
  call is rejected as effectful / wrong-shape).  Put the lemma's conclusion in
  the invariant instead of relying on the lemma firing.
- **A bool-ref `if !x` gives no branch fact** in the SMT context (a named
  `let v = !x; if not v` does).  Language-specific, but the general shape —
  "a branch condition may not reach the solver as a fact" — is worth checking.
- 2026-12-17 — **Pairing rows between two provers' runtimes need a `decide` theorem on the *value*, and an all-refusing partial isomorphism is a legal value that exercises backtracking.**  Measured adding rows for an all-constructors flat-arena driver (the `fn` side) against a Lean decoder over a typed inductive description.  Three shapes: (a) a partial isomorphism whose forward and backward maps both return `none` is a legal `Iso` — its law is vacuous (`intro a b; constructor <;> (intro h; exact (by nomatch h))`), not `⟨fun h => by cases h, …⟩` (an `Iff` has two fields; `cases` on an equality with a constructor on one side is not an inductive application) — and `alt` then *backtracks* to the right arm at the golden value; (b) an identity partial isomorphism (`apply := some`) gives the "iso succeeds" row, paired with a `seq` node in the lead; (c) `alt` in a typed `Codec` requires both arms the same type — a pair-valued arm and a byte-valued arm do not unify, so the arena row must pick arms of equal type to have a Lean counterpart.  The theorem name spells the shape; the harness asserts the same literal (`ok`/`next` only when the carriers differ).  **Naming:** a task word or a numeric suffix in a module or entry-point name is not a name — modules are named for their tier and their subject.

## 26. Lean layout: `lean_lib … srcDir := "…"` works, and Lean does NOT namespace declarations by module path (measured 2026-12-17)

The owner asked whether Lean can separate `src/` and `test/` like F\\*'s packages
did.  **Measured with Lean 4.36.0 / Lake 5.0.0:**

- **`lean_lib X where srcDir := "test"` builds** (`Build completed successfully`).
  `src/Codec/Decode.lean` builds as module `Codec.Decode`; `test/Test/Golden.lean`
  builds as `Test.Golden`.  A second `lean_lib` (`CodecTest where srcDir := "test"
  roots := #[`Test.Golden]`) compiles once it has a **root** module of that name.
- **`srcDirs := #[…]` (plural) is NOT a field** — `unknown 'LeanLibConfig' field
  'srcDirs'`.  The field is singular `srcDir`.
- **A `lean_lib` without `roots :=` wants a root module named after the lib**
  (`CodecTest` → `test/CodecTests.lean`, error `no such file or directory`) —
  give `roots := #[`Test.Golden]` (a dotted root works) or name the file after
  the lib.
- **Lean does NOT namespace a module's declarations by the module path.**
  `src/Codec.lean` (`def hello`) gives `hello : Nat` from `import Codec` —
  `Codec.hello` is `unknown identifier`.  Namespaces come from `namespace …`
  blocks (the tree has `namespace Codec` in `Combinators`/`Repeat`, `namespace
  Iso`, `namespace Suffix`); the file path is only the import path.
- **A second `lean_lib` is not in `default_target`** — `lake build` builds the
  default lib only; build the test lib with `lake build CodecTest`.  An
  executables-only module (`bench/Main.lean`, `lean_exe bench`) likewise needs
  `lake build bench`, the exe is not in `default_target` — **so a broken import
  in a bench module is not caught by `lake build`**.
- **The owner's direction is FLAT** (`CODE_GUIDELINES.md`): no `src/`, no `test/`
  — the module name is the location: `Codec/Decode.lean`, `Codec/Test/Golden.lean`.
  `lean_lib Codec` (no `srcDir`) is the whole library — as the tree already is.

## 27. Splitting / renaming a Lean library module tree: the measured facts (2026-12-17)

- **`lake build` builds only modules reachable from the library root** (`Codec.lean`
  imports).  When the aggregator stops importing the test modules, `lake build`
  no longer builds `Codec.Test.*` (the oleans stay stale) — a broken test module
  then reports **no error**.  Build them explicitly (`lake build Codec.Test.Golden
  …`) or keep the test modules reachable; the nix `lake build` gate does NOT cover
  them.
- **`lake env lean F.lean` uses the dependency `.olean`s, not their sources**:
  after editing `Codec/Test/Types.lean`, `lake env lean Codec/Test/Integration.lean`
  still checked against the stale olean and did not notice the renamed lemma;
  `lake build Codec.Test.Integration` (which rebuilds deps) DID fail with
  `Unknown identifier`.  Use `lake build`.
- **A `theorem`'s name is in the namespace of the module's `namespace` block, not
  the module path** — a declaration moved into `Codec/Test/Golden.lean` (which is
  inside `namespace Codec.Test.Golden`) becomes `Codec.Test.Golden.decodeOne`,
  not `Codec.decodeOne`.  Call sites that used the old unqualified name need
  `open Codec.Test.Golden` (or qualification).
- **`open M` of a module with many test names pulls them all into scope** — fine
  if there are no collisions; check the names you `open`.
- **A structure with a `Prop` field** (`fixed : norm raw = raw`): `congr 1` after
  `unfold fill` closes `fill nz s = ⟨s, hfix⟩` (proof irrelevance), while
  `rw [hfix]` fails with "motive is not type correct"; `cases hfix` fails with
  "dependent elimination failed".  `unfold fill; congr` is the one-liner.
- **A structure-field name defined with `if/where` in a record is not a
  top-level declaration** for a text scanner; a `theorem` inside a namespace is
  scanned under its bare name but its dotted spelling is `Namespace.bare`.
- **An `inductive` constructor line whose doc comment is `| /-- … -/ name …`**
  reads, after a block-comment-stripping scanner, as `|` alone on one line and
  the name on the next — a scanner must carry the pending bar (or the
  constructors go undetected).
- **`lean_lib Codec` builds the whole `Codec/*` tree** (including `Codec/Test/*`);
  a separate `lean_exe bench` is not in `default_target` — `lake build bench`
  explicitly (same as the F* skill notes).
- **The module docstring is part of the deliverable**: after a module move the
  header must say what the module now holds (a header that says "the golden
  tables" while the module also holds the one-answer decoder is a stale claim a
  reader will trust).

## 28. Moving two `theorem`s between Lean modules (measured 2026-12-18)

- **Move the whole section, doc block included.**  A `theorem` moved from
  `Codec/Lemmas/Decode.lean` to `Codec/Test/Golden.lean` keeps working only if
  its own imports are present in the destination (`Codec.Test.Golden` already
  `import`s `Codec.Decode` etc.) and the destination is inside the right
  `namespace` block (`Codec.Test.Golden`).  `lake build` passes; the moved
  names are then `Codec.Test.Golden.<name>`, not `Codec.Lemmas.Decode.<name>`
  (see §27: namespaces are not module paths).
- **`#check @name` in `Codec/Test/Integration.lean` still resolves after the
  move** if Integration already imports the destination (`Codec.Test.Golden`)
  — but the `#check` sits in the wrong "Lemmas.Decode" block.  `lake build`
  does NOT tell you; grep for the name in both trees is the check.
- **The F* twin of the same move**: F*'s `decode_suffix_pointwise` is in
  `Codec.Test.Golden.fst` already — the parity rule is "the same name in the
  same module path in BOTH trees".  After moving a Lean lemma, compare with
  `grep -n '<name>' codec/fstar/*.fst codec/lean/Codec/*/*.lean`.
- **A module header is a claim the reader trusts**: a moved-out section leaves
  the header saying "`decodeOne_mem` (`sound_committed`) lives here" — fix the
  header in the same commit (the F* skill's §156 proof-side corollary is the
  same lesson).

## 29. "Dead" in a Lean tree is not dead if it is a graded dictionary row, and
dedupe via qualified citation (measured 2026-12-18)

- **A theorem with ONE occurrence in the tree can still be a DICTIONARY row.**
  `Codec/Types.lean`'s `unapply_eq_some_of_apply`, `apply_eq_some_of_unapply`,
  `law_iff` and `Codec/Normal.lean`'s `fill_raw`, `fill_fixed`, `fill_inj`,
  `decodeNormal_encode` have exactly one hit (their own declaration) and are
  not in `Integration.lean`'s `#check`s — the audit called them dead.  Grep the
  dictionary first: `fill_raw`/`fill_fixed`/`fill_inj`/`decodeNormal_encode`
  are **graded §4b rows** (`SAME`/`CLOSE`), and the three `Iso` helpers are
  **§5a exemption rows**.  Deleting a graded row's Lean side is a parity
  defect (no delete one side only); the coherent options are "delete BOTH
  trees' copies" or "keep".  When the F* counterpart has the same shape
  (`Codec.Normal.fst` has all four), the decision is the owner's — keep and
  record "kept: why" in the task box; do not delete.
- **Dedupe test fixtures with a QUALIFIED citation, not `open`.**  Two F*
  modules declared identical `b0 = 1uy`, `s1 = Seq.create 1 b0`, `refuse = fun _
  -> false`.  Dedupe by deleting one copy and citing the other module
  **qualified** (`Codec.Test.Types.b0`) in the lemmas.  Do NOT `open` the
  other module: a golden-test module deliberately opens only library modules,
  so that accumulated witness facts do not let SMT prove the golden fact for
  the wrong reason (the module header states this design).  A qualified
  reference gives the value without pushing the other module's facts into the
  context.
- **A `codec/lean` doc comment is not a build input, but a wrong one is a
  claim the reader trusts** — fix stale headers (`untagged on the wire` ->
  `emits no tag byte`) in the same commit as the code they describe.

### Checking a README's self-claims

When a README quotes `grep`/`sed` line numbers, run every one of them (they
rot on any edit): `grep -n '| Iso :' codec/fstar/Codec.Types.fst` returns the
current line, `sed -n '53,68p' Codec/Types.lean` must still start at
`inductive Codec`, and a law table's `File:line` must be the `def`/`theorem`
line, not a guess.  `Codec.Types.fst:304` moved to `:273` after a deletion
shifted the file.

## 30. Renaming a family and the Integration guard: `lake build` does not
elaborate `Codec.Test.*`, and a namespace hides a moved name (measured 2026-12-18)

- **`lake build` builds only what the library root (`Codec.lean`) imports.**  The
  test modules are not in that graph: a green `lake build` leaves
  `Codec.Test.Integration` **never elaborated** after a move — measured, `lake
  build Codec.Test.Integration` failed `Unknown identifier suffix_consumed_lt`
  / `decode_suffix_pointwise` since the B5 move, while `lake build` was green.
  **Always add `lake build Codec.Test.Integration` (and `lake build bench`) to
  the gate** after touching a test module.
- **A second `namespace N` block opened after `end N` re-names everything in it.**
  `Codec/Test/Golden.lean` had `namespace Codec.Test.Golden … end` twice; the
  names in the second block were `Codec.Test.Golden.<name>`, and a `#check @name`
  at the root of `Integration` (which does not `open` the namespace) does not
  resolve them.  Fix: close the extra namespace **before** the declarations
  that must stay at the module root, and `#check @Codec.Test.Golden.<name>`
  for the ones that remain inside it.  `lake build` alone will not tell you.
- **A family rename in Lean is a word-boundary regex over every `*.lean` plus
  `bench/Main.lean`, `bench/run.sh`, `bench/BENCH-LEAN.md`, `Integration.lean`,
  and the F\* twin.**  Sort pairs longest-first (`decodeOne_mem` before
  `decodeOne`), and remember `bench/run.sh` greps the assembly for the
  **mangled Lean name** of the symbol (`_lp_codec_decodeOne___redArg`) — that
  string is derived from the Lean name, so rename it too and keep the
  `run.sh` assertion (`decode_at body: … byte load(s)`).
- **`Codec.Test.*` is not API to `check-parity.py`** (`PROBE_PREFIX =
  "Codec.Test."`): renames there need no DICTIONARY row — but the `#check`s in
  `Integration.lean` still must compile, and a renamed `def` that another test
  module calls by `open` is resolved by the **last `open`** (the `b0` fixture
  word in both `Codec.Test.Types` and `Codec.Test.Alt` needed an allowlist row
  in the parity checker's module-path check, printed with its count).
- **`lake build` and `lake build bench`**: the `lean_exe bench` is not in the
  default target; the `Codec.Test.Bench` module is a `Codec.Test.*` module
  (not API).  A rename inside it (`decodeOne` → `decode_at`) must be repeated in
  `bench/Main.lean` (`open Codec.Ops` brings `Codec.Ops.benchOp` in, but the
  doc-comment mentions `Codec.decodeOne` — prose only, no compile effect).

## 31. One word for each thing: the name-parity gate is two-directional, and widening it is not parity (measured 2026-12-18)

- **A gate that was widened to pass is not parity.**  `check-names.py` compared
  only `n`, `n[0].upper()+n[1:]`, `n.lower()`.  A change made it read
  `DICTIONARY.md` (a §5a exemption row, a graded-row pairing) and normalise
  snake/camel — the count dropped to zero and the commit was **reverted**: it
  closed the gate, not the defect.  The honest counts are 298 F* API names with
  no Lean same-word twin (199 C tier, legit; **99 outside**) and **82
  Lean-only** names; after the namespace/camel convention the residue is
  **75 F*-only and 82 Lean-only**.
- **A Lean declaration's name is its namespace + last component; the scanner
  that stores `m.group(1).split('.')[-1]` loses `Iso.nil`.**  A `namespace Codec`
  around `def Iso.nil` gives the full name `Codec.Iso.nil`.  Compare the
  normalised flat forms (`replace('_','').replace('.','').lower()`) of the full
  name, the last component, and the `Codec.`-stripped form; `Iso.nil` ↔
  `iso_nil` then matches.
- **Same concept under two words is the defect**: Lean `Rel_iso`/`Rel_seq`/
  `Rel_alt`/`Rel_empty`/`Rel_pure`/`Rel_byte`/`Rel_satisfy` (all `Iff.rfl`)
  vs F* `rel_prod_unfold`/`rel_iso_pack` (lowercase: F* `let` cannot start
  uppercase — `Error 168`).  Lean's `Iso.refl`/`Iso.law_iff`/`Iso.*_eq_some_of_*`
  have no F* twin.
- **The carrier is the only language-forced asymmetry**: `cast_*`/`concat_*`/
  `splice_*`/`bdrop_*`/`btake_*`/`prepend_*`/`sub_sub_*` exist because
  `Bytes n = Fin n → UInt8` is a length index; the F* `byte_seq` refinement
  needs none.  Put that set in ONE dictionary list with its count, not 80 §5a
  rows.  A §5b "reading" of a coined stem is not a citation.

## 32. Adding the missing same-word Lean twin for an F* proof step: `Suffix.*`, `rel_between_fwd/_bwd`, and the namespace-in-the-name scanner (measured 2026-12-18)

- **A Lean twin of an F* `suffix_*` refinement lemma is usually `rfl`.**  F*
  needs a `suffix_hbytes` lemma because `suffix`'s `hbytes` field is
  `squash`ed and SMT will not read a fact off a `squash` field.  Lean's
  `bytes : Bytes remaining` has the length in the TYPE, so the same word is
  `theorem hbytes {n : Nat} (t : Suffix n) : (t.bytes : Bytes t.remaining) = t.bytes := rfl`
  and `trans_remaining`, `trans_bytes`, `drop_remaining`, `id_remaining`,
  `drop_bytes`, `prepend_eq_append` are all `rfl`.  Put them inside
  `namespace Suffix`, so the *namespace-qualified* word is `Suffix.hbytes` ↔
  F* `suffix_hbytes` (case + namespace only).
- **Statements with a carrier cast are where `rfl` stops and `omega` shows up.**
  `drop_of_append` (`bdrop m (splice hm s₁ rest) = rest`) does NOT elaborate
  as written: `bdrop m (...)` has type `Bytes (?n - m)` and the RHS `rest :
  Bytes k` forces `?n - m = k` — but `?n - m` does not reduce definitionally
  to `k` (they are propositionally equal via `omega`).  Write the cast on the
  RHS: `bdrop m (splice (n := m + k) ... (cast (congrArg Bytes e.symm) rest)) =
  cast (congrArg Bytes e.symm) rest` with `e : m + k - m = k`, proof `rw
  [bdrop_splice]`.  The side condition of `cast_bytes_val_symm` can be
  discharged by `omega` as a second subgoal.
- **The `show` in a theorem's SIGNATURE sees only the signature's own
  binders.**  `(h : t.consumed = 0)` does not give `omega` `n - t.remaining = 0`
  (it will not unfold the `def`); write `show n - t.remaining = 0 from h` — the
  `def` unfolds by definitional equality.  And `(by omega)` in a signature
  cannot use a hypothesis that is not a plain arithmetic fact about the
  binders, so state the cast as `show … from h` (not `by omega`).
- **A `Suffix.ext` proof needs the cast-transport form of the `bytes` field**
  (`cast (congrArg Bytes hrem) t₁.bytes = t₂.bytes`), not `t₁.bytes = t₂.bytes`;
  and do `cases t` before `Suffix.ext`, or the `hrem` cannot be applied.  The
  `cast_bytes_val_symm _ _ _` rewrite leaves a side goal `n - (n - n) = n` —
  close it with `omega`.
- **The name-parity scanner must read BOTH spellings of a Lean declaration.**
  `def Iso.nil` is scanned as `Iso.nil`; `m.group(1).split('.')[-1]` gives
  `nil`, which matches nothing.  Record the full dotted name too, and record
  a `namespace Ns` block's names as `Ns.name` (and `structure`/record fields
  as `Field`); then build the twin's word-key from BOTH the bare name and the
  qualified name, and drop the bare duplicate from the reverse list once the
  qualified spelling matched (`matched_qualified`).  Measured: the dotted-def
  fix alone closed 6 F* names (`iso_nil`, `iso_cons`, `iso_inverse`, `iso_unit`,
  `iso_option_some`, `iso_between_iso`), the `Suffix` namespace twins 11, and
  the `rel_between_fwd`/`_bwd` pair 2.
- **`rel_between_fwd`/`_bwd` in Lean are one-liners on `rel_between`:
  `(rel_between …).1` and `.2`.**  The F* statements are `requires/ensures`;
  Lean writes them `… → …` (an implication lemma).  A theorem whose statement
  is the forward direction of an iff is still the same word, and a graded row
  (`SAME`) says so.
- **When you add a Lean declaration the dictionary does not know it**: add a
  graded row to `DICTIONARY.md` §3 (and delete the F* §5a row it replaces).
  `check-parity.py` will name every new `UNROWED API` theorem, and a `DEAD
  EXEMPTION` for a row whose F* name you renamed away.  `check-parity` exit 0
  is the gate, and its printed `REQUIRED 0` is the denominator.

## 33. Closing the last 56 F*-only names: Lean twins for proof steps, and the traps (measured 2026-12-18)

- **The twin lives in the SAME module as the F* declaration.**  `check-parity.py`'s
  module-path check compares the module SET of every name declared in both
  trees; a twin placed "where it is convenient" (e.g. `Codec.Lemmas.Types`
  for a name F* declares in `Codec.Decode`) turns the check RED.  Put the twin
  in `Codec/Decode.lean` for a `Codec.Decode` F* name, `Codec/Types.lean` for
  `Codec.Types`, `Codec/Lemmas/<X>.lean` for `Codec.Lemmas.<X>`.
- **Do not use `private theorem` for a helper.**  `check-names.py`'s `L_DECL`
  regex recognises `private theorem NAME` and records it; `check-parity.py`'s
  `LEAN_NAME_RE` has the same `private` branch.  A private helper then shows up
  as a Lean-only name (no F* twin) and as an UNROWED API.  Use a local `have`
  inside the proof (indented, not scanned) — the proof of a carrier-cast lemma
  is 2–4 `have`s: `cast_bytes_read`, `cast_fin_read`, `splice_read`.
- **Reading a cast: `cast (congrArg Bytes e) f i = f ⟨i.val, by simp [e, i.isLt]⟩`
  (`subst e; rfl`), NOT `f (cast e.symm i)`.**  The latter fails to elaborate —
  `e.symm` is `Nat` equality and `cast` expects the Fin equality
  `congrArg Fin e`.  And `cast (congrArg (fun X => X → γ) h) f x` needs the
  function-level cast lemma (F* side's `cast_fun_apply` has the same shape).
- **`List.flatMap f l = (l.map f).flatten`** (not a recursive fold), so
  `concatMap_ext` is `unfold List.flatMap; rw [List.map_congr_left (fun x _ => h x)]`
  — an `induction l` does not close it.  `List.mem_flatMap`/`List.mem_map`/
  `List.mem_filterMap` are the membership facts the F* `memP_*` names mirror.
- **A statement that reuses a law's two directions is a one-liner:**
  `many_fwd`/`many_bwd` are `(many_spec p h xs n s r).1` / `.2`, and
  `tok_spec`/`sat_spec` are `decode_spec Codec.byte x s r` /
  `decode_spec (Codec.satisfy p) x s r`.  Do not re-prove.
- **A `many_mem_cons`-shaped membership lemma is `rw [many_unfold]` then
  `List.mem_cons` / `List.mem_flatMap` / `List.mem_map`, destructing the
  subtype witness `⟨(x, t), hmem⟩`.**  The `List.mem_map` equality comes back as
  a `match` over the pair (`(match b with | (xs, r) => (y :: xs, t.trans r)) = (x :: tl, r)`) —
  `rcases b with ⟨rest, rp⟩` and `simp only at heq` before `rcases heq`.
- **A file can end inside an unclosed `namespace` block.**  `Codec/Lemmas/Types.lean`
  has a second `namespace Suffix` (1293) immediately followed by a third (1296)
  with one `end Suffix` (1310): everything appended after that `end` — the
  `drop_of_append`, `narrow` and anything new — is inside `namespace Suffix`.
  Appending `theorem memP_append` there made it `Suffix.memP_append` and the
  integration's `#check @memP_append` said "Unknown identifier".  Insert a
  root-level block BEFORE the `namespace Suffix` block (right after the
  previous `end Suffix`), or close the namespace.
- **`subst` on a length equality rewrites the goal's `Nat` arithmetic but not
  the `by omega` proofs inside cast terms already elaborated.**  When a lemma
  has many `congrArg Bytes (by omega : …)` casts, prefer the existing law's
  direction (decode_spec/many_spec) instead of proving the cast equality by
  hand.  `rw [cast_cast]` followed by `congr 1` leaves HEq goals (`≍`) that
  `simp` does not close — stop and restructure.
- **An unused hypothesis in a twin triggers `-DwarningAsError`**: name it `_h`
  (`theorem many_go_step … (_hn : n ≠ 0) : …`); the word is still `many_go_step`.
- **The integration file binds names by their namespace-qualified spelling:**
  `#check @lem` for root-level names (Codec.Types/Lemmas.Types/Lemmas.Decode/
  Lemmas.Encode/Decode declarations are root-level) and `#check @Codec.lem`
  for the ones appended inside `namespace Codec` (Lemmas.Combinators).
- **`Codec.Types.lean` is root-namespace** (no `namespace Codec`): a twin
  `codec_fst`/`codec_snd` there must be root-level.  Putting them inside a
  `namespace Codec` block fails at the integration's `#check @codec_fst`
  ("Unknown identifier"), because the checker only compares the last component.

## 34. The name-parity scanner must read a qualified declaration's namespace, and the carrier list is confirmed per name (measured 2026-12-30)

- **`def Iso.nil` inside `namespace Codec` is `Codec.Iso.nil`, not `Codec.nil`.**
  The scanner's namespace pass recorded `ns + '.' + m.group(1).split('.')[-1]`,
  which dropped the declaration's own qualification (`Iso.`) and invented a
  phantom `Codec.nil`.  Keep the full name: `ns + '.' + full`.  Six `Iso.*`
  values (`nil`, `cons`, `inverse`, `unit`, `optionSome`, `betweenIso`) had
  been parked in the §3.2 carrier list to excuse that phantom.
- **A Lean dotted path is the same word as the other tree's dotted prefix
  (capitalisation/namespace convention): try every suffix.**  The reverse gate
  compared only `word_key(n)` and `word_key(bare)`; `Codec.Iso.nil` -> `Iso.nil`
  -> `iso_nil` only matches if you try
  `[word_key('.'.join(parts[i:])) for i in range(len(parts))]`.  With the fix +
  the qualification fix the Lean-only list went 79 -> 73 with an empty carrier
  list, and the §3.2 list could be confirmed per name (72 = 70 genuine carrier
  lemmas + `Bytes` + `byte_seq`).
- **What is NOT carrier-forced:** the `Rel_*` clauses (twins exist -> graded
  `CLOSE` rows) and the `Iso.*`/`Codec.*` paper values (their other-tree twins
  are `iso_*` under the namespace convention).  "Carrier" is a claim about a
  `cast`/`Fin`/`Nat` length change on `Bytes n = Fin n -> UInt8` — read the
  definition, not the list.
- **Non-vacuity of the reverse gate after the fix:** drop the other tree's
  `iso_nil`, and `Iso.nil` / `nil` / `Codec.Iso.nil` all come back in the
  reverse list.
- **`check-names.py --citable`** prints every API declaration with its citation
  (graded row / §5a row / §3.2 carrier list / C tier / builtin) and exits 1 on
  an uncited one; 603/603 cited.  Deleting one graded row in a scratch `--root`
  turns BOTH the Lean and the other-tree declaration of that name `UNCITED`
  and exits 1 — make `--root` reach the dictionary or the mutation proves
  nothing.
