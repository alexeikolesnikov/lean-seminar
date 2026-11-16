# Session 08 — Audit of Erdős Problem 164

The subject of this session is a Lean proof written outside the seminar. The
question is what has to be checked before the result can be accepted. Nathan McNew
will briefly introduce the problem first.

The proof is one file of 11,000+ lines from the repository
[plby/lean-proofs](https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos164.md).
Its header credits Codex, an AI coding agent, and Boris Alexeev. It formalizes
the proof of Erdős Problem 164 given in
[arXiv:2605.00301](https://arxiv.org/abs/2605.00301), and it is written for
Lean 4.33.0 and Mathlib v4.33.0, the version we are using in Fall 2026.

**The problem.** A set of integers greater than 1 is *primitive* if no element
divides another. Erdős proved in 1935 that the sum of `1 / (a log a)` over a
primitive set converges, and asked whether the sum is largest when the set is
the set of primes. Lichtman proved in 2022 that it is.

Sections 1–4 are done by hand. Section 5 describes an automated tool.

## Files

| File | Contents |
|---|---|
| `Audit164.lean` | The file to work in, about 360 lines. It begins with a *statement file*: a copy of the five definitions and of the statement, with `sorry` in place of the proof. The checks of sections 1–4 follow. |
| `Erdos164.lean` | The proof file, unchanged, with a seminar header before it and the same checks after it, below the line `SEMINAR AUDIT`. It takes about four minutes to build. |

## Running the files

**In the browser.** Open `Audit164.lean` in the Lean web editor:

<https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Falexeikolesnikov%2Flean-seminar%2Fmaster%2FSeminar%2FSession08_Audit%2FAudit164.lean>

The web editor checks one file at a time and cannot import a file from this
repository. In the browser the checks therefore run against the statement with
`sorry` as its proof. They do not use the proof, so they apply unchanged.
`#print axioms` reports `sorryAx`, which is correct for that file.

**On a local installation.** The file runs as it is. To run the checks against
the proof itself:

1. Build the proof file once, from the project root:

   ```
   lake build Seminar.Session08_Audit.Erdos164
   ```

2. In `Audit164.lean`, remove the `-- ` in front of
   `import Seminar.Session08_Audit.Erdos164`.
3. Delete everything from the line `-- BEGIN LOCAL COPY` to the line
   `-- END LOCAL COPY`. This is the statement file; the import now supplies
   the same declarations. If this step is skipped, Lean reports that they
   have already been declared.

`#print axioms` then reports `propext`, `Classical.choice`, `Quot.sound`.

Copy the file into `MyWork/` before editing it.

**Assumes:** the tactics of sessions 3–5. No new tactics are introduced.

## 1. Statement and definitions

Lean does not mark any theorem as the main one. The proof file contains 153
lemmas, 21 theorems and 47 definitions. So how do we know which one (or ones) 
to focus on?

In the case of `Erdos164`, the author put a number of `#print axioms` 
commands at the end of the source file, which certainly helped me find the key
statements. If there's ever a list of best practices for Lean, including 
such `#print axioms` at the end for the key statements should be on the list.

With the name(s) of key theorems in hand, we can find that theorem 
`erdos_164` is at line 4809 of `Erdos164.lean`. 

The statement uses five definitions that are not from Mathlib. They are
defined in the proof file and have not been through Mathlib's review.

| Definition | Line in `Erdos164.lean` | Meaning |
|---|---|---|
| `erdosWeight n` | 94 | `1 / (n * log n)` as a real number |
| `primeSet` | 2501 | the set of primes |
| `PrimitiveSet A` | 2504 | every element is at least 2, and `a ∣ b` implies `a = b` within `A` |
| `primitiveWeightSum A` | 2590 | `∑'` of `erdosWeight` over the elements of `A` |
| `primeWeightSum` | 2593 | `primitiveWeightSum primeSet` |

A reader has to check six declarations against the problem as Erdős posed it:
these five definitions and the statement of `erdos_164`. The other 11,000
lines are the proof, which Lean's kernel checks. The statement file at the top
of `Audit164.lean` consists of exactly these six declarations.

Three keywords appear throughout the proof file:

- `lemma` and `theorem` mean the same to Lean. The choice is the author's
  indication of importance.
- A `private` lemma can be used only inside its own file. The kernel checks it
  like any other lemma, and a file that imports this one cannot refer to it.
  The proof file has five.
- `noncomputable` marks a definition for which Lean cannot produce executable
  code. Division of real numbers is the usual cause. The marker has no logical
  content.

## 2. Mechanical checks

Lean or a text search answers each of these; they don't call for mathematical
judgement.

- **No `sorry`.** A `sorry` produces a warning, not an error, so a successful
  build is not sufficient. Look for the warning.
- **Axioms.** `#print axioms erdos_164` should list the three standard axioms
  `propext`, `Classical.choice` and `Quot.sound` (session 2). `sorryAx` means
  an unfinished proof. `Lean.ofReduceBool` or `Lean.trustCompiler` means that
  part of the proof was delegated to compiled code by `native_decide`
  (session 1).
- **Imports.** The proof file imports only Mathlib.
- **Notation and instances.** A file can define its own notation, or its own
  instance of an operation such as `≤` on `ℝ`, and a familiar symbol then
  means something else. A search of the proof file for `notation`, `infix`,
  `prefix`, `postfix`, `macro`, `syntax`, `elab`, `instance`, `attribute` and
  `set_option` finds nothing. The file has three `open` commands, all for
  Mathlib namespaces. One of them, `open scoped Topology`, enables the Mathlib
  notation `𝓝`.
- **The statement without notation.** `set_option pp.notation false` prints a
  statement as plain function applications. `set_option pp.explicit true` also
  shows the hidden arguments. The audit file uses both.
- **The statement file agrees with the proof file.** Notation and `open`
  commands do not pass from one file to another, so the statement file reads
  the theorem with Mathlib's meanings only. Here the agreement is checked by
  eye, and by the import switch: with the import active and the statement file
  deleted, the same checks run against the proof file's declarations.

## 3. Checks on the definitions

Reading a definition shows what its text says. It does not show the values
Lean assigns where a formula is undefined, what happens at 0, at 1 and for the
empty set, or whether the definition is the intended notion or a neighbouring
one. Each check addresses one such problem. Most of the proofs are one line.

| Potential problem | Check | Outcome |
|---|---|---|
| `1 / (n log n)` is undefined at `n = 0` and `n = 1` | Value of `erdosWeight` at 0, 1 and 2 | 0 at 0 and at 1, by division by zero; `1 / (2 log 2)` at 2 |
| The sets `{0}` and `{1}` have those default weights | Are they primitive? | No |
| The divisibility clause could point the wrong way or miss pairs | `{2, 4}` and `{2, 3, 6}` | Not primitive |
| The definition could mean "pairwise coprime" | `{6, 10, 15}`, in which no two elements are coprime | Primitive |
| `primeSet` could differ from the usual primes | Membership of 2 and of 1 | 2 is in, 1 is not |
| `∑'` over a subtype could differ from a finite sum on a finite set | Weight sum of `∅` and of `{2}` | 0 and `1 / (2 log 2)` |
| An infinite sum can diverge | Value of `∑'` for a family that is not summable | 0 |

The base of the logarithm could be another thing; but it does not need a check for this inequality.

## 4. Tests of the statement

These use the theorem, but only through its statement. The proofs are longer
than those of section 3. A reader checks the statement of each result; Lean
checks the proofs.

| Potential problem | Test | Outcome |
|---|---|---|
| A statement can contain clauses that hold by definition | The three conjuncts, one at a time | The first says that the primes are a primitive set, which makes the bound a maximum. The second holds by `rfl` and has no content. The third is the inequality. |
| The statement does not mention convergence, and a divergent sum is read as 0 | Derive convergence from the statement | The sum over the primes is positive, and the weights are summable over the primes and over every primitive set. Neither side of the inequality is a default value. |
| An inequality could constrain nothing | Replace the primes by `{3}` | The changed statement is false |
| The authors' definitions could differ from how others formalize the problem | Derive the statement in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), which has its own definition of a primitive set | It follows from `erdos_164` in three lines |

The convergence test uses two lemmas, proved just before it: the weight is
never negative, and a subset of a primitive set is primitive. They are not
checks.

## 5. Comparator

[Comparator](https://github.com/leanprover/comparator) is a tool that carries
out the checks of section 2. It takes two Lean files and a configuration:

- a *challenge*, which is a statement file in the sense used above: the
  definitions and the theorem, with `sorry` as the proof;
- a *solution*, which is the proof file;
- a configuration in JSON that names the two files, the theorems to compare,
  and the axioms that are permitted.

The source repository provides a challenge and a configuration for
Problem 164:

- [`Erdos164.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ComparatorChallenges/ErdosProblems/Erdos164.lean),
  the challenge, 39 lines. It states three theorems; `erdos_164` is the first.
  The statement file in `Audit164.lean` has the same six declarations, word
  for word.
- [`Erdos164.json`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ComparatorChallenges/ErdosProblems/Erdos164.json),
  the configuration, 15 lines.

The fields of the configuration:

| Field | Value for Problem 164 | Meaning |
|---|---|---|
| `challenge_module` | `Erdos164` | the statement file |
| `solution_module` | `ErdosProblems.Erdos164` | the proof file |
| `theorem_names` | `erdos_164` and two others | the theorems whose statements must agree |
| `permitted_axioms` | `propext`, `Classical.choice`, `Quot.sound` | the proof may depend on no others |
| `enable_nanoda` | `true` | also check the proof with nanoda, a second kernel written independently of Lean's |

How the steps done by hand correspond to the tool:

| By hand | Comparator |
|---|---|
| Copy the definitions and the statement into a statement file | The challenge is that file |
| Confirm by eye that the statement file agrees with the proof file | Checked: every declaration the statements use must match |
| Build, and look for a `sorry` warning | Done, in a sandbox |
| `#print axioms` | Checked against `permitted_axioms` |
| Search for local notation and instances | Not needed: the challenge is read separately from the proof |
| Rely on Lean's kernel | The proof is checked again by a second kernel |
| Read the statement against the problem (section 1) | Not done |
| Checks on the definitions (section 3) | Not done |
| Tests of the statement (section 4) | Not done |

Comparator replaces section 2 by one command. Sections 1, 3 and 4 concern the
challenge itself, and they remain with the reader.

The tool is not run in this session. It needs Linux, and from Lean 4.35.0 it
is part of Lean as `lake comparator`; the seminar uses 4.33.0.

## 6. Not covered here

- **The proof against the paper.** Sections 1–5 concern whether the statement
  is the intended one and whether Lean accepts the proof. Whether the Lean
  proof follows the argument of the paper is a separate question, and
  answering it requires reading the lemmas.
- **A numerical value.** The file does not prove that the sum over the primes
  lies between 1.6 and 1.7, which would further confirm that it is the
  intended sum.

## Source

Lines 22–11434 of `Erdos164.lean` are
`src/latest/ErdosProblems/Erdos164.lean` of
<https://github.com/plby/lean-proofs> at commit `8822f7d` (15 September 2026),
unchanged.
