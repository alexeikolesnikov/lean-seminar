# Sessions

One folder per meeting. 

Every `.lean` file states in its header which Lean and Mathlib versions it was
checked against, and which tactics it introduces.

Work through experiments in `MyWork/`, not here — copy the file over. That is
what keeps `git pull` from ever conflicting with what you have written.

## Index

| | Session | What it is about |
|---|---|---|
| 00 | [Install check](Session00_Install/) | One file that proves your installation works. Not a session. |
| 01 | [A brief demo](Session01_Demo/) | A tour: counterexamples, the interface, junk values, vacuous truth, quantifier order, `#print axioms`, and some real theorems. |
| 02 | [One colon](Session02_Colons/) | The colon as the typing relation; propositions as types; one function type, with `→` as the unused-binder case; application and parentheses; the proof state, and the tactics that transform it. Appendix, plus `Extras.lean` on where the correspondence between data and propositions breaks down. |
| 03 | [Logic](Session03_Logic/) | The rest of session 2 in shorter form — `∀` and `→` as one construct, application, the proof state, the four tactics — then the connectives `∧ ∨ ¬ ↔ ∃` and the tactics that prove and use them. Exercises start the parity ladder that ends at the irrationality of √2 in session 5. |
| 04 | [Equations](Session04_Equations/) | `rw`, `calc`, `ring`, `norm_num`, `linarith`, `simp` and `omega`; what totality costs — truncated subtraction, division by zero, `√(-1) = 0`; and the cancellation step the √2 argument needs. |
| 05 | [Induction](Session05_Induction/) | `Finset.range` and `∑`; `induction … with` on sums and inequalities; a bound from analysis (`∑ 1/k² < 2`) by the same induction over `ℝ`; strong induction, and the end of the √2 thread. `Extras.lean` on how Landau notation and `(1 + 1/n)ⁿ → e` are stated in Mathlib. |
| 06 | [Limits](Session06_Limits/) | Sequences as functions `ℕ → ℝ`; the ε–N definition of convergence; constant sequences, `1/(n+1) → 0`, the limit of a sum, uniqueness; which orders of the quantifiers say what; and the equivalence with Mathlib's `Filter.Tendsto`. No new tactics. `NOTES.md` is a leader's script. |
| — | [AI and mathematics](../handouts/ai-and-mathematics.md) | Week of 26 October: the seminar slot was given to a department conversation on AI in research. No Lean. The briefing prepared for it is in `handouts/`. |
| 07 | [Finding lemmas](Session07_Finding/) | `exact?`, `apply?`, `simp?`, `hint`, `rw?`; `#check`; Mathlib's naming convention; Loogle and LeanSearch; reading the hypotheses of what comes back. The material is matrices over `ℝ`: determinants, traces, inverses, similarity invariants, 2×2 Cayley–Hamilton as a stretch. No new proof tactics. |
| 08 | [Audit of Erdős Problem 164](Session08_Audit/) | Reading a Lean proof that someone else wrote. The statement and the five definitions it rests on; what Lean checks without help (`sorry`, `#print axioms`, notation, imports); sanity checks on the definitions, including default values; tests of the statement. The proof is an 11,413-line file from outside the seminar, included unchanged. No new tactics. |

*Sessions are added as they are written; this index is the place to look for
what exists.*
