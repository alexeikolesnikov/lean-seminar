/-
  Session 08 — Audit of Erdős Problem 164: the statement and some tests
  Math Dept Lean seminar

  Checked against: Lean 4.33.0 / Mathlib v4.33.0
  Run:  lake env lean Seminar/Session08_Audit/Audit164.lean
        (from the seminar project root), or paste into the web editor.
  CI: allow-sorry (1)

  Tactics introduced: none. Used: simp, norm_num, omega, decide, positivity,
  linarith, nlinarith, rcases, obtain, by_contra.

  As distributed, this file does not contain the proof of `erdos_164`. It
  contains a copy of the definitions and of the statement, with `sorry` in
  place of the proof, and tests what the statement says. In this form it runs
  anywhere, including the web editor, in under a minute, and `#print axioms`
  reports `sorryAx`.

  To run the same tests against the actual proof, on a local installation:

    1. In a terminal at the project root, build the proof file once
       (about four minutes):
           lake build Seminar.Session08_Audit.Erdos164
    2. Remove the `-- ` in front of `import Seminar.Session08_Audit.Erdos164` below.
    3. Delete everything from the line `-- BEGIN LOCAL COPY` to the line
       `-- END LOCAL COPY`. With the import active these declarations exist
       twice, and Lean reports that they have already been declared.

  After that, `#print axioms` reports `propext`, `Classical.choice`,
  `Quot.sound`.
-/
import Mathlib
-- import Seminar.Session08_Audit.Erdos164

-- BEGIN LOCAL COPY
/-! Copied from `Seminar/Session08_Audit/Erdos164.lean`: the five definitions used by the
statement, and the statement. Nothing else from that file is needed here. -/

namespace Erdos164

noncomputable def erdosWeight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log n)

def primeSet : Set ℕ :=
  { p | p.Prime }

def PrimitiveSet (A : Set ℕ) : Prop :=
  (∀ ⦃a : ℕ⦄, a ∈ A → 2 ≤ a) ∧
    ∀ ⦃a b : ℕ⦄, a ∈ A → b ∈ A → a ∣ b → a = b

noncomputable def primitiveWeightSum (A : Set ℕ) : ℝ :=
  ∑' a : A, erdosWeight (a : ℕ)

noncomputable def primeWeightSum : ℝ :=
  primitiveWeightSum primeSet

theorem erdos_164 :
    PrimitiveSet primeSet ∧
      primitiveWeightSum primeSet = primeWeightSum ∧
      ∀ A : Set ℕ, PrimitiveSet A → primitiveWeightSum A ≤ primitiveWeightSum primeSet := by
  sorry

end Erdos164
-- END LOCAL COPY

namespace Audit164

open Erdos164

/-! ## 1. Statement and definitions

The claim under audit is `Erdos164.erdos_164`. It is stated in terms of five
definitions that are not part of Mathlib: `erdosWeight`, `primeSet`,
`PrimitiveSet`, `primitiveWeightSum` and `primeWeightSum`. These six
declarations are what a reader has to check against the problem as posed.
The commands below print them as Lean has recorded them. -/

#check @erdos_164
#print erdosWeight
#print primeSet
#print PrimitiveSet
#print primitiveWeightSum
#print primeWeightSum

/-! ## 2. Built-in checks

`#print axioms` lists the axioms a proof depends on. The expected answer is
`propext`, `Classical.choice`, `Quot.sound`. An entry `sorryAx` means that some
proof on the way is unfinished. -/

#print axioms erdos_164

/-! The next two commands print the statement and one definition with notation
switched off and with implicit arguments shown. A symbol that had been given a
non-standard meaning would be visible here: the output names the function behind
each symbol, and the instances it uses. -/

set_option pp.notation false in
#check @erdos_164

set_option pp.explicit true in
#print primitiveWeightSum

/-! ## 3. Checks on the definitions

Reading a definition shows what its text says. It does not show the values Lean
assigns where the formula is undefined, what happens at 0, at 1 and for the
empty set, or whether the definition is the intended notion or a neighbouring
one. Each check below names the problem it addresses. Most of the proofs are
one line: unfold the definition and simplify. -/

/-! ### The weight `1 / (n log n)`

Problem: the formula is undefined at `n = 0` and at `n = 1`, where `n log n = 0`.
Lean's division is total, so the definition has a value there. -/

/-- At `n = 0` the weight is `1 / 0`, which Lean evaluates to `0`. -/
theorem erdosWeight_zero : erdosWeight 0 = 0 := by
  simp [erdosWeight]

/-- At `n = 1` the weight is `1 / (1 · log 1) = 1 / 0`, again `0`. -/
theorem erdosWeight_one : erdosWeight 1 = 0 := by
  simp [erdosWeight]

/-- At `n = 2`, where the formula is defined, the weight is `1 / (2 log 2)`. -/
theorem erdosWeight_two : erdosWeight 2 = 1 / (2 * Real.log 2) := by
  simp [erdosWeight]

/-! The base of the logarithm needs no check. `Real.log` is the natural
logarithm, and another base would multiply every weight by the same constant,
which does not affect an inequality between two sums. -/

/-! ### `PrimitiveSet`: the degenerate sets

Problem: `{0}` and `{1}` are sets in which no element divides another, and their
weights are the default values above. The checks show whether the definition
admits them. -/

#print PrimitiveSet

/-- `{1}` is not primitive in the sense of the file. -/
theorem not_primitiveSet_singleton_one : ¬ PrimitiveSet ({1} : Set ℕ) := by
  simp [PrimitiveSet]

/-- `{0}` is not primitive in the sense of the file. -/
theorem not_primitiveSet_singleton_zero : ¬ PrimitiveSet ({0} : Set ℕ) := by
  simp [PrimitiveSet]

/-- A simple fact: If `1` belongs to a set in which no element divides another, every element
of the set is `1`. Uses `one_dvd : 1 ∣ x`. Explains why `2 ≤ a` is a hypothesis. -/
theorem eq_one_of_one_mem (A : Set ℕ) (h1 : 1 ∈ A)
    (hdiv : ∀ ⦃a b : ℕ⦄, a ∈ A → b ∈ A → a ∣ b → a = b) :
    ∀ x ∈ A, x = 1 := by
  intro x hx
  have h : 1 = x := hdiv h1 hx (one_dvd x)
  omega



/-! ### `PrimitiveSet`: the divisibility clause

Problem: the clause could be stated in the wrong direction, could miss some
pairs, or could describe a different notion such as "pairwise coprime". -/

/-- `{2, 4}` is not primitive: `2 ∣ 4`. -/
theorem not_primitiveSet_two_four : ¬ PrimitiveSet ({2, 4} : Set ℕ) := by
  simp [PrimitiveSet]

/-- `{2, 3, 6}` is not primitive: `2 ∣ 6`. -/
theorem not_primitiveSet_two_three_six : ¬ PrimitiveSet ({2, 3, 6} : Set ℕ) := by
  simp [PrimitiveSet]

/-- `{6, 10, 15}` is primitive. No two of its elements are coprime, so this set
separates "no element divides another" from "pairwise coprime". -/
theorem primitiveSet_six_ten_fifteen : PrimitiveSet ({6, 10, 15} : Set ℕ) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    omega
  · intro a b ha hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- `6` and `10` are not coprime. -/
example : ¬ Nat.Coprime 6 10 := by decide

/-! ### `primeSet`

Problem: the set on the right-hand side of the theorem should be the primes in
the usual sense, with `1` excluded. -/

/-- `2` is in `primeSet`. -/
example : 2 ∈ primeSet := by
  norm_num [primeSet]

/-- `1` is not in `primeSet`. -/
example : 1 ∉ primeSet := by
  norm_num [primeSet]

/-! ### The sum `∑'`

Problem: `primitiveWeightSum` is an infinite sum over a subtype. On a finite set
it should be the ordinary finite sum. -/

/-- The empty set is primitive. -/
theorem primitiveSet_empty : PrimitiveSet (∅ : Set ℕ) := by
  simp [PrimitiveSet]

/-- The weight sum of the empty set is `0`. -/
theorem primitiveWeightSum_empty : primitiveWeightSum (∅ : Set ℕ) = 0 := by
  simp [primitiveWeightSum]

/-- `{2}` is primitive. -/
theorem primitiveSet_singleton_two : PrimitiveSet ({2} : Set ℕ) := by
  simp [PrimitiveSet]

/-- The weight sum of `{2}` is the single term `1 / (2 log 2)`. -/
theorem primitiveWeightSum_singleton_two :
    primitiveWeightSum ({2} : Set ℕ) = 1 / (2 * Real.log 2) := by
  simp [primitiveWeightSum, erdosWeight]

/-! Problem: an infinite sum may diverge. In Mathlib, `∑'` of a family that is
not summable is `0`. -/

/-- If the weights over `A` are not summable, `primitiveWeightSum A` is `0`.
This is `tsum_eq_zero_of_not_summable`. -/
theorem primitiveWeightSum_eq_zero_of_not_summable (A : Set ℕ)
    (h : ¬ Summable (fun a : A => erdosWeight (a : ℕ))) :
    primitiveWeightSum A = 0 :=
  tsum_eq_zero_of_not_summable h

/-! ## 4. Tests of the statement

From here on `erdos_164` is used, but only through its statement. The proofs
are longer than those of section 3. What a reader checks is the statement of
each result; Lean checks the proofs. -/

/-! ### A conjunct without content

Problem: a statement can contain clauses that hold by definition and add
nothing. -/

/-- The second conjunct of `erdos_164` holds by definition. -/
example : primitiveWeightSum primeSet = primeWeightSum := rfl

/-! ### Convergence

Problem: the statement is an inequality between two values of `∑'` and does not
mention convergence. By the last result of section 3, a divergent sum on the
left would be `0` and the inequality would hold for that reason alone; a
divergent sum on the right would make the bound `0`. The three theorems below
derive from the statement that neither happens.

Two lemmas are needed first. They are not checks. -/

/-- Lemma. The weight is nonnegative at every natural number. -/
theorem erdosWeight_nonneg (n : ℕ) : 0 ≤ erdosWeight n := by
  unfold erdosWeight
  positivity

/-- Lemma. A subset of a primitive set is primitive. -/
theorem primitiveSet_mono {A B : Set ℕ} (hB : PrimitiveSet B) (hAB : A ⊆ B) :
    PrimitiveSet A :=
  ⟨fun _ ha => hB.1 (hAB ha), fun _ _ ha hb hab => hB.2 (hAB ha) (hAB hb) hab⟩

/-- The sum over the primes is positive.
Apply the third conjunct of `erdos_164` to the primitive set `{2}`. -/
theorem primeWeightSum_pos : 0 < primitiveWeightSum primeSet := by
  have h : primitiveWeightSum ({2} : Set ℕ) ≤ primitiveWeightSum primeSet :=
    erdos_164.2.2 {2} primitiveSet_singleton_two
  rw [primitiveWeightSum_singleton_two] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < 1 / (2 * Real.log 2) := by positivity
  linarith

/-- The weights are summable over the primes. Otherwise the sum would be `0`,
contradicting `primeWeightSum_pos`. -/
theorem summable_primes :
    Summable (fun p : primeSet => erdosWeight (p : ℕ)) := by
  by_contra h
  have h0 : primitiveWeightSum primeSet = 0 :=
    primitiveWeightSum_eq_zero_of_not_summable primeSet h
  have hpos : 0 < primitiveWeightSum primeSet := primeWeightSum_pos
  linarith

/-- The weights are summable over every primitive set. Each finite subset of a
primitive set is primitive, so by `erdos_164` its weight sum is at most the sum
over the primes; a nonnegative family with bounded finite partial sums is
summable (`summable_of_sum_le`). -/
theorem summable_of_primitive {A : Set ℕ} (hA : PrimitiveSet A) :
    Summable (fun a : A => erdosWeight (a : ℕ)) := by
  classical
  refine summable_of_sum_le (c := primitiveWeightSum primeSet)
    (fun a => erdosWeight_nonneg a) (fun u => ?_)
  set s : Finset ℕ := u.image (fun a : A => (a : ℕ)) with hs_def
  have hsA : (↑s : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact a.2
  have hs : PrimitiveSet (↑s : Set ℕ) := primitiveSet_mono hA hsA
  have hle : primitiveWeightSum (↑s : Set ℕ) ≤ primitiveWeightSum primeSet :=
    erdos_164.2.2 _ hs
  have e1 : primitiveWeightSum (↑s : Set ℕ) = ∑ n ∈ s, erdosWeight n := by
    simpa [primitiveWeightSum] using Finset.tsum_subtype' s erdosWeight
  have e2 : ∑ n ∈ s, erdosWeight n = ∑ a ∈ u, erdosWeight (a : ℕ) :=
    Finset.sum_image (f := erdosWeight) (g := fun a : A => (a : ℕ))
      Subtype.val_injective.injOn
  linarith

/-! ### Mutation

Problem: an inequality might constrain nothing, for instance if every weight sum
were `0`. It would then remain true with the primes replaced by another set. -/

/-- If the primes on the right-hand side are replaced by `{3}`, the statement is
false: `{2}` is primitive and `1 / (2 log 2) > 1 / (3 log 3)`. -/
theorem mutated_statement_false :
    ¬ (∀ A : Set ℕ, PrimitiveSet A →
        primitiveWeightSum A ≤ primitiveWeightSum ({3} : Set ℕ)) := by
  intro h
  have h2 : primitiveWeightSum ({2} : Set ℕ) ≤ primitiveWeightSum ({3} : Set ℕ) :=
    h {2} primitiveSet_singleton_two
  have e3 : primitiveWeightSum ({3} : Set ℕ) = 1 / (3 * Real.log 3) := by
    simp [primitiveWeightSum, erdosWeight]
  rw [primitiveWeightSum_singleton_two, e3] at h2
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt : (2 : ℝ) * Real.log 2 < 3 * Real.log 3 := by nlinarith
  have hgt : 1 / ((3 : ℝ) * Real.log 3) < 1 / ((2 : ℝ) * Real.log 2) :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  linarith

/-! ### An independently written statement

Problem: the definitions were written by the authors of the proof. Someone else
formalizing the same problem might define a primitive set differently.

The repository `google-deepmind/formal-conjectures` states Problem 164 in its own
words (`FormalConjectures/ErdosProblems/164.lean`). Its definition of a primitive
set, `Erdos1196.IsPrimitive`, is copied here under another name, followed by its
statement. The statement follows from `erdos_164`. -/

/-- Copy of `Erdos1196.IsPrimitive` from `formal-conjectures`. -/
def FCIsPrimitive {M : Type*} [CommMonoid M] (A : Set M) : Prop :=
  ∀ᵉ (x ∈ A) (y ∈ A), x ∣ y → Associated x y

/-- The `formal-conjectures` statement of Problem 164, derived from `erdos_164`.
In `ℕ`, associated elements are equal (`associated_iff_eq`). -/
theorem fc_erdos_164 :
    ∀ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) → FCIsPrimitive A →
      (∑' a : A, 1 / ((a : ℕ) * Real.log (a : ℕ))) ≤
        ∑' p : {p : ℕ | p.Prime}, 1 / ((p : ℕ) * Real.log (p : ℕ)) := by
  intro A h2 hA
  have hP : PrimitiveSet A :=
    ⟨fun a ha => h2 a ha, fun a b ha hb hab => associated_iff_eq.mp (hA a ha b hb hab)⟩
  exact erdos_164.2.2 A hP

/-! The results of this section depend on `erdos_164`, so they depend on the same
axioms as it does. -/

#print axioms summable_of_primitive
#print axioms fc_erdos_164

end Audit164
