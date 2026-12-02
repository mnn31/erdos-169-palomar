module

public import Mathlib

/-!
# Erdős Problem 169: `f(k) > (2/3) log W(k)`

`f k` is the supremum of `∑_{n ∈ A} 1/n` over sets `A` of positive integers with no `k`-term
arithmetic progression, and `W k` is the two-colour van der Waerden number. Erdős and Graham noted
`f(k) ≥ (1/2) log W(k)` and asked to improve the constant `1/2`; these statements give `2/3` for
every `k ≥ 3`. The definitions are those of formal-conjectures (`FormalConjecturesForMathlib`
arithmetic progressions, `ErdosProblems/138.lean`) and the statements are those proposed for
`FormalConjectures/ErdosProblems/169.lean` (PR #8266).
-/

@[expose] public section

section AP

variable {α : Type*} [AddCommMonoid α]

/-- `s = {a, a + d, …, a + (l - 1)d}` (or the infinite progression when `l = ⊤`). -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- `s` contains no non-trivial arithmetic progression of length `l`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/-- A colouring of `M` has a monochromatic arithmetic progression of length `k`. -/
def ContainsMonoAPofLength {κ : Type} [Finite κ] {M : Set α}
    (coloring : M → κ) (k : ℕ) : Prop :=
  ∃ c : κ, ∃ ap : Set M, ((·.1) '' ap).IsAPOfLength k ∧
    ∀ m ∈ ap, coloring m = c

end AP

namespace Erdos138

/-- The `N` such that every `r`-colouring of `{1, …, N}` has a monochromatic `k`-term AP. -/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

/-- The van der Waerden number. -/
noncomputable def monoAPNumber (r k : ℕ) : ℕ := sInf (monoAP_guarantee_set r k)

/-- The two-colour van der Waerden number `W(k)`. -/
noncomputable abbrev W : ℕ → ℕ := monoAPNumber 2

end Erdos138

namespace Erdos169

open scoped ENNReal

/-- `f k` is the supremum of `∑_{n ∈ A} 1/n` over sets `A` of positive integers with no
`k`-term arithmetic progression. -/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

end Erdos169

open scoped ENNReal

namespace Erdos169

/-- `f(k) > (2/3) log W(k)` for every `k ≥ 3`. -/
theorem erdos_169.variants.two_thirds (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal (2 / 3 * Real.log (Erdos138.W k)) < f k := by
  sorry

/-- Some constant above `1/2` works for every `k ≥ 3`. -/
theorem erdos_169.variants.const_gt_half :
    ∃ c > (1 / 2 : ℝ), ∀ k ≥ 3, ENNReal.ofReal (c * Real.log (Erdos138.W k)) ≤ f k := by
  sorry

end Erdos169
