module

public import Mathlib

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
