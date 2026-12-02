module

public import Erdos169

@[expose] public section

open scoped ENNReal

namespace Erdos169

theorem erdos_169.variants.two_thirds (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal (2 / 3 * Real.log (Erdos138.W k)) < f k :=
  ErdosLean.Erdos169.erdos_169.variants.two_thirds k hk

theorem erdos_169.variants.const_gt_half :
    ∃ c > (1 / 2 : ℝ), ∀ k ≥ 3, ENNReal.ofReal (c * Real.log (Erdos138.W k)) ≤ f k :=
  ErdosLean.Erdos169.erdos_169.variants.const_gt_half

end Erdos169
