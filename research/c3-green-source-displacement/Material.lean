import Mathlib

namespace CarryMaterial

open scoped BigOperators

variable {F : Type*} [Field F]

theorem ratio_product (w : ℕ → F) (hn : ∀ j, w j ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range n, w (j+1) / w j) = w n / w 0 := by
  induction n with
  | zero => simp [hn]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hn]

-- Transfer of the normalized reference, without a product of intermediate ratios.
theorem reference_telescope (w a : ℕ → F)
    (hw : ∀ j, w j ≠ 0) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range n, (w (j+1) / w j) / (a (j+1) / a j)) =
      (w n / w 0) / (a n / a 0) := by
  rw [Finset.prod_div_distrib, ratio_product w hw, ratio_product a ha]

theorem green_ratio (a b c k z : F)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b = k*a + z*c) :
    b/a * (1-z*(c/b)) = k := by
  field_simp [ha,hb]
  linear_combination h

theorem synthesis_green (aH aT bH bT k : F) :
    (bH-k*aH)+(bT-k*aT) = (bH+bT)-k*(aH+aT) := by ring

#print axioms ratio_product
#print axioms reference_telescope
#print axioms green_ratio
#print axioms synthesis_green

end CarryMaterial

namespace CarryMaterial
open scoped BigOperators
variable {F : Type*} [Field F]
theorem pivot_mass (w : ℕ → F) (hn : ∀ j, w j ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range (n+1), w (j+1)/w j) / 2 =
      (w (n+1)/w 0) / 2 := by
  rw [ratio_product w hn]
#print axioms pivot_mass
end CarryMaterial
