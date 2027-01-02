import Mathlib

namespace ReservePlanner
open Finset
noncomputable section
variable {n : ℕ}

/-- Spending z costs z old units and u²/z new units. -/
theorem clip (u cap z : ℝ) (hu : 0 < u) (hz : 0 < z) (hc : z ≤ cap) :
    min u cap + u^2 / min u cap ≤ z + u^2/z := by
  rcases le_total u cap with h|h
  · rw [min_eq_left h]
    field_simp
    nlinarith [sq_nonneg (u-z)]
  · rw [min_eq_right h]
    have hp := hz.trans_le hc
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (show cap*z ≤ u^2 by
        nlinarith [mul_le_mul_of_nonneg_left hc hp.le]))]

/-- Optimal among feasible plans whenever the clipped candidate is feasible.
The cap encodes the minimum retained in each old direction. -/
theorem optimal (w u cap z : Fin n → ℝ) (C eta : ℝ)
    (hu : ∀ i, 0 < u i) (hz : ∀ i, 0 < z i) (hc : ∀ i, z i ≤ cap i)
    (hb : (∑ i, u i ^ 2 / z i) + eta ≤ C) :
    (∑ i, (w i-z i)) + eta ≤
    (∑ i, (w i-min (u i) (cap i))) +
      (C - ∑ i, u i ^ 2 / min (u i) (cap i)) := by
  have h := sum_le_sum (s := univ) (fun i _ => clip _ _ _ (hu i) (hz i) (hc i))
  simp only [sum_add_distrib, sum_sub_distrib] at h ⊢
  linarith

/-- If the minimum new reserve L binds, a common multiplier a ≥ 1
on the quadratic cost gives a sufficient certificate of global optimality. -/
theorem binding (w u cap z y : Fin n → ℝ) (C eta L a : ℝ)
    (ha : 1 ≤ a) (hu : ∀ i, 0 < u i) (hz : ∀ i, 0 < z i) (hc : ∀ i, z i ≤ cap i)
    (hy : ∀ i, y i = min (a*u i) (cap i))
    (hb : (∑ i, u i ^ 2 / z i) + eta ≤ C) (he : L ≤ eta)
    (ht : (∑ i, u i ^ 2 / y i) + L = C) :
    (∑ i, (w i-z i)) + eta ≤ (∑ i, (w i-y i)) + L := by
  have aux (i : Fin n) : y i + a^2 * (u i ^ 2 / y i) ≤ z i + a^2 * (u i ^ 2 / z i) := by
    have h := clip (a*u i) (cap i) (z i) (mul_pos (by linarith) (hu i)) (hz i) (hc i)
    rw [← hy i, mul_pow, mul_div_assoc, mul_div_assoc] at h
    exact h
  have h := sum_le_sum (s := univ) (fun i _ => aux i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h ⊢
  have hcost : (∑ i, u i ^ 2 / z i) + (eta-L) ≤ ∑ i, u i ^ 2 / y i := by linarith
  have hx := mul_le_mul_of_nonneg_left hcost (sq_nonneg a)
  have hr := mul_nonneg (show 0 ≤ a^2-1 by nlinarith) (sub_nonneg.mpr he)
  linarith only [h,hx,hr]

/-- Feasibility of retaining at least 1-q of every reserve, including C. -/
theorem share (u w : Fin n → ℝ) (C q : ℝ) (hw : ∀ i, 0 < w i) (hq : 0 < q) :
    (∃ z : Fin n → ℝ, (∀ i, 0 < z i ∧ z i ≤ q*w i) ∧
      (∑ i, u i ^ 2 / z i) + (1-q)*C ≤ C) ↔
    (∑ i, u i ^ 2 / w i) ≤ q^2*C := by
  have eq : (∑ i, u i ^ 2 / (q*w i)) = (∑ i, u i ^ 2 / w i)/q := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  constructor
  · rintro ⟨z,hz,h⟩
    have hle : (∑ i, u i ^ 2 / (q*w i)) ≤ ∑ i, u i ^ 2 / z i :=
      sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) (hz i).1 (hz i).2
    rw [eq] at hle
    have hh := (div_le_iff₀ hq).mp (hle.trans (show (∑ i, u i ^ 2 / z i) ≤ q*C by linarith))
    nlinarith
  · intro h
    refine ⟨fun i => q*w i, fun i => ⟨mul_pos hq (hw i), le_rfl⟩, ?_⟩
    rw [eq]
    have hh : (∑ i, u i ^ 2 / w i)/q ≤ q*C := (div_le_iff₀ hq).mpr (by nlinarith)
    linarith

end
end ReservePlanner
#print axioms ReservePlanner.clip
#print axioms ReservePlanner.optimal
#print axioms ReservePlanner.share
#print axioms ReservePlanner.binding
