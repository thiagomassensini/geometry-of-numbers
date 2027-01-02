import Mathlib

namespace AnisotropicReserve
open Finset
noncomputable section
variable {n : ℕ}

/-- Feasibility with distinct spending fractions for historical directions
and a separate fraction of the new diagonal surplus. -/
theorem share (u w q : Fin n → ℝ) (C qnew : ℝ)
    (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) :
    (∃ z : Fin n → ℝ, (∀ i, 0 < z i ∧ z i ≤ q i*w i) ∧
      (∑ i, u i ^ 2 / z i) + (1-qnew)*C ≤ C) ↔
    (∑ i, u i ^ 2 / (q i*w i)) ≤ qnew*C := by
  constructor
  · rintro ⟨z,hz,h⟩
    have hle : (∑ i, u i ^ 2 / (q i*w i)) ≤ ∑ i, u i ^ 2 / z i :=
      sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) (hz i).1 (hz i).2
    linarith
  · intro h
    refine ⟨fun i => q i*w i, fun i => ⟨mul_pos (hq i) (hw i), le_rfl⟩, ?_⟩
    linarith

/-- The normalized budget is invariant under diagonal congruence when the
floor and reserve metric are transported along with the columns. -/
theorem normalized_congruence (u w q a : Fin n → ℝ) (C b : ℝ)
    (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0) :
    (∑ i, (a i*b*u i)^2 / (q i*(a i^2*w i))) / (b^2*C) =
      (∑ i, u i^2 / (q i*w i)) / C := by
  have h (i : Fin n) : (a i*b*u i)^2 / (q i*(a i^2*w i)) =
      b^2 * (u i^2 / (q i*w i)) := by
    by_cases hq : q i = 0
    · simp [hq]
    by_cases hw : w i = 0
    · simp [hw]
    field_simp [ha i, hq, hw]
  simp_rw [h, ← mul_sum]
  by_cases hc : C = 0
  · simp [hc]
  field_simp [hb, hc]

/-- Additive tail bound for a finite sequence of fractional losses. -/
theorem prod_sub_ge (q : ℕ → ℝ) (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (N : ℕ) :
    1 - ∑ i ∈ range N, q i ≤ ∏ i ∈ range N, (1-q i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, prod_range_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (h1 N))
    have hs : 0 ≤ ∑ i ∈ range N, q i := sum_nonneg fun i _ => h0 i
    nlinarith [mul_nonneg hs (h0 N)]

/-- A particular direction has its own survival product. No lower bound
on reserves of other directions is used by this lemma. -/
theorem history (w q : ℕ → ℝ)
    (hq : ∀ i, q i ≤ 1) (hstep : ∀ i, (1-q i)*w i ≤ w (i+1)) (N : ℕ) :
    w 0 * (∏ i ∈ range N, (1-q i)) ≤ w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ← mul_assoc]
    have ht := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hq N))
    exact ht.trans (by simpa [mul_comm] using hstep N)

/-- All future reserves of a historical direction stay above a fixed
positive floor if its additive future spending is bounded strictly below one. -/
theorem history_floor (w q : ℕ → ℝ) (e : ℝ) (hw : 0 ≤ w 0)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (hstep : ∀ i, (1-q i)*w i ≤ w (i+1))
    (hs : ∀ N, ∑ i ∈ range N, q i ≤ 1-e) (N : ℕ) :
    e*w 0 ≤ w N := by
  have h : e ≤ ∏ i ∈ range N, (1-q i) :=
    (by linarith [hs N] : e ≤ 1 - ∑ i ∈ range N, q i).trans (prod_sub_ge q h0 h1 N)
  have ht := mul_le_mul_of_nonneg_left h hw
  exact (by simpa [mul_comm] using ht : e*w 0 ≤ w 0 * (∏ i ∈ range N, (1-q i))).trans
    (history w q h1 hstep N)

/-- Last source coefficient enters the new moment affinely; the old
prefix and all lower-order moment terms are fixed. -/
theorem last_coefficient (a k b x y h g : ℝ) (ha : a ≠ 0)
    (hx : a*h = -k*x-b) (hy : a*g = -k*y-b) :
    h-g = -(k/a)*(x-y) := by
  field_simp [ha]
  nlinarith only [hx,hy]

/-- Contract the readout against all incidences of each primitive
uncertainty before taking absolute values or applying interval bounds. -/
theorem sensitivity_contract {m : ℕ} (d : Fin n → ℝ)
    (A : Fin n → Fin m → ℝ) (e : Fin m → ℝ) :
    (∑ j, d j * (∑ k, A j k * e k)) =
      ∑ k, (∑ j, d j * A j k) * e k := by
  simp_rw [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

end
end AnisotropicReserve
#print axioms AnisotropicReserve.share
#print axioms AnisotropicReserve.normalized_congruence
#print axioms AnisotropicReserve.prod_sub_ge
#print axioms AnisotropicReserve.history
#print axioms AnisotropicReserve.history_floor
#print axioms AnisotropicReserve.last_coefficient
#print axioms AnisotropicReserve.sensitivity_contract
