import Mathlib

/-! Conditional transport in trial coordinates. No assumption of diagonal old Gram. -/
namespace BorderedSensitivity
noncomputable section
open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One contraction per shared source, with no absolute values inside. -/
def sensitivity (n s : ℕ) (D : ℕ → ℝ) (p q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, p i * q j * D (i+j+s)

theorem border (n s : ℕ) (D p q : ℕ → ℝ) :
    sensitivity (n+1) s D p q = sensitivity n s D p q +
      (∑ i ∈ range n, p i * q n * D (i+n+s)) +
      (∑ j ∈ range n, p n * q j * D (n+j+s)) +
      p n * q n * D (n+n+s) := by
  unfold sensitivity
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib]
  ring

theorem reuse (n s : ℕ) (D p q : ℕ → ℝ) (hp : p n = 0) (hq : q n = 0) :
    sensitivity (n+1) s D p q = sensitivity n s D p q := by
  simp [border, hp, hq]

theorem synthesize (n s m : ℕ) (D : ℕ → ℕ → ℝ) (e p q : ℕ → ℝ) :
    sensitivity n s (fun r => ∑ k ∈ range m, D r k * e k) p q =
      ∑ k ∈ range m, sensitivity n s (fun r => D r k) p q * e k := by
  unfold sensitivity
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- The absolute value is taken after contraction over both moment indices.
The remainder is allowed to be signed and correlated with all source errors. -/
theorem readout_bound (n s m : ℕ) (D : ℕ → ℕ → ℝ) (e p q : ℕ → ℝ)
    (v ref rem ρ : ℝ) (radius : ℕ → ℝ)
    (hv : v = ref + sensitivity n s (fun r => ∑ k ∈ range m, D r k * e k) p q + rem)
    (he : ∀ k ∈ range m, |e k| ≤ radius k) (hr : |rem| ≤ ρ) :
    |v| ≤ |ref| + (∑ k ∈ range m,
      |sensitivity n s (fun r => D r k) p q| * radius k) + ρ := by
  rw [hv, synthesize]
  refine (abs_add_le _ _).trans (add_le_add ?_ hr)
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he k hk) (abs_nonneg _)

/-- For a corrected direction z-u, retain both mixed evaluations for each
source derivative, including when the correction is computed only approximately. -/
theorem corrected (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z u : V) :
    B (z-u) (z-u) = B z z - B z u - B u z + B u u := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- X denotes squared prefix norm, A its energy, b the mixed evaluation.
The proof is pointwise, so every term may depend on the same source errors. -/
theorem step (A b c X t a d : ℝ) (hA : a * X ≤ A)
    (ha : d < a) (hX : 0 ≤ X)
    (hc : d ≤ c) (hb : b^2 ≤ (a-d)*(c-d)*X) :
    d * (X+t^2) ≤ A + 2*b*t + c*t^2 := by
  by_cases hx : X = 0
  · subst X
    have hz : b = 0 := by nlinarith
    rw [hz]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg t)]
  have h : 0 < (a-d)*X := mul_pos (sub_pos.mpr ha) (lt_of_le_of_ne hX (Ne.symm hx))
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg ((a-d)*X+b*t), mul_le_mul_of_nonneg_right hb (sq_nonneg t),
    mul_le_mul_of_nonneg_left hA h.le]

/-- Reserve r/(n+1) above a fixed floor; n counts the old directions. -/
def margin (d r : ℝ) (n : ℕ) := d + r / (n+1 : ℝ)

theorem reserve (d r : ℝ) (hr : 0 < r) (n : ℕ) :
    margin d r (n+1) < margin d r n := by
  unfold margin
  apply add_lt_add_right
  apply div_lt_div_of_pos_left hr (by positivity)
  push_cast
  linarith

theorem propagate (d r : ℝ) (hr : 0 < r) (n : ℕ) (A b c X t : ℝ)
    (hA : margin d r n * X ≤ A) (hX : 0 ≤ X)
    (hc : margin d r (n+1) ≤ c)
    (hb : b^2 ≤ (margin d r n - margin d r (n+1)) * (c-margin d r (n+1)) * X) :
    margin d r (n+1) * (X+t^2) ≤ A + 2*b*t + c*t^2 :=
  step _ _ _ _ _ _ _ hA (reserve d r hr n) hX hc hb

/-- Convert componentwise bounds on the *synthesized* border to the
pointwise hypothesis of propagate by Cauchy-Schwarz. -/
theorem border_budget {n : ℕ} (v x u : Fin n → ℝ) (B : ℝ)
    (hu : ∀ i, |v i| ≤ u i) (hB : ∑ i, (u i)^2 ≤ B) :
    (∑ i, v i * x i)^2 ≤ B * ∑ i, (x i)^2 := by
  have hv : ∑ i, (v i)^2 ≤ B := by
    refine le_trans (sum_le_sum ?_) hB
    intro i _
    simpa using pow_le_pow_left₀ (abs_nonneg (v i)) (hu i) 2
  exact (sum_mul_sq_le_sq_mul_sq univ v x).trans
    (mul_le_mul_of_nonneg_right hv (sum_nonneg fun i _ => sq_nonneg _))

/-- Induct along any compatible chain of trial vectors, starting at m.
The budget and diagonal inequalities are obligations at every later step. -/
theorem invariant (d r : ℝ) (hr : 0 < r) (m : ℕ)
    (A X b c t : ℕ → ℝ) (h0 : margin d r m * X m ≤ A m)
    (hX : ∀ n ≥ m, 0 ≤ X n)
    (hnorm : ∀ n ≥ m, X (n+1) = X n + (t n)^2)
    (henergy : ∀ n ≥ m, A (n+1) = A n + 2*b n*t n + c n*(t n)^2)
    (hc : ∀ n ≥ m, margin d r (n+1) ≤ c n)
    (hb : ∀ n ≥ m, (b n)^2 ≤
      (margin d r n - margin d r (n+1)) * (c n-margin d r (n+1)) * X n) :
    ∀ n ≥ m, margin d r n * X n ≤ A n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [hnorm n hn, henergy n hn]
    exact propagate d r hr n _ _ _ _ _ ih (hX n hn) (hc n hn) (hb n hn)

end
end BorderedSensitivity

#print axioms BorderedSensitivity.border
#print axioms BorderedSensitivity.reuse
#print axioms BorderedSensitivity.synthesize
#print axioms BorderedSensitivity.corrected
#print axioms BorderedSensitivity.step
#print axioms BorderedSensitivity.reserve
#print axioms BorderedSensitivity.propagate
#print axioms BorderedSensitivity.border_budget
#print axioms BorderedSensitivity.invariant
#print axioms BorderedSensitivity.readout_bound
