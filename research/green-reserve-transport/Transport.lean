import Mathlib
namespace ReserveFlow
noncomputable section

def ratio (a b c : ℝ) := a*c/b^2
def bend (x y z : ℝ) := (x-1)*(z-1)/(y-1)^2

-- Three neighboring condensation equations, with the full mixed product.
theorem flow (a b c d e u v w l m r : ℝ)
    (hl : l*u = a*c-b^2) (hm : m*v = b*d-c^2) (hr : r*w = c*e-d^2)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hn : m ≠ 0) :
    ratio l m r = (ratio b c d)^2 / ratio u v w *
      bend (ratio a b c) (ratio b c d) (ratio c d e) := by
  have h1 : ratio a b c - 1 = (a*c-b^2)/b^2 := by unfold ratio; field_simp
  have h2 : ratio b c d - 1 = (b*d-c^2)/c^2 := by unfold ratio; field_simp
  have h3 : ratio c d e - 1 = (c*e-d^2)/d^2 := by unfold ratio; field_simp
  unfold bend
  rw [h1,h2,h3,← hl,← hm,← hr]
  unfold ratio
  field_simp

theorem speed (p y z k : ℝ) (hp : 0 < p) (hy : 0 < y)
    (hz : z = y^2 / p * k) : z/y = y/p*k := by
  rw [hz]
  field_simp

theorem threshold (p y z k : ℝ) (hp : 0 < p) (hy : 0 < y)
    (hz : z = y^2 / p * k) : y < z ↔ p < y*k := by
  rw [hz, div_mul_eq_mul_div, lt_div_iff₀ hp, sq, mul_assoc]
  exact mul_lt_mul_iff_right₀ hy

-- The first diagonal ratio is the source value since R(0,s)=1.
theorem trajectory (V K : ℕ → ℝ) (step : ∀ j, V (j+1) = V j * K j) (n : ℕ) :
    V n = V 0 * ∏ j ∈ Finset.range n, K j := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, Finset.prod_range_succ, mul_assoc]

theorem propagate (R K : ℕ → ℝ) (step : ∀ n, R (n+2) = R (n+1)^2 / R n * K n) (h : R 0 = 1) (init : 1 < R 1)
    (pay : ∀ n, 1 < R (n+1) → 0 < R n → R n < R (n+1) * K n)
    (n : ℕ) : 1 < R (n+1) := by
  suffices 0 < R n ∧ 1 < R (n+1) from this.2
  induction n with
  | zero => exact ⟨by rw [h]; norm_num, init⟩
  | succ n ih =>
    have hy := lt_trans zero_lt_one ih.2
    refine ⟨hy, lt_trans ih.2 ?_⟩
    exact (threshold _ _ _ _ ih.1 hy (step n)).mpr (pay n ih.2 ih.1)

#print axioms flow
-- A source-side bound on the loss keeps a fraction of the old speed excess.
theorem retained (V K α : ℝ) (hv : 0 < V)
    (cost : 1-K ≤ α*(1-1/V)) :
    (1-α)*(V-1) ≤ V*K-1 := by
  have hh := mul_le_mul_of_nonneg_left cost hv.le
  have h : V * (α*(1-1/V)) = α*(V-1) := by field_simp
  rw [h] at hh
  linarith

theorem survival (V K : ℕ → ℝ) (α : ℝ) (ha : α < 1)
    (init : 1 < V 0) (step : ∀ j, V (j+1) = V j * K j)
    (cost : ∀ j, 1 < V j → 1-K j ≤ α*(1-1/V j))
    (n : ℕ) : (1-α)^n*(V 0-1) ≤ V n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 < V n := sub_pos.mp (lt_of_lt_of_le
      (mul_pos (pow_pos (sub_pos.mpr ha) n) (sub_pos.mpr init)) ih)
    rw [pow_succ', mul_assoc, step]
    exact le_trans (mul_le_mul_of_nonneg_left ih (sub_pos.mpr ha).le)
      (retained _ _ _ (lt_trans zero_lt_one h) (cost n h))

#print axioms retained
#print axioms survival
#print axioms speed
#print axioms threshold
#print axioms trajectory
#print axioms propagate
end
end ReserveFlow
