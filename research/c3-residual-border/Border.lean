import Residual

namespace ResidualBorder
open Finset
noncomputable section
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ

def gain (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y : V n) : ℝ := 2*f y - B y y

/-- Updating a trial correction uses the complete signed quadratic readout. -/
theorem gain_step (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y d : V n)
    (hs : ∀ u v, B u v = B v u) :
    gain B f (y+d) = gain B f y + 2*(f d-B y d)-B d d := by
  simp only [gain,map_add,LinearMap.add_apply]
  rw [hs d y]
  ring

/-- The correction history can be dropped: the residual functional
has a closed update under a new trial increment. -/
theorem state_residual (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y d : V n) :
    f-B (y+d) = (f-B y)-B d := by
  rw [map_add]
  abel

/-- A posteriori upper bound on the gain for ANY candidate. The prefix
coercivity is supplied independently of the next pivot. -/
theorem upper (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y x e w : V n)
    (hs : ∀ u v, B u v = B v u)
    (hw : ∀ i, 0 < w i)
    (hco : ∀ z : V n, ∑ i, w i*(z i)^2 ≤ B z z)
    (he : ∀ z : V n, f z-B y z = ∑ i, e i*z i) :
    gain B f x ≤ gain B f y + ∑ i, (e i)^2/w i := by
  let d := x-y
  have hx : x = y+d := by simp [d]
  rw [hx,gain_step B f y d hs,he d]
  have h := sum_le_sum (s := univ) (fun i _ => ResidualFlow.step (w i) (e i) (d i) (hw i))
  simp only [sum_neg_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at h
  linarith [hco d]

/-- If the whole remaining block is budgeted, all possible corrections
leave a strictly positive surplus; no inverse or minimizer is required. -/
theorem certify (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y x e w : V n) (c : ℝ)
    (hs : ∀ u v, B u v = B v u)
    (hw : ∀ i, 0 < w i)
    (hco : ∀ z : V n, ∑ i, w i*(z i)^2 ≤ B z z)
    (he : ∀ z : V n, f z-B y z = ∑ i, e i*z i)
    (hbudget : gain B f y + ∑ i, e i^2/w i < c) :
    0 < c - gain B f x := by
  linarith [upper B f y x e w hs hw hco he]

/-- If a solution exists, the trial gain is a lower bound. -/
theorem lower (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (f : V n →ₗ[ℝ] ℝ) (y sol : V n)
    (hs : ∀ u v, B u v = B v u)
    (hsol : ∀ z, f z = B z sol)
    (hp : ∀ z, 0 ≤ B z z) :
    gain B f y ≤ f sol := by
  have h := FrozenReference.quadratic_gap B f 0 y sol hs hsol
  unfold gain
  linarith [hp (y-sol)]

/-- Linear residual propagation preserves head and return after a shared
correction map, before the quadratic remainder is read. -/
theorem residual_split (rh rt ah att : ℝ) :
    (rh+rt)-(ah+att) = (rh-ah)+(rt-att) := by ring

/-- A row of the off-diagonal action transports a weighted component
envelope. D is the diagonal of the receiving direction. -/
theorem row_contract (a e d : V n) (D rho M : ℝ)
    (hd : ∀ i, 0 < d i) (hM : 0 ≤ M)
    (he : ∀ i, |e i| ≤ M*d i)
    (hr : ∑ i, |a i| ≤ rho*D) :
    |∑ i, a i*(e i/d i)| ≤ rho*M*D := by
  calc
    |∑ i, a i*(e i/d i)| ≤ ∑ i, |a i*(e i/d i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| * M := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_div,abs_of_pos (hd i)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hd i)).mpr (he i)) (abs_nonneg _)
    _ = (∑ i, |a i|)*M := by rw [sum_mul]
    _ ≤ rho*D*M := mul_le_mul_of_nonneg_right hr hM
    _ = rho*M*D := by ring

/-- A linear contraction of residual envelopes produces a quadratic
contraction of the corresponding certified cost budget. -/
theorem energy_envelope (e d w : V n) (M : ℝ)
    (hw : ∀ i, 0 < w i)
    (he : ∀ i, |e i| ≤ M*d i) :
    (∑ i, e i^2/w i) ≤ M^2 * ∑ i, d i^2/w i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg (e i)) (he i) (2:ℕ)
  rw [sq_abs,mul_pow] at h
  exact (div_le_div_of_nonneg_right h (hw i).le).trans_eq (by ring)

end
end ResidualBorder
#print axioms ResidualBorder.gain_step
#print axioms ResidualBorder.upper
#print axioms ResidualBorder.certify
#print axioms ResidualBorder.lower
#print axioms ResidualBorder.residual_split
#print axioms ResidualBorder.row_contract
#print axioms ResidualBorder.energy_envelope
#print axioms ResidualBorder.state_residual
