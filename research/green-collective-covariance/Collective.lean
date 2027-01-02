import Mathlib

namespace Collective
noncomputable section
open scoped BigOperators

def excess (a b c : ℝ) := a*c/b^2-1
def second (a b c : ℝ) := a*c/b^2
def third (a b d : ℝ) := a^2*d/b^3
def fourth (a b e : ℝ) := a^3*e/b^4

-- Moment normalizations under the algebraic product tilt.
theorem first_tilt (a b c d : ℝ) (ha : a≠0) (_hb : b≠0) (hc : c≠0) :
    excess b c d = third a b d / (second a b c)^2 - 1 := by
  unfold excess third second
  field_simp

theorem second_tilt (a b c d e : ℝ) (ha : a≠0) (hb : b≠0) (hd : d≠0) :
    excess c d e = second a b c * fourth a b e / (third a b d)^2 - 1 := by
  unfold excess second fourth third
  field_simp

-- If E[X]=1, C,T,U are the second, third and fourth cumulants.
theorem moments_from_cumulants (A B D : ℝ) :
    let C := A-1
    let T := B-3*A+2
    let U := D-4*B+6*A-3-3*C^2
    A=1+C ∧ B=1+3*C+T ∧ D=1+6*C+4*T+3*C^2+U := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem tilt_cumulant (C T : ℝ) (h : 1+C≠0) :
    (1+3*C+T)/(1+C)^2-1 = (C+T-C^2)/(1+C)^2 := by
  field_simp
  ring

-- The complete diagonal slack is affine in the fourth collective cumulant.
def floor4 (A B D0 C g target : ℝ) :=
    B^2/A+target*B*g^2/(C*A^3)-D0

theorem slack_factor (A B D0 C g U target : ℝ)
    (ha : A≠0) (hb : B≠0) (hc : C≠0) (hg : g≠0) :
    C*A^2*(A*(D0+U)-B^2)/(B*g^2)-target =
      (C*A^3/(B*g^2))*(U-floor4 A B D0 C g target) := by
  unfold floor4
  field_simp
  ring

theorem fourth_threshold (A B D0 C g U target : ℝ)
    (ha : 0<A) (hb : 0<B) (hc : 0<C) (hg : g≠0) :
    target < C*A^2*(A*(D0+U)-B^2)/(B*g^2) ↔
      floor4 A B D0 C g target < U := by
  have gain : 0 < C*A^3/(B*g^2) :=
    div_pos (mul_pos hc (pow_pos ha _)) (mul_pos hb (sq_pos_of_ne_zero hg))
  have eq := slack_factor A B D0 C g U target ha.ne' hb.ne' hc.ne' hg
  constructor
  · intro h
    have hpos : 0 < (C*A^3/(B*g^2))*(U-floor4 A B D0 C g target) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right hpos gain.le)
  · intro h
    have hpos := mul_pos gain (sub_pos.mpr h)
    linarith

-- Pair polarization is valid for signed finite weights as well.
theorem signed_pair {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*(x i-x j)^2)/2 =
      (∑ i, w i*(x i)^2)-(∑ i, w i*x i)^2 := by
  have inner (i : ι) :
      (∑ j, w i*w j*(x i-x j)^2) =
      w i*(x i)^2 - 2*(w i*x i)*(∑ j,w j*x j) +
      w i*(∑ j,w j*(x j)^2) := by
    calc
      _ = ∑ j, (w i*(x i)^2*w j - (2*(w i*x i))*(w j*x j)+w i*(w j*(x j)^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
  simp_rw [inner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul]
  ring

#print axioms first_tilt
#print axioms second_tilt
#print axioms moments_from_cumulants
#print axioms tilt_cumulant
#print axioms slack_factor
#print axioms fourth_threshold
#print axioms signed_pair

end
end Collective

namespace Collective
-- Common insertion state, without sign assumptions on the five f's.
theorem shared_slack (a b c d e u v w : ℝ)
    (hb : b≠0) (hc : c≠0) (hd : d≠0) (hv : v≠0)
    (hg : b*d-c^2≠0) :
    (b*d/c^2)*(excess a b c)*(excess c d e)/(excess b c d)^2-u*w/v^2 =
    (v^2*c^2*(a*c-b^2)*(c*e-d^2)-u*w*b*d*(b*d-c^2)^2) /
      (v^2*b*d*(b*d-c^2)^2) := by
  have he (a b c : ℝ) (hb : b≠0) : excess a b c = (a*c-b^2)/b^2 := by
    unfold excess
    field_simp
  rw [he _ _ _ hb, he _ _ _ hd, he _ _ _ hc]
  field_simp
#print axioms shared_slack
end Collective
