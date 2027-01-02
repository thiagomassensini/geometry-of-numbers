import Mathlib

namespace CarryThetaCurvature
open scoped BigOperators

-- Modal mixing has a nonnegative variance cost, not just a sum of curvatures.
theorem centered_variance {ι : Type*} [Fintype ι]
    (p l : ι → ℝ) (h : ∑ i, p i = 1) (c : ℝ) :
    (∑ i, p i * (l i - c)^2) -
      (∑ i, p i * l i - c)^2 =
    (∑ i, p i * (l i)^2) - (∑ i, p i * l i)^2 := by
  have he : (∑ i, p i * (l i - c)^2) =
      (∑ i, p i * (l i)^2) - 2*c*(∑ i, p i*l i) + c^2 := by
    calc
      _ = ∑ i, (p i * (l i)^2 - (2*c)*(p i*l i) + c^2*p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_one]
  rw [he]
  ring

theorem variance_upper {ι : Type*} [Fintype ι]
    (p l : ι → ℝ) (h : ∑ i, p i = 1) (c : ℝ) :
    (∑ i, p i * (l i)^2) - (∑ i, p i * l i)^2 ≤
      ∑ i, p i * (l i-c)^2 := by
  rw [← centered_variance p l h c]
  linarith [sq_nonneg ((∑ i, p i * l i)-c)]

-- Exact linearization of the Gaussian perturbation in the first four jets.
theorem perturbation_second (e : ℝ) :
    let a := 1 - 15*e/8
    let b := (1 - 105*e/8)/4
    let c := (1 - 315*e/8)/32
    b^2-2*a*c = 15*e/16+1575*e^2/256 := by
  dsimp
  ring

theorem perturbation_third (e : ℝ) :
    let a := 1 - 15*e/8
    let b := (1 - 105*e/8)/4
    let c := (1 - 315*e/8)/32
    let d := (1 - 693*e/8)/384
    3*a*b*d-4*a*c^2+b^2*c =
      -3*e/256-3465*e^2/2048-99225*e^3/16384 := by
  dsimp
  ring

-- Reflection at fixed sum; positive square-product side has larger product.
theorem angular_kernel (x y : ℝ) :
    6*x^2*y^2-x^4-y^4 = 8*x^2*y^2-(x^2+y^2)^2 := by ring

#print axioms centered_variance
#print axioms variance_upper
#print axioms perturbation_second
#print axioms perturbation_third
#print axioms angular_kernel
end CarryThetaCurvature

namespace CarryThetaCurvature
theorem third_cumulant (m2 m4 m6 : ℝ) :
    let k2 := m2
    let k4 := m4 - 3*m2^2
    let k6 := m6 - 15*m4*m2 + 30*m2^3
    1440*(m2*m6/480-m4^2/144+m2^2*m4/96) =
      3*k2*k6-10*k4^2 := by
  dsimp
  ring
#print axioms third_cumulant
end CarryThetaCurvature

namespace CarryThetaCurvature
theorem fourth_cumulant (q r t v : ℝ) :
    let b := q/2
    let c := q^2/8+r/24
    let d := q^3/48+q*r/48+t/720
    let e := q^4/384+q^2*r/192+r^2/1152+q*t/1440+v/40320
    1209600*(8*c*e-9*d^2-4*b^2*e+10*b*c*d-4*c^3-2*b^3*d+b^2*c^2)
      = 10*r*v-21*t^2 := by
  dsimp
  ring
#print axioms fourth_cumulant
end CarryThetaCurvature
