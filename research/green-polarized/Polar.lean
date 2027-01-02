import Orientation

open Matrix MeasureTheory GreenOrientation
namespace Polar
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem integrateRows {n : ℕ} (R : Fin n → Fin n → X → ℝ)
    (h : ∀ i j, Integrable (R i j) μ) :
    (∫ x : Fin n → X, (Matrix.of fun i j => R i j (x i)).det
      ∂Measure.pi (fun _ => μ)) =
    (Matrix.of fun i j => ∫ x, R i j x ∂μ).det := by
  conv_lhs => arg 2; ext x; rw [← det_transpose, det_apply']
  rw [← det_transpose, det_apply', integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    exact congrArg (_ * ·) (integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => μ) (fun i => R i (σ i)))
  · intro σ _
    exact (Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun i => R i (σ i)) (fun i => h i (σ i))).const_mul _

def slope (a : Profile) : Profile := fun k => (k+1 : ℝ) * a (k+1)
def normP (a : Profile) : Profile := fun k => a k / a 0

theorem scale (n : ℕ) (a b : Profile) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    (H a b n).det = (∏ i : Fin n, if i.val%2=0 then b 0 else a 0) *
      (H (normP a) (normP b) n).det := by
  rw [← det_mul_column]
  congr 1
  ext i j
  by_cases p : i.val%2=0 <;> by_cases q : i.val/2 ≤ j.val <;>
    simp [H, entry, p, q, normP] <;> field_simp

theorem polarized (n : ℕ) (K : X → Profile) (h : ∀ k, Integrable (fun x => K x k) μ)
    (a : Profile) (ha : ∀ k, (∫ x, K x k ∂μ) = a k)
    (h0 : a 0 ≠ 0) (h1 : slope a 0 ≠ 0) :
    (∫ x : Fin n → X, (Matrix.of fun i j : Fin n =>
      H (K (x i)) (slope (K (x i))) n i j).det ∂Measure.pi (fun _ => μ)) =
    (∏ i : Fin n, if i.val%2=0 then slope a 0 else a 0) *
      (H (normP a) (normP (slope a)) n).det := by
  rw [← scale n a (slope a) h0 h1, integrateRows μ
    (fun i j : Fin n => fun x => H (K x) (slope (K x)) n i j)]
  · congr 1
    ext i j
    by_cases p : i.val%2=0 <;> by_cases q : i.val/2 ≤ j.val <;>
      simp [H, entry, p, q, slope, integral_const_mul, ha]
  · intro i j
    by_cases p : i.val%2=0 <;> by_cases q : i.val/2 ≤ j.val <;>
      simp [H, entry, p, q, slope, h, Integrable.const_mul]

def theta : Option ℝ → Profile
  | none => fun k => if k = 0 then 1/2 else 0
  | some u => fun k => match k with
    | 0 => -1/4
    | j+1 => u^(2*j) / (2*j).factorial - u^(2*j+2) / (4 * ((2*j+2).factorial : ℝ))

def pair (x y : Option ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 2 =>
    let a := theta (if i = 0 then x else y)
    H a (slope a) 2 i j).det

theorem bulk (x y : ℝ) :
    (pair (some x) (some y) + pair (some y) (some x))/2 =
    1 + x^2*y^2/64 - (x^4+y^4)/384 := by
  norm_num [pair, det_fin_two, H, entry, theta, slope, Nat.factorial]
  ring

theorem mixed (y : ℝ) :
    (pair none (some y) + pair (some y) none)/2 = -(y^2-y^4/48)/4 := by
  norm_num [pair, det_fin_two, H, entry, theta, slope, Nat.factorial]
  ring

#print axioms integrateRows
theorem signs :
    0 < (pair (some 1) (some 1) + pair (some 1) (some 1))/2 ∧
    (pair (some 1) (some 6) + pair (some 6) (some 1))/2 < 0 ∧
    (pair none (some 1) + pair (some 1) none)/2 < 0 := by
  rw [bulk, bulk, mixed]
  norm_num

theorem balance (a : Profile) (t u v : ℝ)
    (h0 : a 0 = 1/2-t/4) (h1 : a 1 = t-u/8) (h2 : a 2 = u/2-v/96) :
    (H a (slope a) 2).det = t^2 + u^2/64 - t*v/192 - (u-v/48)/2 := by
  norm_num [det_fin_two, H, entry, slope, h0, h1, h2]
  ring

#print axioms signs
#print axioms balance
#print axioms scale
#print axioms polarized
#print axioms bulk
#print axioms mixed

def evenKernel (x : ℝ) : Profile := fun k => x^(2*k) / (2*k).factorial

def smoothPair (x y : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 2 =>
    let a := evenKernel (if i = 0 then x else y)
    H a (slope a) 2 i j).det

theorem smoothBulk (x y : ℝ) :
    (smoothPair x y + smoothPair y x)/2 =
    x^2*y^2/4 - (x^4+y^4)/24 := by
  norm_num [smoothPair, det_fin_two, H, entry, evenKernel, slope, Nat.factorial]
  ring

theorem cumulant (a : Profile) (m : Profile)
    (ha : ∀ k, a k = m (2*k) / (2*k).factorial) :
    12 * (H a (slope a) 2).det = 3*(m 2)^2 - m 0 * m 4 := by
  norm_num [det_fin_two, H, entry, slope, ha, Nat.factorial]
  ring

#print axioms smoothBulk
#print axioms cumulant
end
end Polar
