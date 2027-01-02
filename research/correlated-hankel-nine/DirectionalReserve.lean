import Mathlib

/-! A direction-dependent refinement of the scalar border budget. -/
namespace DirectionalReserve
open Finset
noncomputable section
set_option autoImplicit false

/-- The exact diagonal reserve bound follows by completing squares separately
in each old direction, not by replacing the reserves by their minimum. -/
theorem step {n : ℕ} (w v x : Fin n → ℝ) (A c d t : ℝ)
    (hw : ∀ i, 0 < w i)
    (hA : ∑ i, (d+w i)*(x i)^2 ≤ A)
    (hb : ∑ i, (v i)^2 / w i ≤ c-d) :
    d * ((∑ i, (x i)^2)+t^2) ≤ A + 2*(∑ i, v i*x i)*t + c*t^2 := by
  have hlocal (i : Fin n) :
      0 ≤ w i*(x i)^2 + 2*(v i*x i)*t + (v i)^2/w i*t^2 := by
    have hsq := mul_nonneg (le_of_lt (hw i)) (sq_nonneg (x i+v i/w i*t))
    have he : w i*(x i+v i/w i*t)^2 =
        w i*(x i)^2 + 2*(v i*x i)*t + (v i)^2/w i*t^2 := by
      field_simp [(hw i).ne']
      ring
    rwa [he] at hsq
  have hs := sum_nonneg (fun i (_ : i ∈ univ) => hlocal i)
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at hs
  have hA' : d*(∑ i, (x i)^2) + ∑ i, w i*(x i)^2 ≤ A := by
    simpa only [add_mul,sum_add_distrib,← mul_sum] using hA
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
  nlinarith only [hs,hA',hb']

/-- Retain a specified portion of every old reserve and a new reserve on the
new direction. This produces a diagonal reserve vector for the next step,
rather than returning only a common scalar margin. -/
theorem transport {n : ℕ} (w keep v x : Fin n → ℝ) (A c d t next : ℝ)
    (hw : ∀ i, 0 < w i-keep i)
    (hA : ∑ i, (d+w i)*(x i)^2 ≤ A)
    (hb : ∑ i, (v i)^2/(w i-keep i) ≤ c-d-next) :
    d * ((∑ i, (x i)^2)+t^2) + (∑ i, keep i*(x i)^2) + next*t^2 ≤
      A + 2*(∑ i, v i*x i)*t + c*t^2 := by
  have hA' : ∑ i, (d+(w i-keep i))*(x i)^2 ≤ A-∑ i, keep i*(x i)^2 := by
    simp only [← add_sub_assoc,sub_mul,sum_sub_distrib]
    linarith only [hA]
  have hb' : ∑ i, (v i)^2/(w i-keep i) ≤ (c-next)-d := by linarith only [hb]
  have h := step (fun i => w i-keep i) v x (A-∑ i, keep i*(x i)^2) (c-next) d t hw hA' hb'
  linarith only [h]

/-- Preserve row-specific diagonal-dominance reserves of an old symmetric
block. The off-diagonal majorants are symmetric and zero on the diagonal. -/
theorem row_reserve {n : ℕ} (g u : Fin n → Fin n → ℝ) (a x : Fin n → ℝ)
    (hus : ∀ i j, u i j = u j i) (huz : ∀ i, u i i = 0)
    (hu : ∀ i j, i ≠ j → |g i j| ≤ u i j)
    (ha : ∀ i, a i + ∑ j, u i j ≤ g i i) :
    ∑ i, a i*(x i)^2 ≤ ∑ i, ∑ j, g i j*x i*x j := by
  have hp (i j : Fin n) :
      (if i=j then g i i*(x i)^2 else 0) -
        u i j*((x i)^2+(x j)^2)/2 ≤ g i j*x i*x j := by
    by_cases hij : i=j
    · subst j
      simp [huz, pow_two, mul_assoc]
    · rw [if_neg hij]
      have h0 : 0 ≤ u i j := (abs_nonneg _).trans (hu i j hij)
      have h1 : |x i*x j| ≤ ((x i)^2+(x j)^2)/2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i|-|x j|), sq_abs (x i), sq_abs (x j)]
      have h2 : |g i j*x i*x j| ≤ u i j * (((x i)^2+(x j)^2)/2) := by
        rw [mul_assoc,abs_mul]
        exact mul_le_mul (hu i j hij) h1 (abs_nonneg _) h0
      linarith [neg_abs_le (g i j*x i*x j)]
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) =>
    sum_le_sum (fun j (_ : j ∈ univ) => hp i j))
  have hfirst : (∑ i, ∑ j, (if i=j then g i i*(x i)^2 else 0)) =
      ∑ i, g i i*(x i)^2 := by
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hsecond : (∑ i, ∑ j, u i j*((x i)^2+(x j)^2)/2) =
      ∑ i, (∑ j, u i j)*(x i)^2 := by
    simp only [mul_add,add_div,sum_add_distrib,← sum_div,← sum_mul]
    have hswap : (∑ i, ∑ j, u i j*(x j)^2) =
        ∑ i, (∑ j, u i j)*(x i)^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [hus j i]
    -- express the second half before combining both sums
    simp only [sum_mul] at *
    rw [hswap]
    ring
  simp only [sum_sub_distrib] at hsum
  rw [hfirst,hsecond] at hsum
  have hdiag := sum_le_sum (fun i (_ : i ∈ univ) =>
    mul_le_mul_of_nonneg_right (ha i) (sq_nonneg (x i)))
  simp only [add_mul,sum_add_distrib] at hdiag
  linarith

/-- A synthesized component bound can be charged against its individual
reserve. There is no interchange of the sum with absolute values before
the individual source contractions. -/
theorem budget {n : ℕ} (w v u : Fin n → ℝ) (B : ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ i, |v i| ≤ u i)
    (hB : ∑ i, (u i)^2/w i ≤ B) :
    ∑ i, (v i)^2/w i ≤ B := by
  refine le_trans (sum_le_sum ?_) hB
  intro i _
  apply div_le_div_of_nonneg_right _ (hw i).le
  simpa using pow_le_pow_left₀ (abs_nonneg (v i)) (hu i) 2

end
end DirectionalReserve
