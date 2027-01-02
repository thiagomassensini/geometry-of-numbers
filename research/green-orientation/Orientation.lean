import Mathlib

namespace GreenOrientation
open Matrix Finset OrderDual
noncomputable section
abbrev Profile := ℕ → ℝ

def entry (a b : Profile) (i j : ℕ) : ℝ :=
  if i/2 ≤ j then (if i%2=0 then b else a) (j-i/2) else 0

def H (a b : Profile) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => entry a b i.val j.val

def prev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1, by omega⟩

def E (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i j => if i.val%2=1 ∧ j=prev i then 1 else 0

theorem unit_det (n : ℕ) : (E n).det = 1 := by
  have ht : (E n).BlockTriangular toDual := by
    intro i j h
    change i < j at h
    have hh : j ≠ prev i := by
      intro he
      have hv := congrArg Fin.val he
      change j.val = i.val - 1 at hv
      omega
    simp [E,h.ne,hh]
  rw [det_of_lowerTriangular _ ht]
  apply prod_eq_one
  intro i _
  have hh : ¬ (i.val%2=1 ∧ i=prev i) := by simp only [Fin.ext_iff,prev]; omega
  simp only [E,Matrix.sub_apply,one_apply_eq,of_apply,if_neg hh,sub_zero]

theorem row_step (a b : Profile) {n : ℕ} (i j : Fin n) :
    (E n * H a b n) i j = entry a b i.val j.val -
      (if i.val%2=1 then entry a b (i.val-1) j.val else 0) := by
  rw [E,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  by_cases h : i.val%2=1 <;> simp [H,h,prev,ite_mul]

theorem shifted (a b c : Profile) (k : ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (h : ∀ t, a (t+1) - b (t+1) = k*c t) (i j : ℕ) :
    entry a b (i+1) (j+1) -
      (if (i+1)%2=1 then entry a b i (j+1) else 0) =
      (if i%2=0 then k else 1) * entry b c i j := by
  rcases Nat.mod_two_eq_zero_or_one i with he|he
  · have eq : (i+1)/2=i/2 := by omega
    simp only [entry,eq,show (i+1)%2=1 by omega,he]
    by_cases hj : i/2 ≤ j
    · rw [show j+1-i/2=j-i/2+1 by omega]
      simp [hj,show i/2 ≤ j+1 by omega,h]
    · simp [hj,show j+1-i/2=0 by omega,ha,hb]
  · have eq : (i+1)/2=i/2+1 := by omega
    simp [entry,eq,show (i+1)%2=0 by omega,he]

def weight (k : ℝ) {n : ℕ} (i : Fin n) := if i.val%2=0 then k else 1

theorem transport (a b c : Profile) (k : ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (h : ∀ t, a (t+1) - b (t+1) = k*c t) (n : ℕ) :
    (H a b (n+1)).det = (∏ i : Fin n, weight k i) * (H b c n).det := by
  let M := E (n+1) * H a b (n+1)
  have first (i : Fin (n+1)) (hi : i ≠ 0) : M i 0 = 0 := by
    have hn : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
    dsimp only [M]
    rw [row_step]
    by_cases ho : i.val=1
    · simp [entry,ho,ha,hb]
    · simp [entry,show ¬ i.val/2 ≤ 0 by omega]
      intro he hl
      omega
  have sub : M.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n => weight k i * H b c n i j := by
    ext i j
    simp only [M,submatrix_apply,row_step,Fin.val_succ,Nat.add_sub_cancel,of_apply,weight]
    exact shifted a b c k ha hb h i.val j.val
  have top : M 0 0 = 1 := by simp [M,row_step,entry,hb]
  have he : M.det = (H a b (n+1)).det := by simp only [M,det_mul,unit_det,one_mul]
  rw [← he,det_succ_column_zero,Finset.sum_eq_single 0]
  · simp [top,Fin.succAbove_zero,sub,Matrix.det_mul_column]
  · intro i _ hi
    simp [first i hi]
  · simp

def Oriented (a b : Profile) := ∀ n : ℕ, 0 < (H a b n).det

theorem anchor (a b : Profile) (ha : a 0 = 1) (hb : b 0 = 1) :
    (H a b 2).det = a 1 - b 1 := by
  rw [Matrix.det_fin_two]
  norm_num [H,entry,ha,hb]

theorem positive_step (a b c : Profile) (k : ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (h : ∀ t, a (t+1) - b (t+1) = k*c t) (hk : 0 < k) (n : ℕ) :
    0 < (H a b (n+1)).det ↔ 0 < (H b c n).det := by
  rw [transport a b c k ha hb h]
  have hp : 0 < ∏ i : Fin n, weight k i := by
    apply prod_pos
    intro i _
    unfold weight
    split <;> positivity
  exact mul_pos_iff_of_pos_left hp

theorem invariant (a b c : Profile) (k : ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hc : c 0 = 1) (h : ∀ t, a (t+1) - b (t+1) = k*c t) :
    Oriented a b ↔ 0 < k ∧ Oriented b c := by
  constructor
  · intro ho
    have ht := ho 2
    rw [anchor a b ha hb] at ht
    have hk : 0 < k := by simpa [h 0,hc] using ht
    exact ⟨hk, fun n => (positive_step a b c k ha hb h hk n).mp (ho (n+1))⟩
  · rintro ⟨hk,ho⟩ (_|n)
    · simp
    · exact (positive_step a b c k ha hb h hk n).mpr (ho n)

/-- The top right cofactor apart from its checkerboard sign. -/
theorem cofactor (a b : Profile) (ha : a 0 = 1) (n : ℕ) :
    ((H a b (n+2)).submatrix Fin.succ (Fin.last (n+1)).succAbove).det =
      (H a b n).det := by
  let M := (H a b (n+2)).submatrix Fin.succ (Fin.castSucc : Fin (n+1) → Fin (n+2))
  have sub : M.submatrix Fin.succ Fin.succ = H a b n := by
    ext i j
    simp [M,H,entry,show (i.val+1+1)/2=i.val/2+1 by omega,
      show (i.val+1+1)%2=i.val%2 by omega]
  have first (i : Fin (n+1)) (hi : i ≠ 0) : M i 0 = 0 := by
    have hn : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
    simp [M,H,entry,show ¬(i.val+1)/2 ≤ 0 by omega]
  have top : M 0 0 = 1 := by simp [M,H,entry,ha]
  have hlast : (Fin.last (n+1)).succAbove = Fin.castSucc := by
    funext i
    simp
  rw [hlast]
  change M.det = _
  rw [det_succ_column_zero,Finset.sum_eq_single 0]
  · simp [top, Fin.succAbove_zero,sub]
  · intro i _ hi
    simp [first i hi]
  · simp

/-- Change only the terminal entry of the first row. -/
theorem terminal (a b : Profile) (ha : a 0 = 1) (n : ℕ) (δ : ℝ)
    (G : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (hg : ∀ i j, G i j = H a b (n+2) i j +
      if i=0 ∧ j=Fin.last (n+1) then δ else 0) :
    G.det - (H a b (n+2)).det = (-1:ℝ)^(n+1)*δ*(H a b n).det := by
  have eq (j : Fin (n+2)) : G.submatrix Fin.succ j.succAbove =
      (H a b (n+2)).submatrix Fin.succ j.succAbove := by
    ext i l
    simp [hg]
  rw [det_succ_row_zero,det_succ_row_zero (H a b (n+2)),← sum_sub_distrib,
    sum_eq_single (Fin.last (n+1))]
  · rw [eq,cofactor a b ha,hg]
    simp only [Fin.val_last,and_self,if_true]
    ring
  · intro i _ hi
    simp [eq,hg,hi]
  · simp

theorem two_weights (k : ℝ) (n : ℕ) :
    (∏ i : Fin (n+2), weight k i) = k * ∏ i : Fin n, weight k i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have eq (i : Fin n) : weight k i.succ.succ = weight k i := by
    simp [weight,show (i.val+1+1)%2=i.val%2 by omega]
  simp only [eq]
  simp [weight]

/-- Division-free terminal test. Profiles are required through L-1 only.
The final mass w L does not serve as a normalizing denominator. -/
theorem mass_test (P : ℕ → Profile) (w k : ℕ → ℝ) (L : ℕ)
    (norm : ∀ j, j < L → P j 0 = 1)
    (slope : ∀ j, j+2 ≤ L → (P j 1 - P (j+1) 1)*w (j+1) = w (j+2))
    (ratio : ∀ j, j+2 < L → k j*w (j+1) = w (j+2))
    (step : ∀ j, j+2 < L → ∀ t, P j (t+1)-P (j+1) (t+1) = k j*P (j+2) t)
    (n j : ℕ) (hn : j+n+2 ≤ L) :
    (H (P j) (P (j+1)) (n+2)).det * w (j+1) =
    (H (P j) (P (j+1)) n).det * w (j+n+2) := by
  induction n generalizing j with
  | zero =>
    rw [anchor _ _ (norm j (by omega)) (norm (j+1) (by omega)),slope j (by omega)]
    simp
  | succ n ih =>
    have hj : j+2 < L := by omega
    have tr := transport _ _ _ _ (norm j (by omega)) (norm (j+1) (by omega)) (step j hj)
    rw [tr (n+2),tr n,two_weights,show j+n.succ+2=j+1+n+2 by omega]
    have ih' := ih (j+1) (by omega)
    rw [← ratio j hj] at ih'
    linear_combination (∏ i : Fin n, weight (k j) i) * ih'


/-- The domain itself guarantees that the normalized successor exists. -/
theorem successor (a b : Profile) (ha : a 0 = 1) (hb : b 0 = 1)
    (ho : Oriented a b) :
    0 < a 1-b 1 ∧ ∃ c : Profile, c 0 = 1 ∧ Oriented b c ∧
      ∀ t, a (t+1)-b (t+1) = (a 1-b 1)*c t := by
  have h := ho 2
  rw [anchor a b ha hb] at h
  let c : Profile := fun t => (a (t+1)-b (t+1))/(a 1-b 1)
  have hc : c 0 = 1 := div_self h.ne'
  have hr (t : ℕ) : a (t+1)-b (t+1) = (a 1-b 1)*c t :=
    (mul_div_cancel₀ _ h.ne').symm
  exact ⟨h,c,hc,((invariant a b c _ ha hb hc hr).mp ho).2,hr⟩

/-- At the last order it suffices to know the two old masses.
Here x and y are raw coefficients of W_j(-x) and W_{j+1}(-x). -/
theorem raw_to_slope (x y u v next : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : next = v/u*x-y) : (x/u-y/v)*v = next := by
  rw [h]
  field_simp

end
end GreenOrientation
#print axioms GreenOrientation.unit_det
#print axioms GreenOrientation.row_step
#print axioms GreenOrientation.shifted
#print axioms GreenOrientation.transport
#print axioms GreenOrientation.anchor
#print axioms GreenOrientation.positive_step
#print axioms GreenOrientation.invariant
#print axioms GreenOrientation.cofactor
#print axioms GreenOrientation.terminal
#print axioms GreenOrientation.two_weights
#print axioms GreenOrientation.mass_test
#print axioms GreenOrientation.successor
#print axioms GreenOrientation.raw_to_slope
