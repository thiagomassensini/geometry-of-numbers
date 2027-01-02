import Mathlib

open Matrix
namespace ConnectedReserve
noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (B : Matrix m (Fin 2) ℝ)
    (C : Matrix (Fin 2) m ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)

def border (i j : Fin 2) : ℝ :=
  (fromBlocks A (Matrix.of fun k (_ : Fin 1) => B k j)
    (Matrix.of fun (_ : Fin 1) k => C i k)
    (Matrix.of fun (_ _ : Fin 1) => D i j)).det

theorem single [Invertible A] (i j : Fin 2) :
    border A B C D i j = A.det * (D - C * ⅟A * B) i j := by
  rw [border, det_fromBlocks₁₁, det_fin_one]
  simp [Matrix.mul_apply]

theorem condensation [Invertible A] :
    (fromBlocks A B C D).det * A.det =
    border A B C D 0 0 * border A B C D 1 1 -
    border A B C D 0 1 * border A B C D 1 0 := by
  rw [det_fromBlocks₁₁, det_fin_two]
  simp only [single]
  ring

theorem orientation [Invertible A] (ha : 0 < A.det) :
    0 < (fromBlocks A B C D).det ↔
    border A B C D 0 1 * border A B C D 1 0 <
    border A B C D 0 0 * border A B C D 1 1 := by
  rw [← mul_pos_iff_of_pos_right ha, condensation, sub_pos]

def gap (x y z : ℝ) := x*z-y^2
def triple (a b c d e : ℝ) := (!![a,b,c; b,c,d; c,d,e] : Matrix (Fin 3) (Fin 3) ℝ).det

theorem second (a b c d e : ℝ) :
    triple a b c d e * c = gap (gap a b c) (gap b c d) (gap c d e) := by
  simp [triple, gap, det_fin_three]
  ring

theorem defect (x y z dx dy dz : ℝ) :
    gap (x+dx) (y+dy) (z+dz) - gap x y z =
      x*dz + z*dx - 2*y*dy + gap dx dy dz := by
  unfold gap
  ring

#print axioms single
#print axioms condensation
#print axioms orientation
#print axioms second
#print axioms defect
def h0 : ℝ := 149999/200000
def h1 : ℝ := 2499800003/120000000000
def h2 : ℝ := 49991500299997/24000000000000000
def h3 : ℝ := 21243800377991600063/100800000000000000000000
def h4 : ℝ := 3873272658994172594499433/181440000000000000000000000000
def h5 : ℝ := 863203970179011197711752606237/399168000000000000000000000000000000
theorem obstruction :
    0 < h0 ∧
    0 < h1 ∧
    0 < h2 ∧
    0 < h3 ∧
    0 < h4 ∧
    0 < h5 ∧
    0 < gap h0 h1 h2 ∧
    0 < gap h1 h2 h3 ∧
    0 < gap h2 h3 h4 ∧
    0 < gap h3 h4 h5 ∧
    0 < triple h0 h1 h2 h3 h4 ∧ triple h1 h2 h3 h4 h5 < 0 := by
  have p : 0 < h2 := by norm_num [h2]
  have q : 0 < h3 := by norm_num [h3]
  have a : 0 < triple h0 h1 h2 h3 h4 := by
    rw [← mul_pos_iff_of_pos_right p, second]
    norm_num [gap, h0, h1, h2, h3, h4]
  have b : triple h1 h2 h3 h4 h5 < 0 := by
    by_contra! hn
    have ht := mul_nonneg hn q.le
    rw [second] at ht
    norm_num [gap, h1, h2, h3, h4, h5] at ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a, b⟩
  all_goals norm_num [gap, h0, h1, h2, h3, h4, h5]
#print axioms obstruction

-- Coefficients of 1-p+p cosh(√z), with the Gaussian log derivative removed.
def coeff (k : ℕ) : ℝ :=
  if k = 0 then 1 else (49999/100000 : ℝ) / (2*k).factorial

def jet (i : ℕ) : ℝ :=
  match i with
  | 0 => h0 - 1/2
  | 1 => -h1
  | 2 => h2
  | 3 => -h3
  | 4 => h4
  | 5 => -h5
  | _ => 0

theorem quotient (k : ℕ) (hk : k ≤ 5) :
    ∑ i ∈ Finset.range (k+1), coeff (k-i) * jet i =
      (k+1 : ℝ) * coeff (k+1) := by
  interval_cases k <;>
    norm_num [Finset.sum_range_succ, coeff, jet, Nat.factorial, h0, h1, h2, h3, h4, h5]

#print axioms quotient
end
end ConnectedReserve
