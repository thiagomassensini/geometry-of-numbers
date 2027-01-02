import Mathlib

namespace CarryDisplacement

open Matrix

variable {n k m : ℕ}

-- Elimination preserves the displacement whenever the eliminated
-- directions account for the entire commutator of the two shifts.
theorem schur_displacement
    (H Z : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin k) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin k) (Fin m) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ)
    (hH : H.transpose = H)
    (hz : L.transpose * H * P.transpose = 0)
    (hc : P * Z = W * P + E * L.transpose) :
    W * (P * H * P.transpose) - (P * H * P.transpose) * W.transpose =
      P * (Z * H - H * Z.transpose) * P.transpose := by
  have hl : P * Z * H * P.transpose = W * (P * H * P.transpose) := by
    rw [hc, Matrix.add_mul, Matrix.add_mul]
    have he : E * L.transpose * H * P.transpose = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc L.transpose H P.transpose, hz, Matrix.mul_zero]
    rw [he, add_zero]
    simp only [Matrix.mul_assoc]
  have hr := congrArg Matrix.transpose hl
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH] at hr
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc] at hr hl ⊢
  rw [hl, ← hr]

-- The two outer products are transported together, with no sign estimate.
theorem generators_transport
    (P : Matrix (Fin k) (Fin n) ℝ)
    (g b : Matrix (Fin n) (Fin 1) ℝ) :
    P * (g * b.transpose - b * g.transpose) * P.transpose =
      (P * g) * (P * b).transpose - (P * b) * (P * g).transpose := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]

-- The transformed shift must be intertwined with the change of reference.
theorem congruence_displacement
    (S Z B T : Matrix (Fin k) (Fin k) ℝ)
    (h : T * B = B * Z) :
    T * (B * S * B.transpose) - (B * S * B.transpose) * T.transpose =
      B * (Z * S - S * Z.transpose) * B.transpose := by
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul] at ht
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T B, h, Matrix.mul_assoc, ← ht]

-- The bottom right anchor is not determined by the two generators.
theorem displacement_anchor_nonunique :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S ≠ 0 ∧
      let Z : Matrix (Fin 2) (Fin 2) ℝ :=
        fun i j => if i = 1 ∧ j = 0 then 1 else 0
      Z * S - S * Z.transpose = 0 := by
  refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num at h'
  · dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]

-- Entry-level cancellation for the ordinary lower shift of a Hankel array.
theorem hankel_entry (h : ℕ → ℝ) (i j : ℕ) :
    (if i = 0 then 0 else h (i-1+j)) -
      (if j = 0 then 0 else h (i+(j-1))) =
    (if j = 0 ∧ i ≠ 0 then h (i-1) else 0) -
      (if i = 0 ∧ j ≠ 0 then h (j-1) else 0) := by
  cases i <;> cases j <;> simp [Nat.add_comm, Nat.add_left_comm]

#print axioms hankel_entry
#print axioms schur_displacement
#print axioms generators_transport
#print axioms congruence_displacement
#print axioms displacement_anchor_nonunique

end CarryDisplacement
