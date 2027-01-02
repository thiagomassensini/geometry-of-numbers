import EightTrial
namespace CarryEighth
open CarryIntegralCertificate CarrySelfAdjointOperator CarryCriticalSource
open GeometryOfNumbers.Analysis
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

theorem trialMatrix_identity (s : Fin 2) :
    (fun i j : Fin 8 => trialPairing s i.val j.val) =
      (trialMatrix s)ᵀ * sourceMomentMatrix h s.val 8 * trialMatrix s := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,trialMatrix,sourceMomentMatrix,
    Finset.sum_mul,trialPairing]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun b => ∑ a : Fin 8,
    (trialCoefficient s a.val i.val:ℝ)*h (a.val+b+s.val)*(trialCoefficient s b j.val:ℝ)) 8]
  apply Finset.sum_congr rfl
  intro b _
  exact (Fin.sum_univ_eq_sum_range (fun a =>
    (trialCoefficient s a i.val:ℝ)*h (a+b+s.val)*(trialCoefficient s b j.val:ℝ)) 8).symm

theorem trialMatrix_det_pos (s : Fin 2) : 0 < (trialMatrix s).det := by
  have ht : (trialMatrix s).BlockTriangular id := by
    intro i j hij
    change (trialCoefficient s i.val j.val:ℝ) = 0
    rw [trial_upper_check s i j hij]
    norm_num
  rw [Matrix.det_of_upperTriangular ht]
  apply Finset.prod_pos
  intro i _
  change (0:ℝ) < (trialCoefficient s i.val i.val:ℝ)
  exact_mod_cast trial_diagonal_check s i

def trialRemainderBox (s : Fin 2) : ℕ → ℕ → ℕ → Box
  | 0,i,j => trialPairingBox s i j
  | r+1,i,j => (trialRemainderBox s r i j).add
      (((trialRemainderBox s r i r).mul (trialRemainderBox s r r j)).div
        (trialRemainderBox s r r r)).neg

theorem mem_trialRemainderBox (s : Fin 2) (r i j : ℕ) (hr : r≤8) (hi : i<8) (hj : j<8) :
    (trialRemainderBox s r i j).Mem (carryPairingRemainder (trialPairing s) r i j) := by
  induction r generalizing i j with
  | zero => exact mem_trialPairingBox s i j hi hj
  | succ r ih =>
      exact mem_add (ih i j (by omega) hi hj)
        (mem_neg (mem_div (mem_mul (ih i r (by omega) hi (by omega))
          (ih r j (by omega) (by omega) hj)) (ih r r (by omega) (by omega) (by omega))))

theorem trial_eight_rectangle_check :
    ∀ (s : Fin 2) (r : Fin 8), (trialRemainderBox s r.val r.val r.val).positive = true := by
  decide +kernel

theorem trial_eight_pivots_pos (s : Fin 2) (r : ℕ) (hr : r<8) :
    0 < carryPairingPivot (trialPairing s) r :=
  pos_of_mem (mem_trialRemainderBox s r r r (by omega) hr hr) (trial_eight_rectangle_check s ⟨r,hr⟩)

theorem trial_eight_posDef (s : Fin 2) : Matrix.PosDef (fun i j : Fin 8 => trialPairing s i.val j.val) :=
  carryPairingCholesky_posDef (trialPairing_symm s) 8 (trial_eight_pivots_pos s)

theorem source_eight_posDef (s : Fin 2) : (sourceMomentMatrix h s.val 8).PosDef := by
  have hg := trial_eight_posDef s
  rw [trialMatrix_identity] at hg
  have hd : IsUnit (trialMatrix s).det := isUnit_iff_ne_zero.mpr (trialMatrix_det_pos s).ne'
  letI := Matrix.invertibleOfIsUnitDet (trialMatrix s) hd
  have hc := hg.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_invertible ((trialMatrix s)⁻¹))
  have he : ((trialMatrix s)⁻¹)ᵀ *
      ((trialMatrix s)ᵀ * sourceMomentMatrix h s.val 8 * trialMatrix s) * (trialMatrix s)⁻¹ =
        sourceMomentMatrix h s.val 8 := by
    calc
      _ = (trialMatrix s*(trialMatrix s)⁻¹)ᵀ * sourceMomentMatrix h s.val 8 *
          (trialMatrix s*(trialMatrix s)⁻¹) := by
            simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_inv_of_invertible]; simp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,he] at hc
  exact hc

theorem eighth_pivot_pos (s : Fin 2) : 0 < sourceMomentSchur h s.val 7 := by
  fin_cases s
  · exact (sourceMomentMatrix_succ_posDef_iff h 0 7 CarrySeventhEven.even_source_seven_posDef).mp (source_eight_posDef 0)
  · exact (sourceMomentMatrix_succ_posDef_iff h 1 7 CarrySeventhOddCentered.odd_source_seven_posDef).mp (source_eight_posDef 1)
end
end CarryEighth
