import EightEvaluation
namespace CarryEighth
open CarryIntegralCertificate CarrySelfAdjointOperator CarryCriticalSource
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The common coefficient perturbation is not independently duplicated at each
moment. The linear sensitivity is contracted with the entire readout first. -/
def weightedMoment (w : ℕ → ℚ) : ℝ :=
  ∑ n ∈ Finset.range 16, (w n : ℝ) * h n

def weightedReference (w : ℕ → ℚ) : ℝ :=
  ∑ n ∈ Finset.range 16, (w n : ℝ) * (refH n : ℝ)

def weightedDerivative (w : ℕ → ℚ) (j : ℕ) : ℝ :=
  ∑ n ∈ Finset.range 16, (w n : ℝ) * (derivC n j : ℝ)

def weightedResidual (w : ℕ → ℚ) : ℝ :=
  ∑ n ∈ Finset.range 16, (w n : ℝ) * (h n - (refH n : ℝ) - linearVariation n)

theorem weighted_readout_identity (w : ℕ → ℚ) :
    weightedMoment w = weightedReference w +
      (∑ j ∈ Finset.range 17, weightedDerivative w j * coefficientError j) +
      weightedResidual w := by
  have hl : (∑ n ∈ Finset.range 16, (w n : ℝ) * linearVariation n) =
      ∑ j ∈ Finset.range 17, weightedDerivative w j * coefficientError j := by
    simp only [linearVariation,weightedDerivative,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [← hl]
  simp only [weightedMoment,weightedReference,weightedResidual,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

def weightedReferenceBox (w : ℕ → ℚ) : Box :=
  Box.sum (fun n => (Box.ofRat (w n)).mul (Box.ofRat (refH n))) 16

def weightedDerivativeBox (w : ℕ → ℚ) (j : ℕ) : Box :=
  Box.sum (fun n => (Box.ofRat (w n)).mul (Box.ofRat (derivC n j))) 16

def weightedResidualBox (w : ℕ → ℚ) : Box :=
  Box.sum (fun n => (Box.ofRat (w n)).mul (nonlinearRemainderBox n)) 16

def weightedReadoutBox (w : ℕ → ℚ) : Box :=
  ((weightedReferenceBox w).add
    (Box.sum (fun j => (weightedDerivativeBox w j).mul (coefficientErrorBox j)) 17)).add
    (weightedResidualBox w)

theorem mem_weightedReadoutBox (w : ℕ → ℚ) :
    (weightedReadoutBox w).Mem (weightedMoment w) := by
  have hr : (weightedReferenceBox w).Mem (weightedReference w) :=
    mem_sum _ _ 16 (fun n _ => mem_mul (mem_ofRat _) (mem_ofRat _))
  have hd (j : ℕ) : (weightedDerivativeBox w j).Mem (weightedDerivative w j) :=
    mem_sum _ _ 16 (fun n _ => mem_mul (mem_ofRat _) (mem_ofRat _))
  have he : (weightedResidualBox w).Mem (weightedResidual w) :=
    mem_sum _ _ 16 (fun n hn => mem_mul (mem_ofRat _) (mem_nonlinearRemainderBox n hn))
  rw [weighted_readout_identity]
  exact mem_add (mem_add hr (mem_sum _ _ 17 (fun j _ => mem_mul (hd j) (mem_coefficientErrorBox j)))) he

end
end CarryEighth
