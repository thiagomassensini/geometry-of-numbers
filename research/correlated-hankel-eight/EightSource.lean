import EightTheta
namespace CarryEighth
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaThirtyBox : Box := Box.finite (189518847101020218147554612573026706476199847328000) (189518847101028939089464948273626705366784065188238)
def thetaThirtyTwoBox : Box := Box.finite (142141047703146554696331614897290271414290930496382) (142141047703160258287126800928660100549502878347466)
theorem thetaThirty_check : (tabledFullThetaMomentBox 30).contained thetaThirtyBox = true := by decide +kernel
theorem thetaThirtyTwo_check : (tabledFullThetaMomentBox 32).contained thetaThirtyTwoBox = true := by decide +kernel
theorem mem_thetaThirtyBox : thetaThirtyBox.Mem (completedNativeThetaTailMoment 30) :=
  mem_of_contained (mem_tabledTheta_upto_thirtyTwo 30 (by omega)) thetaThirty_check
theorem mem_thetaThirtyTwoBox : thetaThirtyTwoBox.Mem (completedNativeThetaTailMoment 32) :=
  mem_of_contained mem_tabledTheta_32 thetaThirtyTwo_check

def rawC15 : Box := (((Box.point 3480).mul CarrySeventhOddCentered.thetaTwentyEightBox).add thetaThirtyBox.neg).neg.div
    (Box.point (4*(Nat.factorial 30:ℤ)))
def rawC16 : Box := (((Box.point 3968).mul thetaThirtyBox).add thetaThirtyTwoBox.neg).div
    (Box.point (4*(Nat.factorial 32:ℤ)))

theorem source_c15 : completedNativeRealEvenCharacteristicCoefficient 15 =
    -(3480*completedNativeThetaTailMoment 28-completedNativeThetaTailMoment 30)/(4*(Nat.factorial 30:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (14+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem source_c16 : completedNativeRealEvenCharacteristicCoefficient 16 =
    (3968*completedNativeThetaTailMoment 30-completedNativeThetaTailMoment 32)/(4*(Nat.factorial 32:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (15+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem mem_rawC15 : rawC15.Mem (completedNativeRealEvenCharacteristicCoefficient 15) := by
  rw [source_c15]
  have hx := mem_div (mem_neg (mem_add (mem_mul (mem_point 3480) CarrySeventhOddCentered.mem_thetaTwentyEightBox)
    (mem_neg mem_thetaThirtyBox))) (mem_point (4*(Nat.factorial 30:ℤ)))
  simpa only [rawC15,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx
theorem mem_rawC16 : rawC16.Mem (completedNativeRealEvenCharacteristicCoefficient 16) := by
  rw [source_c16]
  have hx := mem_div (mem_add (mem_mul (mem_point 3968) mem_thetaThirtyBox)
    (mem_neg mem_thetaThirtyTwoBox)) (mem_point (4*(Nat.factorial 32:ℤ)))
  simpa only [rawC16,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx

def c15Box : Box := Box.finite (-870459966671779251835) (-870459966671758829989)
def c16Box : Box := Box.finite (714348661117405271) (714348661117438163)
theorem c15_check : rawC15.contained c15Box = true := by decide +kernel
theorem c16_check : rawC16.contained c16Box = true := by decide +kernel
def coefficientBox (j : ℕ) : Box :=
  if j=15 then c15Box else if j=16 then c16Box else CarrySeventhOddCentered.coefficientBox j
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  unfold coefficientBox
  split_ifs with h1 h2
  · subst j; exact mem_of_contained mem_rawC15 c15_check
  · subst j; exact mem_of_contained mem_rawC16 c16_check
  · exact CarrySeventhOddCentered.mem_coefficientBox j
end CarryEighth
