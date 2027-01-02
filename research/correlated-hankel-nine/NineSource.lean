import NineTheta
namespace CarryNinth
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaThirtyFourBox : Box := Box.finite (111570500030169177669348967652268853904205364506695) (111570500030193245431651408342074946726108688495422)
def thetaThirtySixBox : Box := Box.finite (91353372364829917238621180321306952209663499785185) (91353372364876243142751401866215831372602874924025)
theorem thetaThirtyFour_check : (tabledFullThetaMomentBox 34).contained thetaThirtyFourBox = true := by decide +kernel
theorem thetaThirtySix_check : (tabledFullThetaMomentBox 36).contained thetaThirtySixBox = true := by decide +kernel
theorem mem_thetaThirtyFourBox : thetaThirtyFourBox.Mem (completedNativeThetaTailMoment 34) :=
  mem_of_contained (mem_tabledTheta_upto_thirtySix 34 (by omega)) thetaThirtyFour_check
theorem mem_thetaThirtySixBox : thetaThirtySixBox.Mem (completedNativeThetaTailMoment 36) :=
  mem_of_contained mem_tabledTheta_36 thetaThirtySix_check

def rawC17 : Box := (((Box.point 4488).mul CarryEighth.thetaThirtyTwoBox).add thetaThirtyFourBox.neg).neg.div
    (Box.point (4*(Nat.factorial 34:ℤ)))
def rawC18 : Box := (((Box.point 5040).mul thetaThirtyFourBox).add thetaThirtySixBox.neg).div
    (Box.point (4*(Nat.factorial 36:ℤ)))

theorem source_c17 : completedNativeRealEvenCharacteristicCoefficient 17 =
    -(4488*completedNativeThetaTailMoment 32-completedNativeThetaTailMoment 34)/(4*(Nat.factorial 34:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (16+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem source_c18 : completedNativeRealEvenCharacteristicCoefficient 18 =
    (5040*completedNativeThetaTailMoment 34-completedNativeThetaTailMoment 36)/(4*(Nat.factorial 36:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (17+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem mem_rawC17 : rawC17.Mem (completedNativeRealEvenCharacteristicCoefficient 17) := by
  rw [source_c17]
  have hx := mem_div (mem_neg (mem_add (mem_mul (mem_point 4488) CarryEighth.mem_thetaThirtyTwoBox)
    (mem_neg mem_thetaThirtyFourBox))) (mem_point (4*(Nat.factorial 34:ℤ)))
  simpa only [rawC17,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx
theorem mem_rawC18 : rawC18.Mem (completedNativeRealEvenCharacteristicCoefficient 18) := by
  rw [source_c18]
  have hx := mem_div (mem_add (mem_mul (mem_point 5040) mem_thetaThirtyFourBox)
    (mem_neg mem_thetaThirtySixBox)) (mem_point (4*(Nat.factorial 36:ℤ)))
  simpa only [rawC18,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx

def c17Box : Box := Box.finite (-540097046861478) (-540097046861425)
def c18Box : Box := Box.finite (377845465422) (377845465423)
theorem c17_check : rawC17.contained c17Box = true := by decide +kernel
theorem c18_check : rawC18.contained c18Box = true := by decide +kernel
def coefficientBox (j : ℕ) : Box :=
  if j=17 then c17Box else if j=18 then c18Box else CarryEighth.coefficientBox j
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  unfold coefficientBox
  split_ifs with h1 h2
  · subst j; exact mem_of_contained mem_rawC17 c17_check
  · subst j; exact mem_of_contained mem_rawC18 c18_check
  · exact CarryEighth.mem_coefficientBox j
end CarryNinth
