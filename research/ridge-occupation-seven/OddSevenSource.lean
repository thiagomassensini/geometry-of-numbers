import K7ThetaBounds
import SourceCoefficients
namespace CarrySeventhOddCentered
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaTwentyEightBox : Box := Box.finite (265447557728142302620197304013868197163628967426999) (265447557728148526496918701171126497147101251266944)
theorem thetaTwentyEight_check :
    (tabledFullThetaMomentBox 28).contained thetaTwentyEightBox = true := by
  decide +kernel
theorem mem_thetaTwentyEightBox :
    thetaTwentyEightBox.Mem (completedNativeThetaTailMoment 28) :=
  mem_of_contained CarrySeventhOddCanonical.mem_tabledTheta_28 thetaTwentyEight_check

def fourteenthCoefficientBox : Box :=
  (((Box.point 3024).mul CarrySeventhEven.thetaTwentySixBox).add thetaTwentyEightBox.neg).div
    (Box.point (4*(Nat.factorial 28:ℤ)))

theorem source_c14_theta : completedNativeRealEvenCharacteristicCoefficient 14 =
    (3024*completedNativeThetaTailMoment 26-completedNativeThetaTailMoment 28)/
      (4*(Nat.factorial 28:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (13+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta,CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num

theorem mem_fourteenthCoefficientBox :
    fourteenthCoefficientBox.Mem (completedNativeRealEvenCharacteristicCoefficient 14) := by
  rw [source_c14_theta]
  have hx := mem_div
    (mem_add (mem_mul (mem_point 3024) CarrySeventhEven.mem_thetaTwentySixBox)
      (mem_neg mem_thetaTwentyEightBox)) (mem_point (4*(Nat.factorial 28:ℤ)))
  simpa only [fourteenthCoefficientBox,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Nat.reduceMul,sub_eq_add_neg] using hx

def rawCoefficientBox (j : ℕ) : Box :=
  if j=14 then fourteenthCoefficientBox else CarrySeventhEven.coefficientBox j
def coefficientTable : Fin 15 → Box := ![Box.finite (497120778188314109912723091885345245863048918075127389841551) (497120778188314109912816811028653494043658561817310335649112),Box.finite (-11485972157572718767830271432674864492765578220069944824448) (-11485972157572718767450159735502169348187653118962225200592),Box.finite (123452018070318006879272410495558097103870297467866064023) (123452018070318006900425875923367537522247579566499209275),Box.finite (-832355481385527072428722735408119343027479783065762959) (-832355481385527071572498931148175395007790671249294652),Box.finite (3992226551344137165985072650382433488557470246931954) (3992226551344137183418874931974335156479998748040943),Box.finite (-14616025760110960969111644359596377735378555012104) (-14616025760110960755511883540734023058918297027850),Box.finite (42745400455368448689368266010040777593631616537) (42745400455368450463297326986534987800681035790),Box.finite (-103096261346180070943242193595248329506041508) (-103096261346180060165358782542622401220378941),Box.finite (209976980814952849833218383776974878569845) (209976980814952900299057288632956978026574),Box.finite (-367814109550077112105040062988548054648) (-367814109550076922985109822941874903704),Box.finite (562285758732274135415809324851307476) (562285758732274719395989725646592452),Box.finite (-759176013040729020480814103182896) (-759176013040727498419577023160006),Box.finite (914334287902040697607660718680) (914334287902044120104705903979),Box.finite (-990610663324277766099789584) (-990610663324270975979934496),Box.finite (972469343305437295774234) (972469343305449489757122)]
def coefficientBox (j : ℕ) : Box :=
  if hj : j < 15 then coefficientTable ⟨j,hj⟩ else .all
theorem coefficient_checks : ∀ j : Fin 15,
    (rawCoefficientBox j.val).contained (coefficientBox j.val) = true := by
  decide +kernel
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  by_cases hj : j < 15
  · apply mem_of_contained _ (coefficient_checks ⟨j,hj⟩)
    unfold rawCoefficientBox
    split_ifs with h
    · have he : j = 14 := h; subst j; exact mem_fourteenthCoefficientBox
    · exact CarrySeventhEven.mem_coefficientBox j
  · simp [coefficientBox,hj,Box.Mem]
end CarrySeventhOddCentered
