import EightSource

namespace CarryNinth
open CarryIntegralCertificate CarrySelfAdjointOperator Real Set Filter MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem mem_thetaTwentySixBox_available :
    CarrySeventhEven.thetaTwentySixBox.Mem (completedNativeThetaTailMoment 26) :=
  CarrySeventhEven.mem_thetaTwentySixBox

/-- Lightweight extension test of the existing tabled-theta method.
This reuses the same three retained modes, Taylor degree, and omitted-mode bound. -/
theorem mem_tabledTheta_upto_thirtySix (p : ℕ) (hp : p ≤ 36) :
    (tabledFullThetaMomentBox p).Mem (completedNativeThetaTailMoment p) := by
  have hpR : (p : ℝ) ≤ 36 := by exact_mod_cast hp
  have hd0 : 18 ≤ thetaArgument 0 (96/64) := by
    unfold thetaArgument
    have h := Real.add_one_le_exp (96/64 : ℝ)
    have he : Real.exp (2*(96/64 : ℝ)) = Real.exp (96/64)^2 := by
      rw [show 2*(96/64 : ℝ) = 96/64+96/64 by ring, Real.exp_add]
      ring
    rw [he]
    norm_num
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.exp (96/64)-5/2),
      mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg (Real.exp (96/64))),
      mul_nonneg (show 0 ≤ Real.exp (96/64) - 5/2 by linarith) (show 0 ≤ Real.exp (96/64)+5/2 by positivity)]
  have hd1 := thetaArgument_coarse_lower 1 (by norm_num : (0 : ℝ) ≤ 64 / 64)
  have hd2 := thetaArgument_coarse_lower 2 (by norm_num : (0 : ℝ) ≤ 48 / 64)
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hd0 hd1 hd2
  have hm0 := mem_exactFullModeBox (0 : Fin 3) 15 p (by omega)
    (by norm_num [thetaCertificateCellCount]) (by
      norm_num only [Fin.val_zero, thetaCertificateCellCount] at hd0 ⊢
      nlinarith only [hd0, hpR])
  have hm1 := mem_exactFullModeBox (1 : Fin 3) 15 p (by omega)
    (by norm_num [thetaCertificateCellCount]) (by
      norm_num [thetaCertificateCellCount] at hd1 ⊢
      nlinarith only [hd1, hpR])
  have hm2 := mem_exactFullModeBox (2 : Fin 3) 15 p (by omega)
    (by norm_num [thetaCertificateCellCount]) (by
      norm_num [thetaCertificateCellCount] at hd2 ⊢
      nlinarith only [hd2, hpR])
  have hb := integral_weightedOmittedModes_bounds p
  have hr := mem_outer (mem_point 0)
    (mem_rat p.factorial ((10 : ℤ) ^ 20 * 95 ^ (p + 1)))
    (by simpa only [Int.cast_zero] using hb.1) (by
      simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hb.2)
  have hx := mem_add (mem_add (mem_add hm0 hm1) hm2) hr
  rw [completedNativeThetaTailMoment_eq_three_and_remainder p]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [← exactFullThetaMomentBox_eq_tabled]
  exact hx

theorem mem_tabledTheta_36 :
    (tabledFullThetaMomentBox 36).Mem (completedNativeThetaTailMoment 36) :=
  mem_tabledTheta_upto_thirtySix 36 (by omega)

end
end CarryNinth
