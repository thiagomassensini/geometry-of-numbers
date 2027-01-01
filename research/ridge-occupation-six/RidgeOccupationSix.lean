import CanonicalBoundaryTransfer
import CarrySelfAdjointOperator.C2CutoffOccupation

/-!
# Signed occupation and movable C2 cutoffs

The full-pairing estimate holds at every fixed order without assuming a
Hankel sign. Only the finite positivity step consumes the H6/K6 certificate.
-/

namespace RidgeOccupationSix
noncomputable section
open CarrySelfAdjointOperator CanonicalNativeBoundaryTransfer
open scoped Matrix
open Filter Topology ChiralReturn
set_option autoImplicit false

/-- Start at the controlled cutoff M. A different cutoff N pays only
the positive part of its simultaneous occupation, with no ordering of M,N. -/
theorem transfer_lower (n k M N : ℕ) (x : Fin (2*n) → ℂ) :
    nativeSourceC2CentralLegReadout n k M x - nativeSourceC2TailError n k M x / 2 -
      2 * max (c2OccupationMultiple n k N x) 0 ≤ c2OccupationLower n k N x := by
  rw [c2OccupationLower_eq_full_sub_positivePart]
  obtain ⟨lo, hi⟩ := c2OccupationLower_bounds n k M x
  linarith [c2CrossedLower_dominates n k M x]

/-- One radial threshold covers all vectors and all target cutoffs.
The positive-part charge is explicit and does not tend to zero by assumption. -/
theorem occupation_lower_any_cutoff (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : Fin (2*n) → ℂ) (N : ℕ),
      nativeSourceFiniteBoundaryEnergy (2*n) x / 8 - ε * ‖x‖^2 -
        2 * max (c2OccupationMultiple n k N x) 0 ≤ c2OccupationLower n k N x := by
  filter_upwards [nativeSourceC2CentralLeg_energy_eventually_uniform n (ε/2) (by positivity),
    nativeSourceC2TailError_eventually_bounded_by_budget n,
    nativeSourceC2TailBudget_tendsto_zero.eventually (Iio_mem_nhds he)] with k hk ht hb
  intro x N
  apply le_trans _ (transfer_lower n k (nativeSourceC2TailCutoff n k) N x)
  have htail := (ht x).trans (mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖x‖))
  have hlow := (abs_le.mp (hk x)).1
  linarith

/-- The original diagonal cutoff gives a strict margin even after charging
the tail-tail product. The constant may depend on the dimension. -/
theorem crossed_margin_le_six (n : ℕ) (hn : n ≤ 6) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ x : Fin (2*n) → ℂ,
      δ * ‖x‖^2 ≤ c2CrossedLower n k (nativeSourceC2TailCutoff n k) x := by
  obtain ⟨d, hd, h⟩ := nativeSourceC2CentralLeg_eventually_positive_of_order_le_six n hn
  refine ⟨d/2, by positivity, ?_⟩
  filter_upwards [h, nativeSourceC2TailError_eventually_bounded_by_budget n,
    nativeSourceC2TailBudget_tendsto_zero.eventually (Iio_mem_nhds hd)] with k hk ht hb
  intro x
  have htail := (ht x).trans (mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖x‖))
  apply le_trans _ (c2CrossedLower_dominates n k (nativeSourceC2TailCutoff n k) x)
  linarith [hk x]

/-- Full margin at the selected cutoff, and half of it at any target
where the signed tail-tail occupation is below the displayed threshold. -/
theorem occupation_margin_le_six (n : ℕ) (hn : n ≤ 6) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ x : Fin (2*n) → ℂ,
      δ * ‖x‖^2 ≤ c2OccupationLower n k (nativeSourceC2TailCutoff n k) x ∧
      ∀ N : ℕ, c2OccupationMultiple n k N x ≤ δ/4 * ‖x‖^2 →
        δ/2 * ‖x‖^2 ≤ c2OccupationLower n k N x := by
  obtain ⟨d, hd, h⟩ := crossed_margin_le_six n hn
  refine ⟨d, hd, ?_⟩
  filter_upwards [h] with k hk
  intro x
  obtain ⟨lo, hi⟩ := c2OccupationLower_bounds n k (nativeSourceC2TailCutoff n k) x
  refine ⟨(hk x).trans lo, ?_⟩
  intro N hN
  have hp := max_le hN (show 0 ≤ d/4 * ‖x‖^2 by positivity)
  rw [c2OccupationLower_eq_full_sub_positivePart]
  linarith [(hk x).trans (lo.trans hi)]


/-- Any order. Once the radial grid is in the strip, the sensitivity of the
target cutoff alone bounds twice the positive simultaneous occupation. -/
theorem positive_charge_le_sensitivity (n k N : ℕ) (x : Fin (2*n) → ℂ)
    (hstrip : nativeSourceC2NodesInStrip n k) :
    2 * max (c2OccupationMultiple n k N x) 0 ≤
      nativeSourceC2TailErrorSensitivityBound n k N * ‖x‖^2 := by
  apply le_trans _ (nativeSourceC2TailError_le_sensitivity_bound n k N x hstrip)
  have hb := c2OccupationMultiple_bound n k N x
  unfold nativeSourceC2TailError
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (max_le (le_abs_self _) (abs_nonneg _)) (hb.trans _)
  exact le_add_of_nonneg_left (by positivity)

/-- No sign hypothesis. At arbitrary fixed order, all sufficiently late
radial grids admit every sufficiently large target cutoff, uniformly in x. -/
theorem occupation_lower_all_late (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ x : Fin (2*n) → ℂ,
      nativeSourceFiniteBoundaryEnergy (2*n) x / 8 - ε * ‖x‖^2 ≤
        c2OccupationLower n k N x := by
  have half : 0 < ε/2 := by positivity
  filter_upwards [occupation_lower_any_cutoff n (ε/2) half,
    nativeSourceC2NodesEventuallyInStrip n] with k hk hs
  filter_upwards [(nativeSourceC2TailErrorSensitivityBound_tendsto_zero n k hs).eventually
    (Iio_mem_nhds half)] with N hN
  intro x
  have h := (positive_charge_le_sensitivity n k N x hs).trans
    (mul_le_mul_of_nonneg_right hN.le (sq_nonneg ‖x‖))
  linarith [hk x N]

/-- A single strictly positive constant and shared thresholds across both
sectors and the six sizes. The cutoff threshold is allowed to depend on k. -/
theorem six_shared_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin 6, ∀ x : Fin (2*(i.val+1)) → ℂ,
        δ * ‖x‖^2 ≤ c2OccupationLower (i.val+1) k N x := by
  have margins (i : Fin 6) : ∃ a : ℝ, 0 < a ∧ ∀ x : Fin (2*(i.val+1)) → ℂ,
      a * ‖x‖^2 ≤ nativeSourceFiniteBoundaryEnergy (2*(i.val+1)) x :=
    (nativeSourceFiniteBoundaryEnergy_pos_iff_margin _).mp
      (nativeSourceFiniteBoundaryEnergy_pos_2n_of_le_six (i.val+1) (by omega))
  choose a ha he using margins
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hp : 0 < a j / 16 := by have := ha j; positivity
  refine ⟨a j / 16, hp, ?_⟩
  have joint : ∀ᶠ k : ℕ in atTop, ∀ i : Fin 6, ∀ᶠ N : ℕ in atTop,
      ∀ x : Fin (2*(i.val+1)) → ℂ,
        nativeSourceFiniteBoundaryEnergy (2*(i.val+1)) x / 8 - a j / 16 * ‖x‖^2 ≤
          c2OccupationLower (i.val+1) k N x :=
    eventually_all.mpr fun i => occupation_lower_all_late (i.val+1) _ hp
  filter_upwards [joint] with k hk
  filter_upwards [eventually_all.mpr hk] with N hN
  intro i x
  have hm := mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (sq_nonneg ‖x‖)
  linarith [he i x, hN i x]

private theorem smallPrefix (odd : Bool) (n : ℕ) (hn : n ≤ 6) :
    (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat n).PosDef := by
  obtain ⟨he, ho⟩ := canonical_hankel_pair_posDef_of_le_six n hn
  cases odd
  · convert he using 1
    ext i j
    simp [momentHankelPrefix, GeometryOfNumbers.Analysis.hankelGram]
  · convert ho using 1
    ext i j
    simp [momentHankelPrefix, GeometryOfNumbers.Analysis.shiftedHankel,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem ridge_from_seven_iff :
    (∀ odd n r, 6 ≤ n → 0 < r → C2RidgeTest odd n r) ↔ HasNativeRidgeReturnBudget := by
  rw [← c2RidgeTests_iff_physical]
  constructor
  · intro h odd n r hr
    by_cases hn : 6 ≤ n
    · exact h odd n r hn hr
    exact c2RidgeTest_of_prefix odd n r hr (smallPrefix odd (n+1) (by omega))
  · exact fun h odd n r _ hr => h odd n r hr

theorem occupation_from_seven_iff :
    (∀ odd n r, 6 ≤ n → 0 < r → C2OccupationRidgeTest odd n r) ↔
      HasNativeRidgeReturnBudget := by
  rw [← c2OccupationRidgeTests_iff_physical]
  constructor
  · intro h odd n r hr
    by_cases hn : 6 ≤ n
    · exact h odd n r hn hr
    exact c2RidgeTest_implies_occupation odd n r
      (c2RidgeTest_of_prefix odd n r hr (smallPrefix odd (n+1) (by omega)))
  · exact fun h odd n r _ hr => h odd n r hr

end
end RidgeOccupationSix
