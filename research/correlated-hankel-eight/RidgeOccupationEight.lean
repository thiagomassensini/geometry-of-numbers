import RidgeOccupationSeven
import EightCertificate

namespace RidgeOccupationEight
noncomputable section
open CarrySelfAdjointOperator CanonicalNativeBoundaryTransfer CarryCriticalSource
open GeometryOfNumbers.Analysis
open scoped Matrix
open Filter Topology ChiralReturn
set_option autoImplicit false

theorem canonical_h8k8_posDef_native :
    (GeometryOfNumbers.Analysis.hankelGram canonicalCompletedNativeLogDerivativeMoment 8).PosDef ∧
      (GeometryOfNumbers.Analysis.shiftedHankel canonicalCompletedNativeLogDerivativeMoment 8).PosDef := by
  constructor
  · convert (CarryEighth.source_eight_posDef 0) using 1
    ext i j
    simp [GeometryOfNumbers.Analysis.hankelGram, sourceMomentMatrix, CarryCriticalSource.h]
  · convert (CarryEighth.source_eight_posDef 1) using 1
    ext i j
    simp [GeometryOfNumbers.Analysis.shiftedHankel, sourceMomentMatrix, CarryCriticalSource.h]

/-- Every leading principal pair through size eight inherits positivity from
the certified canonical H8/K8 pair. The restriction is by the exact Fin
prefix embedding; no new sign premise is introduced. -/
theorem canonical_hankel_pair_posDef_of_le_eight (n : ℕ) (hn : n ≤ 8) :
    (GeometryOfNumbers.Analysis.hankelGram canonicalCompletedNativeLogDerivativeMoment n).PosDef ∧
      (GeometryOfNumbers.Analysis.shiftedHankel canonicalCompletedNativeLogDerivativeMoment n).PosDef := by
  have h8 := canonical_h8k8_posDef_native
  constructor
  · have hsub := Matrix.PosDef.submatrix h8.1 (Fin.castLE_injective hn)
    convert hsub using 1
    ext i j
    simp [Fin.castLE]
  · have hsub := Matrix.PosDef.submatrix h8.2 (Fin.castLE_injective hn)
    convert hsub using 1
    ext i j
    simp [Fin.castLE]

theorem nativeSourceFiniteBoundaryEnergy_pos_2n_of_le_eight (n : ℕ) (hn : n ≤ 8) :
    ∀ x : Fin (2*n) → ℂ, x ≠ 0 → 0 < nativeSourceFiniteBoundaryEnergy (2*n) x := by
  have hp := canonical_hankel_pair_posDef_of_le_eight n hn
  exact boundary_energy_pos_of_canonical_pair_posDef n hp.1 hp.2

/-- A single strictly positive constant and shared thresholds across both
sectors and the eight sizes. The cutoff threshold is allowed to depend on k. -/
theorem eight_shared_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin 8, ∀ x : Fin (2*(i.val+1)) → ℂ,
        δ * ‖x‖^2 ≤ c2OccupationLower (i.val+1) k N x := by
  have margins (i : Fin 8) : ∃ a : ℝ, 0 < a ∧ ∀ x : Fin (2*(i.val+1)) → ℂ,
      a * ‖x‖^2 ≤ nativeSourceFiniteBoundaryEnergy (2*(i.val+1)) x :=
    (nativeSourceFiniteBoundaryEnergy_pos_iff_margin _).mp
      (nativeSourceFiniteBoundaryEnergy_pos_2n_of_le_eight (i.val+1) (by omega))
  choose a ha he using margins
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hp : 0 < a j / 16 := by have := ha j; positivity
  refine ⟨a j / 16, hp, ?_⟩
  have joint : ∀ᶠ k : ℕ in atTop, ∀ i : Fin 8, ∀ᶠ N : ℕ in atTop,
      ∀ x : Fin (2*(i.val+1)) → ℂ,
        nativeSourceFiniteBoundaryEnergy (2*(i.val+1)) x / 8 - a j / 16 * ‖x‖^2 ≤
          c2OccupationLower (i.val+1) k N x :=
    eventually_all.mpr fun i => RidgeOccupationSix.occupation_lower_all_late (i.val+1) _ hp
  filter_upwards [joint] with k hk
  filter_upwards [eventually_all.mpr hk] with N hN
  intro i x
  have hm := mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (sq_nonneg ‖x‖)
  linarith [he i x, hN i x]

private theorem smallPrefix (odd : Bool) (n : ℕ) (hn : n ≤ 8) :
    (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat n).PosDef := by
  obtain ⟨he, ho⟩ := canonical_hankel_pair_posDef_of_le_eight n hn
  cases odd
  · convert he using 1
    ext i j
    simp [momentHankelPrefix, GeometryOfNumbers.Analysis.hankelGram]
  · convert ho using 1
    ext i j
    simp [momentHankelPrefix, GeometryOfNumbers.Analysis.shiftedHankel,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem ridge_from_nine_iff :
    (∀ odd n r, 8 ≤ n → 0 < r → C2RidgeTest odd n r) ↔ HasNativeRidgeReturnBudget := by
  rw [← c2RidgeTests_iff_physical]
  constructor
  · intro h odd n r hr
    by_cases hn : 8 ≤ n
    · exact h odd n r hn hr
    exact c2RidgeTest_of_prefix odd n r hr (smallPrefix odd (n+1) (by omega))
  · exact fun h odd n r _ hr => h odd n r hr

theorem occupation_from_nine_iff :
    (∀ odd n r, 8 ≤ n → 0 < r → C2OccupationRidgeTest odd n r) ↔
      HasNativeRidgeReturnBudget := by
  rw [← c2OccupationRidgeTests_iff_physical]
  constructor
  · intro h odd n r hr
    by_cases hn : 8 ≤ n
    · exact h odd n r hn hr
    exact c2RidgeTest_implies_occupation odd n r
      (c2RidgeTest_of_prefix odd n r hr (smallPrefix odd (n+1) (by omega)))
  · exact fun h odd n r _ hr => h odd n r hr

end
end RidgeOccupationEight
