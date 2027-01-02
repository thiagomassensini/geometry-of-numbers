import NineTrial
import DirectionalReserve

namespace CarryNinth
open CarryIntegralCertificate
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def lowQ : Box → ℚ
  | .finite l _ => (l:ℚ)/(intervalScale:ℚ)
  | .all => 0

def magQ : Box → ℚ
  | .finite l u => (max (-l) u:ℤ)/(intervalScale:ℚ)
  | .all => 0

theorem box_bounds (b : Box) (y : ℝ) (hb : b ≠ .all) (hy : b.Mem y) :
    (lowQ b : ℝ) ≤ y ∧ |y| ≤ (magQ b : ℝ) := by
  cases b with
  | all => exact (hb rfl).elim
  | finite l u =>
    have hs : (0:ℝ)<(intervalScale:ℝ) := by norm_num [intervalScale]
    change (l:ℝ) ≤ (intervalScale:ℝ)*y ∧ (intervalScale:ℝ)*y ≤ (u:ℝ) at hy
    simp only [lowQ,magQ,Rat.cast_div,Rat.cast_intCast]
    constructor
    · apply (div_le_iff₀ hs).mpr
      linarith [hy.1]
    · rw [abs_le]
      constructor
      · rw [← neg_div]
        apply (div_le_iff₀ hs).mpr
        have hm : (-(l:ℝ)) ≤ ((max (-l) u:ℤ):ℝ) := by exact_mod_cast le_max_left (-l) u
        linarith [hy.1]
      · apply (le_div_iff₀ hs).mpr
        have hm : (u:ℝ) ≤ ((max (-l) u:ℤ):ℝ) := by exact_mod_cast le_max_right (-l) u
        linarith [hy.2]

theorem all_finite : ∀ (s : Fin 2) (i j : Fin 9), trialPairingBox s i.val j.val ≠ .all := by decide +kernel

theorem actual_bounds (s : Fin 2) (i j : Fin 9) :
    (lowQ (trialPairingBox s i.val j.val):ℝ) ≤ trialPairing s i.val j.val ∧
      |trialPairing s i.val j.val| ≤ (magQ (trialPairingBox s i.val j.val):ℝ) :=
  box_bounds _ _ (all_finite s i j) (mem_trialPairingBox s i.val j.val i.isLt j.isLt)

def targetQ (s : Fin 2) : ℚ := if s=0 then 3801/10000 else 1001/10000

def uQ (s : Fin 2) (i j : Fin 8) : ℚ :=
  if i=j then 0 else max (magQ (trialPairingBox s i.val j.val)) (magQ (trialPairingBox s j.val i.val))

def aQ (s : Fin 2) (i : Fin 8) : ℚ :=
  lowQ (trialPairingBox s i.val i.val) - ∑ j, uQ s i j

def wQ (s : Fin 2) (i : Fin 8) : ℚ := aQ s i - targetQ s

def vQ (s : Fin 2) (i : Fin 8) : ℚ := magQ (trialPairingBox s i.val 8)

def cQ (s : Fin 2) : ℚ := lowQ (trialPairingBox s 8 8)

theorem directional_data_check : ∀ s : Fin 2,
    (∀ i : Fin 8, 0 < wQ s i) ∧
      (∑ i, (vQ s i)^2/wQ s i) ≤ cQ s-targetQ s := by decide +kernel

/-- The stronger certificate leaves half of each old directional reserve
and half of the new diagonal surplus above the prescribed floor. -/
theorem half_reserve_data_check : ∀ s : Fin 2,
    targetQ s < cQ s ∧
      (∑ i, (vQ s i)^2/(wQ s i/2)) ≤ (cQ s-targetQ s)/2 := by decide +kernel

theorem ninth_half_reserve (s : Fin 2) (x : Fin 8 → ℝ) (t : ℝ) :
    (targetQ s:ℝ) * ((∑ i, (x i)^2)+t^2) +
      (∑ i, (wQ s i:ℝ)/2*(x i)^2) + ((cQ s:ℝ)-(targetQ s:ℝ))/2*t^2 ≤
      (∑ i, ∑ j, trialPairing s i.val j.val*x i*x j) +
      2*(∑ i, trialPairing s i.val 8*x i)*t + trialPairing s 8 8*t^2 := by
  let g (i j : Fin 8) := trialPairing s i.val j.val
  let v (i : Fin 8) := trialPairing s i.val 8
  let w (i : Fin 8) : ℝ := (wQ s i:ℝ)
  let u (i j : Fin 8) : ℝ := (uQ s i j:ℝ)
  have hw : ∀ i, 0 < w i := fun i => by change (0:ℝ) < (wQ s i:ℝ); exact_mod_cast (directional_data_check s).1 i
  have hu (i j : Fin 8) (hij : i≠j) : |g i j| ≤ u i j := by
    have h := (actual_bounds s (Fin.castLE (by decide : 8≤9) i) (Fin.castLE (by decide : 8≤9) j)).2
    change |trialPairing s i.val j.val| ≤ (magQ (trialPairingBox s i.val j.val):ℝ) at h
    apply h.trans
    change (magQ (trialPairingBox s i.val j.val):ℝ) ≤ (uQ s i j:ℝ)
    exact_mod_cast (show magQ (trialPairingBox s i.val j.val) ≤ uQ s i j by simp [uQ,hij])
  have hus (i j : Fin 8) : u i j = u j i := by
    change (uQ s i j:ℝ) = (uQ s j i:ℝ)
    rw [show uQ s i j = uQ s j i by simp [uQ,eq_comm,max_comm]]
  have huz (i : Fin 8) : u i i = 0 := by simp [u,uQ]
  have ha (i : Fin 8) : (aQ s i:ℝ) + ∑ j, u i j ≤ g i i := by
    have h := (actual_bounds s (Fin.castLE (by decide : 8≤9) i) (Fin.castLE (by decide : 8≤9) i)).1
    change (lowQ (trialPairingBox s i.val i.val):ℝ) ≤ g i i at h
    simpa only [aQ,Rat.cast_sub,Rat.cast_sum,u,sub_add_cancel] using h
  have hA := DirectionalReserve.row_reserve g u (fun i => (aQ s i:ℝ)) x hus huz hu ha
  have hA' : ∑ i, ((targetQ s:ℝ)+w i)*(x i)^2 ≤ ∑ i, ∑ j, g i j*x i*x j := by
    simpa only [w,wQ,Rat.cast_sub,add_sub_cancel] using hA
  have hv (i : Fin 8) : |v i| ≤ (vQ s i:ℝ) := by
    exact (actual_bounds s (Fin.castLE (by decide : 8≤9) i) (8:Fin 9)).2
  have hc : (cQ s:ℝ) ≤ trialPairing s 8 8 := (actual_bounds s (8:Fin 9) (8:Fin 9)).1
  have hwh (i : Fin 8) : 0 < w i - w i/2 := by linarith [hw i]
  have hB : (∑ i, (vQ s i:ℝ)^2/(w i-w i/2)) ≤ ((cQ s:ℝ)-(targetQ s:ℝ))/2 := by
    have he (i : Fin 8) : w i-w i/2 = (wQ s i:ℝ)/2 := by simp only [w]; ring
    simp_rw [he]
    exact_mod_cast (half_reserve_data_check s).2
  have hb := DirectionalReserve.budget (fun i => w i-w i/2) v (fun i => (vQ s i:ℝ)) _ hwh hv hB
  have hb' : ∑ i, (v i)^2/(w i-w i/2) ≤
      trialPairing s 8 8-(targetQ s:ℝ)-((cQ s:ℝ)-(targetQ s:ℝ))/2 := by
    linarith only [hb,hc]
  exact DirectionalReserve.transport w (fun i => w i/2) v x _ _ _ t _ hwh hA' hb'

theorem ninth_directional_margin (s : Fin 2) (x : Fin 8 → ℝ) (t : ℝ) :
    (targetQ s:ℝ) * ((∑ i, (x i)^2)+t^2) ≤
      (∑ i, ∑ j, trialPairing s i.val j.val*x i*x j) +
      2*(∑ i, trialPairing s i.val 8*x i)*t + trialPairing s 8 8*t^2 := by
  have hw (i : Fin 8) : 0 < (wQ s i:ℝ) := by exact_mod_cast (directional_data_check s).1 i
  have hc : (targetQ s:ℝ) < (cQ s:ℝ) := by exact_mod_cast (half_reserve_data_check s).1
  have hs : 0 ≤ ∑ i, (wQ s i:ℝ)/2*(x i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [hw i]) (sq_nonneg _))
  have ht := mul_nonneg (show 0 ≤ ((cQ s:ℝ)-(targetQ s:ℝ))/2 by linarith) (sq_nonneg t)
  linarith only [ninth_half_reserve s x t,hs,ht]

end
end CarryNinth
