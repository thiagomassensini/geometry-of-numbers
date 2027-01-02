import NineMargin

namespace CarryNinth
open CarryIntegralCertificate
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

/-- 0 = total only, 1 = protected total, 2 = near-maximin. -/
def fractionQ (p : Fin 3) (s : Fin 2) : ℚ :=
  if p = 0 then 0 else if p = 1 then
    (if s = 0 then 91/100 else 72/100)
  else if s = 0 then 917/1000 else 7319/10000

def spendQ (p : Fin 3) (s : Fin 2) (i : Fin 8) : ℚ :=
  let cap := (1-fractionQ p s) * wQ s i
  if p = 2 then cap else min (vQ s i) cap

def keepQ (p : Fin 3) (s : Fin 2) (i : Fin 8) := wQ s i - spendQ p s i

def nextQ (p : Fin 3) (s : Fin 2) : ℚ :=
  (cQ s-targetQ s) - ∑ i, (vQ s i)^2 / spendQ p s i

theorem plan_check : ∀ (p : Fin 3) (s : Fin 2),
    (∀ i : Fin 8, 0 < vQ s i ∧ 0 < spendQ p s i ∧
      fractionQ p s * wQ s i ≤ keepQ p s i) ∧
    fractionQ p s * (cQ s-targetQ s) ≤ nextQ p s := by decide +kernel

theorem exhausted : keepQ 0 0 7 = 0 ∧ keepQ 0 1 6 = 0 := by decide +kernel

theorem upper_check : ∀ s : Fin 2,
    (1 - (if s = 0 then 9171/10000 else 732/1000 : ℚ))^2 * (cQ s-targetQ s) <
      ∑ i, (vQ s i)^2 / wQ s i := by decide +kernel

theorem ninth_planned (p : Fin 3) (s : Fin 2) (x : Fin 8 → ℝ) (t : ℝ) :
    (targetQ s:ℝ) * ((∑ i, (x i)^2)+t^2) +
      (∑ i, (keepQ p s i:ℝ)*(x i)^2) + (nextQ p s:ℝ)*t^2 ≤
      (∑ i, ∑ j, trialPairing s i.val j.val*x i*x j) +
      2*(∑ i, trialPairing s i.val 8*x i)*t + trialPairing s 8 8*t^2 := by
  -- Apply the same prefix estimate as ninth_half_reserve from #349.

  let g (i j : Fin 8) := trialPairing s i.val j.val
  let v (i : Fin 8) := trialPairing s i.val 8
  let w (i : Fin 8) : ℝ := (wQ s i:ℝ)
  let u (i j : Fin 8) : ℝ := (uQ s i j:ℝ)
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
  let k (i : Fin 8) : ℝ := (keepQ p s i:ℝ)
  have he (i : Fin 8) : w i - k i = (spendQ p s i:ℝ) := by
    simp [w,k,keepQ]
  have hp (i : Fin 8) : 0 < w i - k i := by
    rw [he]
    exact_mod_cast ((plan_check p s).1 i).2.1
  have hB : (∑ i, (vQ s i:ℝ)^2/(w i-k i)) ≤
      (cQ s:ℝ)-(targetQ s:ℝ)-(nextQ p s:ℝ) := by
    simp_rw [he]
    simp only [nextQ, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, sub_sub_cancel]
    exact le_rfl
  have hb := DirectionalReserve.budget (fun i => w i-k i) v (fun i => (vQ s i:ℝ)) _ hp hv hB
  apply DirectionalReserve.transport w k v x _ _ _ t _ hp hA'
  linarith only [hb,hc]
end
end CarryNinth
#print axioms CarryNinth.plan_check
#print axioms CarryNinth.exhausted
#print axioms CarryNinth.upper_check
#print axioms CarryNinth.ninth_planned
