import Memory
namespace ReserveTail
open Finset Filter AnisotropicReserve
noncomputable section

/-- A finite converse to the additive lower bound in #351. -/
theorem reciprocal (q : ℕ → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i < 1) (N : ℕ) :
    (1 + ∑ i ∈ range N, q i) * (∏ i ∈ range N, (1-q i)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hp : 0 ≤ ∏ i ∈ range n, (1-q i) :=
      prod_nonneg fun i _ => sub_nonneg.mpr (h1 i).le
    have hs : 0 ≤ ∑ i ∈ range n, q i := sum_nonneg fun i _ => h0 i
    have h : (1 + ((∑ i ∈ range n, q i) + q n)) * (1-q n) ≤
        1 + ∑ i ∈ range n, q i := by linarith only [mul_nonneg hs (h0 n), sq_nonneg (q n)]
    exact le_trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right h hp) ih

/-- Only the guaranteed product is characterized, not arbitrary larger actual reserves. -/
theorem survives (q : ℕ → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i < 1) :
    (∃ e : ℝ, 0 < e ∧ ∀ N, e ≤ ∏ i ∈ range N, (1-q i)) ↔ Summable q := by
  constructor
  · rintro ⟨e,he,h⟩
    apply summable_of_sum_range_le h0 (c := 1/e-1)
    intro n
    have hs : 0 ≤ ∑ i ∈ range n, q i := sum_nonneg fun i _ => h0 i
    have hb := (mul_le_mul_of_nonneg_left (h n) (show 0 ≤ 1 + ∑ i ∈ range n, q i by linarith)).trans
      (reciprocal q h0 h1 n)
    linarith [(le_div_iff₀ he).mpr hb]
  · intro hs
    obtain ⟨m,hm⟩ := ((tendsto_sum_nat_add q).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
    let P := fun n => ∏ i ∈ range n, (1-q i)
    have hp (n : ℕ) : 0 < P n := prod_pos fun i _ => sub_pos.mpr (h1 i)
    have hd : Antitone P := antitone_nat_of_succ_le fun n => by
      change (∏ i ∈ range (n+1), (1-q i)) ≤ P n
      rw [prod_range_succ]
      exact mul_le_of_le_one_right (hp n).le (by linarith [h0 n])
    refine ⟨P m / 2, half_pos (hp m), fun n => ?_⟩
    rcases le_total n m with h|h
    · exact (half_le_self (hp m).le).trans (hd h)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs' : Summable (fun i => q (m+i)) := by simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hs
    have ht := hs'.sum_le_tsum (range k) (fun i _ => h0 _)
    have hb := prod_sub_ge (fun i => q (m+i)) (fun i => h0 _) (fun i => (h1 _).le) k
    have hm' : (∑' i, q (m+i)) < 1/2 := by simpa only [Nat.add_comm] using hm
    rw [prod_range_add]
    have hh : (1:ℝ)/2 ≤ ∏ i ∈ range k, (1-q (m+i)) := by linarith
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh (hp m).le

/-- Fixed positive weight per historical direction, and a summable
strictness allowance e. r is the maximum fractional spend. -/
def spend (r a g e : ℝ) := min r (g/a + e)

theorem spend_pos {r a g e : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hg : 0 ≤ g) (he : 0 < e) : 0 < spend r a g e :=
  lt_min hr (add_pos_of_nonneg_of_pos (div_nonneg hg ha.le) he)

theorem charge {r a g e : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hg : 0 ≤ g) (he : 0 < e) : g / spend r a g e ≤ g/r + a := by
  unfold spend
  rcases le_total r (g/a + e) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    have ht : 0 < g/a + e := add_pos_of_nonneg_of_pos (div_nonneg hg ha.le) he
    apply le_trans _ (le_add_of_nonneg_left (div_nonneg hg hr.le) : a ≤ g/r+a)
    apply (div_le_iff₀ ht).mpr
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    exact le_add_of_nonneg_right (mul_pos ha he).le

theorem plan {n : ℕ} (u w a : Fin n → ℝ) (C r b e : ℝ)
    (hC : 0 < C) (hr : 0 < r) (he : 0 < e)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hb : (∑ i, u i ^ 2 / (w i * C)) / r + ∑ i, a i ≤ b) :
    ∃ z : Fin n → ℝ, (∀ i, 0 < z i ∧ z i ≤ spend r (a i) (u i^2/(w i*C)) e * w i) ∧
      (∑ i, u i ^ 2 / z i) + (1-b)*C ≤ C := by
  let g i := u i^2/(w i*C)
  have hg (i) : 0 ≤ g i := div_nonneg (sq_nonneg _) (mul_pos (hw i) hC).le
  let q i := spend r (a i) (g i) e
  have hq (i) : 0 < q i := spend_pos hr (ha i) (hg i) he
  apply (share u w q C b hw hq).mpr
  apply (div_le_iff₀ hC).mp
  rw [sum_div]
  rw [sum_div, ← sum_add_distrib] at hb
  refine le_trans (sum_le_sum ?_) hb
  intro i _
  have eq : u i ^ 2 / (q i*w i) / C = g i / q i := by
    unfold g
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq]
  exact charge hr (ha i) (hg i) he

theorem fixed_direction (g e : ℕ → ℝ) (r a : ℝ)
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i, 0 < e i) (hs : Summable e) :
    (∃ d : ℝ, 0 < d ∧ ∀ N, d ≤ ∏ i ∈ range N, (1-spend r a (g i) (e i))) ↔
      Summable (fun i => min r (g i/a)) := by
  let q i := spend r a (g i) (e i)
  have h0 (i) : 0 ≤ q i := (spend_pos hr ha (hg i) (he i)).le
  rw [survives q h0 (fun i => lt_of_le_of_lt (min_le_left _ _) hr')]
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun i => le_min hr.le (div_nonneg (hg i) ha.le))
      (fun i => min_le_min le_rfl (le_add_of_nonneg_right (he i).le)) h
  · intro h
    refine Summable.of_nonneg_of_le h0 (fun i => ?_) (h.add hs)
    change min r (g i/a + e i) ≤ min r (g i/a) + e i
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right (he i).le) le_rfl

/-- For normalized costs bounded by one, clipping does not affect the
summability test. The constant a belongs to one fixed historical direction. -/
theorem quadratic (g e : ℕ → ℝ) (r a : ℝ)
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (he : ∀ i, 0 < e i) (hs : Summable e) :
    (∃ d : ℝ, 0 < d ∧ ∀ N, d ≤ ∏ i ∈ range N, (1-spend r a (g i) (e i))) ↔
      Summable g := by
  rw [fixed_direction g e r a hr hr' ha hg he hs]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le hg (fun i => ?_) (h.div_const r)
    apply (le_div_iff₀ hr).mpr
    apply le_min
    · simpa using mul_le_mul_of_nonneg_right (hg' i) hr.le
    · exact (mul_le_of_le_one_right (hg i) hr'.le).trans
        ((le_div_iff₀ ha).mpr (mul_le_of_le_one_right (hg i) ha'))
  · intro h
    exact Summable.of_nonneg_of_le (fun i => le_min hr.le (div_nonneg (hg i) ha.le))
      (fun i => min_le_right _ _) (h.div_const a)

/-- An explicit moving load. Every fixed row sees one hit. -/
theorem moving (c : ℝ) (i : ℕ) :
    Summable (fun n : ℕ => if n = i then c else 0) := by
  exact summable_of_ne_finset_zero (s := {i}) fun n hn => by simp_all

theorem moving_total (c : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), if n = i then c else 0) = c := by simp

theorem common_fails (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ¬ ∃ d : ℝ, 0 < d ∧ ∀ N, d ≤ ∏ _i ∈ range N, (1-c) := by
  rw [survives (fun _ => c) (fun _ => hc.le) (fun _ => hc')]
  intro h
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- Sufficient test using a prescribed reserve floor L. The right hand
side no longer uses the evolving reserve in a denominator. -/
theorem floor_test (u C w e : ℕ → ℝ) (a r L : ℝ)
    (ha : 0 < a) (hC : ∀ i, 0 < C i) (hw : ∀ i, 0 < w i)
    (hstep : ∀ i, (1-spend r a (u i^2/(w i*C i)) (e i))*w i ≤ w (i+1))
    (M : ℝ) (hM : ∀ i, w i ≤ M) (he : ∀ i, 0 ≤ e i)
    (ht : ∀ n, (∑ i ∈ range n, (u i^2/(a*C i)+e i*M)) ≤ w 0 - L) (n : ℕ) :
    L ≤ w n := by
  have hh : w 0 - (∑ i ∈ range n, (u i^2/(a*C i)+e i*M)) ≤ w n := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      have h := mul_le_mul_of_nonneg_right
        (min_le_right r (u i^2/(w i*C i)/a + e i)) (hw i).le
      have eq : u i^2/(w i*C i)/a*w i = u i^2/(a*C i) := by
        have hwi := (hw i).ne'
        have hci := (hC i).ne'
        field_simp
      have hs := hstep i
      unfold spend at hs
      linarith only [h,eq,hs,ih,mul_le_mul_of_nonneg_left (hM i) (he i)]
  linarith [ht n]

end
end ReserveTail
#print axioms ReserveTail.reciprocal
#print axioms ReserveTail.survives
#print axioms ReserveTail.spend_pos
#print axioms ReserveTail.charge
#print axioms ReserveTail.plan
#print axioms ReserveTail.fixed_direction
#print axioms ReserveTail.quadratic
#print axioms ReserveTail.moving
#print axioms ReserveTail.moving_total
#print axioms ReserveTail.common_fails
#print axioms ReserveTail.floor_test
