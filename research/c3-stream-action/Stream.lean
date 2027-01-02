import Border

namespace StreamAction
open Finset
noncomputable section
variable {n p m : ℕ}

def mv (A : Fin n → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin n) :=
  ∑ j, A i j * x j

def tr (A : Fin n → Fin p → ℝ) (j : Fin p) (i : Fin n) := A i j

def hankel (h : ℕ → ℝ) (i j : Fin p) := h (i.val+j.val)

/-- A sum of weighted trial rows can be consumed by a linear map
without storing the matrix of pairings. -/
theorem fuse (B : Fin n → Fin p → ℝ) (x : Fin n → ℝ)
    (F : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (i : Fin n) :
    F (mv (tr B) x) i = ∑ j, F (B j) i * x j := by
  have hx : mv (tr B) x = ∑ j, x j • B j := by
    funext k
    simp [mv, tr, Finset.sum_apply,mul_comm]
  rw [hx,map_sum,Finset.sum_apply]
  simp [map_smul,mul_comm]

/-- In coordinates the complete Hankel action is two basis passes
and one Hankel product. -/
theorem hankel_action (B : Fin n → Fin p → ℝ) (x : Fin n → ℝ)
    (h : ℕ → ℝ) (i : Fin n) :
    mv B (mv (hankel h) (mv (tr B) x)) i =
      ∑ j, (∑ k, B i k * ∑ l, h (k.val+l.val) * B j (l : Fin p)) * x j := by
  simp only [mv,tr,hankel,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun (j : Fin n) (k : Fin p) =>
    ∑ l : Fin p, B i k * (h (k.val+l.val) * (B j l * x j)))]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

/-- If the eliminated coordinates have orthogonal basis P, solving
the eliminated system needs only its projections and the diagonal.
The equation is tested on that basis. -/
theorem projected_solve (A : Fin m → Fin m → ℝ)
    (P : Fin m → Fin m → ℝ) (d z : Fin m → ℝ)
    (hd : ∀ i, d i ≠ 0)
    (ho : ∀ i j, mv P (mv A (P j)) i = if i=j then d i else 0)
    (i : Fin m) :
    mv P (mv A (mv (tr P) (fun j => mv P z j / d j))) i = mv P z i := by
  let F : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x => mv P (mv A x)
      map_add' := by
        intro x y
        funext k
        simp [mv,mul_add,sum_add_distrib]
      map_smul' := by
        intro a x
        funext k
        simp [mv,mul_sum,mul_left_comm] }
  change F _ i = _
  rw [fuse]
  change (∑ j, mv P (mv A (P j)) i * _) = _
  simp [ho]
  exact mul_div_cancel₀ _ (hd i)

theorem solve (A P : Fin m → Fin m → ℝ) (d z : Fin m → ℝ)
    (hd : ∀ i, d i ≠ 0) (hinj : Function.Injective (mv P))
    (ho : ∀ i j, mv P (mv A (P j)) i = if i=j then d i else 0) :
    mv A (mv (tr P) (fun j => mv P z j / d j)) = z := by
  apply hinj
  exact funext (projected_solve A P d z hd ho)

/-- Correcting the lifted input by lower-degree columns is exactly
the Schur action. -/
theorem deflate (H : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (B : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (U : (Fin p → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (R : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x : Fin p → ℝ) (y : Fin m → ℝ)
    (hR : ∀ v, R (U (H (L v))) = v) (hy : U (H (L y)) = U (H x)) :
    B (H x - H (L y)) = B (H x) - B (H (L (R (U (H x))))) := by
  rw [← hy,hR,map_sub]

def update (q : ℝ) (e d a : Fin n → ℝ) :=
  (q + 2*(∑ i, e i*d i) - ∑ i, d i*a i, e-a)

/-- Consume the full moment action before updating both parts of the state. -/
theorem state (q : ℝ) (e d : Fin n → ℝ)
    (B : Fin n → Fin p → ℝ) (h : ℕ → ℝ) :
    update q e d (mv B (mv (hankel h) (mv (tr B) d))) =
    update q e d (fun i => ∑ j, (∑ k, B i k * ∑ l, h (k.val+l.val) * B j (l : Fin p)) * d j) :=
  congrArg (update q e d) (funext (hankel_action B d h))

end
end StreamAction
#print axioms StreamAction.fuse
#print axioms StreamAction.hankel_action
#print axioms StreamAction.projected_solve
#print axioms StreamAction.deflate
#print axioms StreamAction.state
#print axioms StreamAction.solve
