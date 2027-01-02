import Frozen

namespace ResidualFlow
open Finset
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- pNext = (t-a)p - b pPrev after testing at a fixed shift. -/
theorem shift (L : V →ₗ[ℝ] ℝ) (tp p prev : V) (a b : ℝ) :
    L (tp - a • p - b • prev) = L tp - a * L p - b * L prev := by
  simp [smul_eq_mul]

/-- A head and return satisfy the same linear transfer. -/
theorem transfer (h t h₁ t₁ h₀ t₀ a b : ℝ) :
    (h₁+t₁)-a*(h+t)-b*(h₀+t₀) =
      (h₁-a*h-b*h₀)+(t₁-a*t-b*t₀) := by ring

theorem channels (h t d : ℝ) :
    (h+t)^2/d = h^2/d + h*t/d + t*h/d + t^2/d := by ring

/-- An orthogonal prefix spanning the correction suffices. No inverse
matrix or assumption on the sign of the next pivot is used. -/
theorem readout {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (y : V) (v : Fin n → V) (d a r : Fin n → ℝ)
    (hd : ∀ i, d i ≠ 0)
    (ho : ∀ i j, B (v i) (v j) = if i=j then d i else 0)
    (hy : y = ∑ i, a i • v i) (hr : ∀ i, r i = B (v i) y) :
    B y y = ∑ i, (r i)^2 / d i := by
  have ha (i : Fin n) : r i = a i * d i := by
    rw [hr i,hy,map_sum]
    simp [map_smul,smul_eq_mul,ho]
  calc
    B y y = (B (∑ i, a i • v i)) y := by exact congrArg (fun x => B x y) hy
    _ = ∑ i, a i * B (v i) y := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← hr i,ha i]
      field_simp [hd i]

theorem frozen_cost {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (f : V →ₗ[ℝ] ℝ) (c : ℝ) (x sol : V) (v : Fin n → V) (d a : Fin n → ℝ)
    (hs : ∀ u w, B u w = B w u)
    (hsol : ∀ z, f z = B z sol)
    (hd : ∀ i, d i ≠ 0)
    (ho : ∀ i j, B (v i) (v j) = if i=j then d i else 0)
    (hspan : sol-x = ∑ i, a i • v i) :
    c-f sol = c-2*f x+B x x - ∑ i, (f (v i)-B (v i) x)^2/d i := by
  have h := readout B (sol-x) v d a (fun i => f (v i)-B (v i) x)
    hd ho hspan (fun i => by rw [map_sub,hsol])
  rw [FrozenReference.quadratic_gap B f c x sol hs hsol, ← h]
  rw [show sol-x = -(x-sol) by abel, map_neg,map_neg,LinearMap.neg_apply]
  ring

/-- Completing one square gives a lower bound without solving for
the updating coordinate. -/
theorem step (d r t : ℝ) (hd : 0 < d) :
    -(r^2/d) ≤ d*t^2-2*r*t := by
  field_simp
  nlinarith only [sq_nonneg (d*t-r)]

theorem gate {n : ℕ} (c : ℝ) (d r t : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hb : (∑ i, (r i)^2/d i) < c) :
    0 < c + ∑ i, (d i * (t i)^2 - 2*r i*t i) := by
  have h := sum_le_sum (s := univ) (fun i _ => step (d i) (r i) (t i) (hd i))
  rw [sum_neg_distrib] at h
  linarith

/-- A partial sum only certifies positivity if its omitted cost is budgeted. -/
theorem window {n : ℕ} (c U : ℝ) (e : Fin n → ℝ) (S : Finset (Fin n))
    (ht : ∑ i ∈ Sᶜ, e i ≤ U) (hm : (∑ i ∈ S, e i) + U < c) :
    0 < c - ∑ i, e i := by
  rw [← Finset.sum_add_sum_compl S e]
  linarith

/-- Eliminate one intermediate odd polynomial from the two Green steps.
The common shift is denoted by t. -/
theorem contraction (t p prev odd prevOdd a b c : ℝ)
    (hp : p = t*prevOdd - c*prev) (ho : odd = t*p - b*prevOdd) :
    t*odd - a*p = (t^2-(a+b))*p - b*c*prev := by
  rw [ho,hp]
  ring

end ResidualFlow
#print axioms ResidualFlow.shift
#print axioms ResidualFlow.transfer
#print axioms ResidualFlow.channels
#print axioms ResidualFlow.readout
#print axioms ResidualFlow.frozen_cost
#print axioms ResidualFlow.step
#print axioms ResidualFlow.gate
#print axioms ResidualFlow.window
#print axioms ResidualFlow.contraction
