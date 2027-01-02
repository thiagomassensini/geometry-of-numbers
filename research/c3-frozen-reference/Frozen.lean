import Mathlib

namespace FrozenReference
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The four products are kept until the bilinear readout has been formed. -/
theorem four_channels (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h₁ h₂ t₁ t₂ : V) (l : ℝ) :
    B (h₁ + l • t₁) (h₂ + l • t₂) =
      B h₁ h₂ + l * B h₁ t₂ + l * B t₁ h₂ + l^2 * B t₁ t₂ := by
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Pointwise logarithmic derivative difference, before taking any jet.
H,T denote source values and Hd,Td their derivatives. -/
theorem log_derivative_gap (H T Hd Td l : ℝ)
    (hh : H ≠ 0) (hf : H+l*T ≠ 0) :
    -(Hd+l*Td)/(2*(H+l*T)) - (-Hd/(2*H)) =
      -l*(H*Td-Hd*T)/(2*H*(H+l*T)) := by
  field_simp
  ring

/-- Anchor at the completed endpoint, not at the truncated head. This
preserves the small missing fraction exactly in an interval test. -/
theorem terminal_gap (H T Hd Td l : ℝ)
    (h₁ : H+T ≠ 0) (hf : H+l*T ≠ 0) :
    -(Hd+l*Td)/(2*(H+l*T)) - (-(Hd+Td)/(2*(H+T))) =
      -(l-1)*(H*Td-Hd*T)/(2*(H+T)*(H+l*T)) := by
  field_simp
  ring

/-- Freezing a reference solution cancels the head residual, but leaves
the change in the prefix action as well as the change in the new column. -/
theorem frozen_residual (H T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (bH bT : V →ₗ[ℝ] ℝ) (x₀ : V)
    (h : ∀ y, bH y = H y x₀) (y : V) :
    (bH+bT) y - (H+T) y x₀ = bT y - T y x₀ := by
  simp [LinearMap.add_apply, h]

/-- Exact Schur loss of a frozen direction relative to the new optimum.
No positivity is required for the identity itself. -/
theorem quadratic_gap (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : V →ₗ[ℝ] ℝ) (c : ℝ) (x xstar : V)
    (hs : ∀ u v, B u v = B v u)
    (h : ∀ y, b y = B y xstar) :
    c - 2*b x + B x x =
      c - b xstar + B (x-xstar) (x-xstar) := by
  simp only [map_sub, LinearMap.sub_apply, h]
  rw [hs xstar x]
  ring

/-- The exact quadratic loss is nonnegative for a positive completed form.
The head reference itself need not be positive. -/
theorem frozen_upper (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : V →ₗ[ℝ] ℝ) (c : ℝ) (x xstar : V)
    (hs : ∀ u v, B u v = B v u)
    (h : ∀ y, b y = B y xstar)
    (hp : ∀ y, 0 ≤ B y y) :
    c-b xstar ≤ c-2*b x+B x x := by
  rw [quadratic_gap B b c x xstar hs h]
  linarith [hp (x-xstar)]

/-- Readdress the tail without modifying the frozen head. -/
theorem readdress {W : Type*} [AddCommGroup W] (hm tm hn tn : W)
    (h : hm+tm = hn+tn) : tm = hn-hm+tn := by
  calc
    tm = hm+tm-hm := by abel
    _ = hn+tn-hm := by rw [h]
    _ = hn-hm+tn := by abel

end FrozenReference
#print axioms FrozenReference.four_channels
#print axioms FrozenReference.log_derivative_gap
#print axioms FrozenReference.frozen_residual
#print axioms FrozenReference.quadratic_gap
#print axioms FrozenReference.frozen_upper
#print axioms FrozenReference.readdress
#print axioms FrozenReference.terminal_gap
