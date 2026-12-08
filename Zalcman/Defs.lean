module

public import Zalcman.Vendor.BesselJ

@[expose] public section

/-!
# Zalcman's problem: shared definitions

Hayman 2.45 asks whether `J₀(z) = 1` has at most one root on each ray from the origin. The proof shows
that `D z = 1 - |J₀ z|² - Re(z J₁(z) conj J₀(z))` is positive for every `z ≠ 0`. On the ray `z = t e^{iθ}`,
`D` is `t³ Ψ'(t) / 2` for `Ψ(t) = (|J₀(t e^{iθ})|² - 1) / t²`, so `Ψ` is strictly increasing.

Every file of the proof imports this one and nothing else from `Zalcman`, except `Solution`.
-/

open Complex Real

namespace Zalcman

/-- Bessel `J₀`, Mathlib's `Complex.besselJ 0`. -/
noncomputable abbrev J0 (z : ℂ) : ℂ := besselJ 0 z

/-- Bessel `J₁`, Mathlib's `Complex.besselJ 1`. -/
noncomputable abbrev J1 (z : ℂ) : ℂ := besselJ 1 z

/-- The quantity whose positivity proves the theorem. -/
noncomputable def D (z : ℂ) : ℝ :=
  1 - ‖J0 z‖ ^ 2 - (z * J1 z * (starRingEnd ℂ) (J0 z)).re

/-- Laplace (Hankel-type) integrals for `J₀` and `J₁` when `Re z > 0`, obtained by moving the path of
`J₀ z = π⁻¹ ∫_{-1}^{1} e^{izu} (1 - u²)^{-1/2} du` to the vertical rays `u = ±1 + iv`, `v ≥ 0`.
Checked numerically (mpmath, 12 digits) at `1 + 0.2i`, `6 + 2i`, `3 - i`. Each first integral is
parenthesized: `∫ v, f v - g` would put `- g` inside the integral. -/
def LaplaceRep : Prop :=
  ∀ z : ℂ, 0 < z.re →
    J0 z = I / (π : ℂ) *
      ((exp (-I * z) * ∫ v in Set.Ioi (0 : ℝ),
          exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) -
        exp (I * z) * ∫ v in Set.Ioi (0 : ℝ),
          exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) ∧
    J1 z = I / (π : ℂ) *
      ((exp (-I * z) * ∫ v in Set.Ioi (0 : ℝ),
          exp (-z * v) * ((v : ℂ) + I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) -
        exp (I * z) * ∫ v in Set.Ioi (0 : ℝ),
          exp (-z * v) * ((v : ℂ) - I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ)))

end Zalcman
