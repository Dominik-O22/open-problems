module

public import Mathlib

@[expose] public section

/-!
# Hayman-Lingham Problem 6.78 (Y. Avci)

"Suppose that f in S. Consider the region D(f) on the Riemann sphere which is the stereographic projection of the image of the
unit disc under f. We can associate with each f in S the spherical area of D(f). What is min{area of D(f)}, f ∈ S, and what is
the extremal function?" (Hayman and Lingham, *Research Problems in Function Theory*, 2019, Problem 6.78.)

`sphMeasure` is spherical area pulled back to `ℂ` by stereographic projection onto the unit sphere: Lebesgue measure with density
`4 / (1 + |w|²)²`, so the whole sphere has area `4π`. `IsS f` says `f` is in the class `S`.

Answer: the minimum is `2π`, half the sphere, and `f(z) = z` is the only extremal function.
-/

open MeasureTheory

namespace Hayman678

/-- The density of the spherical metric on `ℂ`. -/
noncomputable def sphDensity (w : ℂ) : ℝ := 4 / (1 + ‖w‖ ^ 2) ^ 2

/-- Spherical area on `ℂ` (the sphere minus one point). -/
noncomputable def sphMeasure : Measure ℂ :=
  volume.withDensity (fun w ↦ ENNReal.ofReal (sphDensity w))

/-- The class `S` of normalized univalent functions on the unit disc. -/
structure IsS (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (Metric.ball 0 1)
  injOn : Set.InjOn f (Metric.ball 0 1)
  map_zero : f 0 = 0
  deriv_zero : deriv f 0 = 1

/-- Every `f ∈ S` maps the unit disc onto at least half the sphere. -/
theorem area_ge {f : ℂ → ℂ} (hf : IsS f) :
    ENNReal.ofReal (2 * Real.pi) ≤ sphMeasure (f '' Metric.ball 0 1) := by
  sorry

/-- `f(z) = z` attains the minimum. -/
theorem area_id : sphMeasure ((fun z : ℂ ↦ z) '' Metric.ball 0 1) = ENNReal.ofReal (2 * Real.pi) := by
  sorry

/-- Only `f(z) = z` attains the minimum. -/
theorem eq_id_of_area_eq {f : ℂ → ℂ} (hf : IsS f)
    (h : sphMeasure (f '' Metric.ball 0 1) = ENNReal.ofReal (2 * Real.pi)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z := by
  sorry

end Hayman678
