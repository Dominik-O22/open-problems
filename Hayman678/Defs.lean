module

public import Mathlib

@[expose] public section

/-!
# Hayman-Lingham Problem 6.78: shared definitions

`sphMeasure` is spherical area pulled back to `ℂ` by stereographic projection: Lebesgue measure with density
`4 / (1 + |w|²)²`, so the whole sphere has area `4π`. `IsS f` says `f` is in the class `S`: holomorphic and injective on the
unit disc, `f 0 = 0`, `f' 0 = 1`.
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

end Hayman678
