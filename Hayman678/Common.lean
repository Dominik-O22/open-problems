module

public import Hayman678.Defs

@[expose] public section

/-!
# Hayman-Lingham 6.78: definitions shared by the proof files
-/

open MeasureTheory Metric

namespace Hayman678

/-- The Cauchy transform of a disc: `∫_{|w|<M} (a - w)⁻¹ dA(w) = π · conj a` for `|a| < M`. Proved in `Cauchy.lean`,
used by `AreaThm.lean`. -/
def CauchyDisc : Prop :=
  ∀ (M : ℝ) (a : ℂ), ‖a‖ < M → ∫ w in ball (0 : ℂ) M, (a - w)⁻¹ = (Real.pi : ℂ) * (starRingEnd ℂ) a

/-- The image under `w ↦ 1/w` of the omitted set of `f`, with the image `0` of `∞`. -/
def omitted (f : ℂ → ℂ) : Set ℂ := {u | u = 0 ∨ u⁻¹ ∉ f '' ball 0 1}

end Hayman678
