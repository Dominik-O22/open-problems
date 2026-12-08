module

public import Mathlib

@[expose] public section

/-!
# Zalcman's problem (Hayman–Lingham, *Research Problems in Function Theory*, Problem 2.45)

Is it true that the equation `J₀(z) = 1` has at most one solution on each ray from the origin? An affirmative answer shows
that the exceptional set in a theorem of Delsarte and Lions is empty.

`Complex.besselJ 0` is Mathlib's Bessel function `J₀`. The ray of direction `θ` is `{t e^{iθ} : t > 0}`.
-/

/-- `J₀(z) = 1` has at most one solution on each ray from the origin. -/
theorem Zalcman.zalcman (θ : ℝ) :
    {t : ℝ | 0 < t ∧ Complex.besselJ 0 (t * Complex.exp (θ * Complex.I)) = 1}.Subsingleton := by
  sorry
