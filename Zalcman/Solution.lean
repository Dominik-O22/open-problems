module

public import Zalcman.Reduction
public import Zalcman.Laplace
public import Zalcman.Large
public import Zalcman.Middle.Cover

@[expose] public section

/-!
# Zalcman's problem (Hayman 2.45)

`J₀(z) = 1` has at most one root on each ray from the origin. The proof shows `D z > 0` for `z ≠ 0`
(`Defs.lean`); by symmetry (`Reduction.lean`) it is enough to take `0 ≤ Im z ≤ Re z`, where

* `‖z‖ ≤ 0.7`: the series of `D` (`Series.lean`, `D_pos_small`);
* `‖z‖ ≥ 6`: the Laplace representation (`Laplace.lean`) and its error bounds (`Large.lean`);
* in between: the kernel-checked cover of `[0, 6]²` (`D_pos_middle`), whose leaves on the diagonal
  `Re z = Im z` fall to `D_pos_upper`.
-/

open Complex Real

namespace Zalcman

theorem D_pos_quadrant (z : ℂ) (h0 : z ≠ 0) (hy : 0 ≤ z.im) (hyx : z.im ≤ z.re) : 0 < D z := by
  by_cases hs : ‖z‖ ≤ 7 / 10
  · exact D_pos_small z h0 hs
  by_cases hl : 6 ≤ ‖z‖
  · exact D_pos_large laplaceRep z hy hyx hl
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rcases D_pos_middle z ⟨hy.trans hyx, by linarith⟩ ⟨hy, by linarith⟩ with h | h | h | h
  · exact absurd h hs
  · exact D_pos_upper z h0 (by rw [abs_of_nonneg (hy.trans hyx), abs_of_nonneg hy]; linarith)
  · exact absurd h hl
  · exact h

theorem D_pos (z : ℂ) (h0 : z ≠ 0) : 0 < D z := D_pos_of_quadrant D_pos_quadrant z h0

/-- **Zalcman's problem (Hayman 2.45).** `J₀(z) = 1` has at most one root on each ray from the origin. -/
theorem zalcman (θ : ℝ) :
    {t : ℝ | 0 < t ∧ besselJ 0 (t * exp (θ * I)) = 1}.Subsingleton :=
  zalcman_of D_pos θ

end Zalcman
