module

public import Zalcman.Series
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Zalcman's problem: from `D > 0` to the theorem

* `D_pos_of_quadrant`: by `D(-z) = D z = D(conj z)` and `D_pos_upper`, positivity on
  `0 ≤ Im z ≤ Re z` gives positivity everywhere off `0`.
* `psi_strictMono_of`: with `m(t) = |J₀(t e^{iθ})|²` and `J₀' = -J₁`,
  `t³ Ψ'(t) = t m'(t) - 2 (m(t) - 1) = 2 D(t e^{iθ})`, so `Ψ(t) = (m(t) - 1)/t²` is strictly increasing.
* `zalcman_of`: a root of `J₀ = 1` has `Ψ = 0`, and `Ψ` is injective on `t > 0`.
-/

open Complex Real ComplexConjugate

namespace Zalcman

/-- Positivity of `D` on the sector `0 ≤ Im z ≤ Re z` extends to every `z ≠ 0`. -/
theorem D_pos_of_quadrant (h : ∀ z : ℂ, z ≠ 0 → 0 ≤ z.im → z.im ≤ z.re → 0 < D z) (z : ℂ)
    (h0 : z ≠ 0) : 0 < D z := by
  rcases le_or_gt |z.re| |z.im| with hu | hl
  · exact D_pos_upper z h0 hu
  have key (w : ℂ) (hw : w ≠ 0) (hl : |w.im| < |w.re|) (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
      0 < D w := by
    rw [abs_of_nonneg hre, abs_of_nonneg him] at hl
    exact h w hw him hl.le
  rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
  · exact key z h0 hl hre him
  · rw [← D_conj]
    exact key _ (by simpa using h0) (by simpa using hl) (by simpa using hre) (by simpa using him)
  · rw [← D_conj, ← D_neg]
    exact key _ (by simpa using h0) (by simpa using hl) (by simpa using hre) (by simpa using him)
  · rw [← D_neg]
    exact key _ (by simpa using h0) (by simpa using hl) (by simpa using hre) (by simpa using him)

/-- From `D > 0`: `Ψ(t) = (|J₀(t e^{iθ})|² - 1)/t²` is strictly increasing on `t > 0`. -/
theorem psi_strictMono_of (hD : ∀ z : ℂ, z ≠ 0 → 0 < D z) (θ : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ (‖J0 (t * exp (θ * I))‖ ^ 2 - 1) / t ^ 2) (Set.Ioi 0) := by
  set k := exp (θ * I)
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ ↦ J0 (t * k)) (-J1 (t * k) * k) t := by
    have h1 : HasDerivAt (fun s : ℂ ↦ J0 (s * k)) (-J1 (t * k) * (1 * k)) (t : ℂ) :=
      (hasDerivAt_J0 _).comp _ ((hasDerivAt_id _).mul_const k)
    rw [one_mul] at h1
    exact h1.comp_ofReal
  have hΨ (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t : ℝ ↦ (‖J0 (t * k)‖ ^ 2 - 1) / t ^ 2)
      ((2 * inner ℝ (J0 (t * k)) (-J1 (t * k) * k) * t ^ 2 -
        (‖J0 (t * k)‖ ^ 2 - 1) * (↑(2 : ℕ) * t ^ (2 - 1))) / (t ^ 2) ^ 2) t :=
    ((hf t).norm_sq.sub_const 1).div (hasDerivAt_pow 2 t) (by positivity)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun t ht ↦ (hΨ t ht).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioi] at ht
  have ht' : (0 : ℝ) < t := ht
  rw [(hΨ t ht').deriv]
  have hDt := hD (t * k) (mul_ne_zero (by exact_mod_cast ht'.ne') (by simp [k, Complex.exp_ne_zero]))
  have hnum : 2 * inner ℝ (J0 (t * k)) (-J1 (t * k) * k) * t ^ 2 -
      (‖J0 (t * k)‖ ^ 2 - 1) * (↑(2 : ℕ) * t ^ (2 - 1)) = 2 * t * D (t * k) := by
    rw [Complex.inner, D, show (t : ℂ) * k * J1 (t * k) * conj (J0 (t * k)) =
      (t : ℂ) * (k * J1 (t * k) * conj (J0 (t * k))) by ring, Complex.re_ofReal_mul,
      show -J1 (t * k) * k * conj (J0 (t * k)) = -(k * J1 (t * k) * conj (J0 (t * k))) by ring,
      Complex.neg_re]
    push_cast
    ring
  rw [hnum]
  positivity

/-- From `D > 0`: `J₀(z) = 1` has at most one root on each ray from the origin. -/
theorem zalcman_of (hD : ∀ z : ℂ, z ≠ 0 → 0 < D z) (θ : ℝ) :
    {t : ℝ | 0 < t ∧ besselJ 0 (t * exp (θ * I)) = 1}.Subsingleton := by
  rintro t₁ ⟨h₁, e₁⟩ t₂ ⟨h₂, e₂⟩
  refine (psi_strictMono_of hD θ).injOn h₁ h₂ ?_
  rw [show J0 (t₁ * exp (θ * I)) = 1 from e₁, show J0 (t₂ * exp (θ * I)) = 1 from e₂]
  simp

end Zalcman
