module

public import Hayman678.Common

@[expose] public section

/-!
# Grönwall's area theorem, measure form

For `f ∈ S` let `omitted f = {0} ∪ {u ≠ 0 : u⁻¹ ∉ f(D)}`. We prove `volume (omitted f) ≤ π`, with equality only for
`f z = z / (1 + b z)`.

Route. Let `φ = dslope f 0` (so `f z = z φ(z)`) and `k = 1/φ = z / f`, with Taylor coefficients `aₙ`, `a₀ = 1`.
For `ρ < 1` put `E ρ = {0} ∪ {u ≠ 0 : u⁻¹ ∉ f(closedBall 0 ρ)} ⊇ omitted f`.

* Indicator formula: off a null set of `u`,
  `∮_{|z|=ρ} f'/f² · (1/f - u)⁻¹ dz = 2πi · 1_{E ρ}(u)` (log-derivative integrals, injectivity, Sard for critical
  values).
* Fubini with the Cauchy transform of a disc (`CauchyDisc`):
  `2πi · vol(E ρ ∩ ball M) = π ∮ f'/f² · conj(1/f) dz = (πi/ρ²) ∫₀^{2π} (k - z k') conj k dθ`.
* Parseval: `∫₀^{2π} (k - z k') conj k dθ = 2π Σ (1 - n) |aₙ|² ρ^{2n}`.

Hence `vol(E ρ) ≤ (π/ρ²)(1 - (m-1)|a_m|² ρ^{2m})` for every `m ≥ 1`; let `ρ → 1`.
-/

open MeasureTheory Complex Metric Set Filter Topology
open scoped Real ENNReal Nat Interval

namespace Hayman678

lemma sphere_subset_ball {ρ : ℝ} (hρ1 : ρ < 1) : sphere (0 : ℂ) ρ ⊆ ball 0 1 :=
  sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)

lemma continuous_comp_circleMap {g : ℂ → ℂ} {ρ : ℝ} (hg : ContinuousOn g (ball 0 1)) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : Continuous (fun θ ↦ g (circleMap 0 ρ θ)) :=
  hg.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦ sphere_subset_ball hρ1 (circleMap_mem_sphere 0 hρ0 θ)

/-! ## Parseval on a circle for a function holomorphic on the unit disc -/

section Parseval

/-- Taylor coefficients at `0`. -/
noncomputable def coeff (k : ℂ → ℂ) (n : ℕ) : ℂ := (n ! : ℂ)⁻¹ * iteratedDeriv n k 0

variable {k : ℂ → ℂ} {ρ : ℝ}

lemma hasSum_coeff (hk : DifferentiableOn ℂ k (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ coeff k n * z ^ n) (k z) := by
  convert Complex.hasSum_taylorSeries_on_ball hk hz using 1
  funext n
  simp only [coeff, sub_zero, smul_eq_mul]
  ring

lemma summable_coeff (hk : DifferentiableOn ℂ k (ball 0 1)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n ↦ ‖coeff k n‖ * ρ ^ n) := by
  set r := (ρ + 1) / 2 with hr_def
  have hr0 : 0 < r := by positivity
  have hρr : ρ < r := by linarith
  have hr : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; linarith
  have ht := (hasSum_coeff hk hr).summable.tendsto_atTop_zero.norm
  have hev : ∀ᶠ n in atTop, ‖coeff k n * (r : ℂ) ^ n‖ < 1 := by
    simpa using ht.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ (ρ / r) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).2 hρr)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hn
  have hrn : 0 < r ^ n := pow_pos hr0 n
  rw [Real.norm_of_nonneg (by positivity), div_pow, le_div_iff₀ hrn]
  calc ‖coeff k n‖ * ρ ^ n * r ^ n = (‖coeff k n‖ * r ^ n) * ρ ^ n := by ring
    _ ≤ 1 * ρ ^ n := by gcongr
    _ = ρ ^ n := one_mul _

/-- Termwise integration over `[0, 2π]` under a summable uniform bound. -/
lemma hasSum_integral_of_bound {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {c : ℕ → ℝ} (hc : Summable c)
    (hF : ∀ n, Continuous (F n)) (hb : ∀ n, ∀ θ ∈ Icc 0 (2 * π), ‖F n θ‖ ≤ c n)
    (hs : ∀ θ ∈ Icc 0 (2 * π), HasSum (fun n ↦ F n θ) (g θ)) :
    HasSum (fun n ↦ ∫ θ in (0)..2 * π, F n θ) (∫ θ in (0)..2 * π, g θ) := by
  have hI : ∀ θ ∈ Ι 0 (2 * π), θ ∈ Icc 0 (2 * π) := fun θ hθ ↦ by
    rw [uIoc_of_le (by positivity)] at hθ; exact Ioc_subset_Icc_self hθ
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ c n)
    (fun n ↦ (hF n).aestronglyMeasurable) (fun n ↦ ae_of_all _ fun θ hθ ↦ hb n θ (hI θ hθ))
    (ae_of_all _ fun _ _ ↦ hc) intervalIntegrable_const (ae_of_all _ fun θ hθ ↦ hs θ (hI θ hθ))

lemma integral_monomial (ρ : ℝ) (m n : ℕ) :
    ∫ θ in (0)..2 * π, circleMap 0 ρ θ ^ m * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n =
      if m = n then 2 * π * (ρ : ℂ) ^ (2 * n) else 0 := by
  have hpt : ∀ θ : ℝ, circleMap 0 ρ θ ^ m * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n =
      (ρ : ℂ) ^ (m + n) * exp (((m : ℂ) - n) * I * θ) := fun θ ↦ by
    rw [circleMap_zero, map_mul, Complex.conj_ofReal, ← exp_conj, map_mul, Complex.conj_ofReal,
      conj_I, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, pow_add]
    have : exp (m * (θ * I)) * exp (n * (θ * -I)) = exp (((m : ℂ) - n) * I * θ) := by
      rw [← exp_add]; ring_nf
    rw [← this]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      real_smul, mul_one]
    rw [← two_mul]; push_cast; ring
  · have hc : ((m : ℂ) - n) * I ≠ 0 := mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast h)) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2 : exp (((m : ℂ) - n) * I * (2 * π : ℝ)) = 1 := by
      have := exp_int_mul_two_pi_mul_I ((m : ℤ) - n)
      rw [← this]; push_cast; ring_nf
    rw [h2]; simp

lemma integral_mul_conj_pow (hk : DifferentiableOn ℂ k (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∫ θ in (0)..2 * π, k (circleMap 0 ρ θ) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n =
      2 * π * (ρ : ℂ) ^ (2 * n) * coeff k n := by
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦
    sphere_subset_ball hρ1 (circleMap_mem_sphere 0 hρ0.le θ)
  have hnorm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := fun θ ↦ by rw [norm_circleMap_zero, abs_of_pos hρ0]
  have hS := hasSum_integral_of_bound (F := fun m θ ↦ coeff k m *
      (circleMap 0 ρ θ ^ m * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n))
    (g := fun θ ↦ k (circleMap 0 ρ θ) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n)
    ((summable_coeff hk hρ0.le hρ1).mul_right (ρ ^ n)) (fun m ↦ by fun_prop)
    (fun m θ _ ↦ by simp [hnorm, mul_assoc])
    (fun θ _ ↦ by
      have := (hasSum_coeff hk (hmem θ)).mul_right ((starRingEnd ℂ) (circleMap 0 ρ θ) ^ n)
      simpa [mul_assoc] using this)
  simp_rw [intervalIntegral.integral_const_mul, integral_monomial] at hS
  have hS' : HasSum (fun m ↦ if m = n then coeff k n * (2 * π * (ρ : ℂ) ^ (2 * n)) else 0)
      (coeff k n * (2 * π * (ρ : ℂ) ^ (2 * n))) := hasSum_ite_eq n _
  rw [hS.unique (by convert hS' using 1; funext m; split_ifs with h <;> simp [h])]
  ring

lemma integral_deriv_mul_conj_pow (hk : DifferentiableOn ℂ k (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∫ θ in (0)..2 * π, circleMap 0 ρ θ * deriv k (circleMap 0 ρ θ) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n =
      n * ∫ θ in (0)..2 * π, k (circleMap 0 ρ θ) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n := by
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦
    sphere_subset_ball hρ1 (circleMap_mem_sphere 0 hρ0.le θ)
  set u : ℝ → ℂ := fun θ ↦ (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n with hu
  set v : ℝ → ℂ := fun θ ↦ k (circleMap 0 ρ θ) with hv
  have hdu : ∀ θ, HasDerivAt u (-(n * I) * u θ) θ := fun θ ↦ by
    have h := ((hasDerivAt_circleMap 0 ρ θ).star).pow n
    simp only [Complex.star_def] at h
    convert h using 1
    rcases n with _ | n
    · simp
    · simp only [hu, map_mul, conj_I, pow_succ, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      ring
  have hdv : ∀ θ, HasDerivAt v (deriv k (circleMap 0 ρ θ) * (circleMap 0 ρ θ * I)) θ := fun θ ↦
    ((hk.differentiableAt (isOpen_ball.mem_nhds (hmem θ))).hasDerivAt).comp θ (hasDerivAt_circleMap 0 ρ θ)
  have hcu : Continuous u := by fun_prop
  have hcd : Continuous (fun θ ↦ deriv k (circleMap 0 ρ θ)) :=
    continuous_comp_circleMap (hk.deriv isOpen_ball).continuousOn hρ0.le hρ1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun θ _ ↦ hdu θ) (fun θ _ ↦ hdv θ)
    ((continuous_const.mul hcu).intervalIntegrable _ _)
    ((hcd.mul ((continuous_circleMap 0 ρ).mul continuous_const)).intervalIntegrable _ _)
  have hper : circleMap 0 ρ (2 * π) = circleMap 0 ρ 0 := (periodic_circleMap 0 ρ).eq
  simp only [hu, hv, hper, sub_self, zero_sub] at hibp
  have hL : ∫ θ in (0)..2 * π, (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n *
      (deriv k (circleMap 0 ρ θ) * (circleMap 0 ρ θ * I)) =
      I * ∫ θ in (0)..2 * π, circleMap 0 ρ θ * deriv k (circleMap 0 ρ θ) *
        (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  have hR : ∫ θ in (0)..2 * π, -(n * I) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n * k (circleMap 0 ρ θ) =
      -(n * I) * ∫ θ in (0)..2 * π, k (circleMap 0 ρ θ) * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  rw [hL, hR] at hibp
  have hI : I ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  linear_combination hibp

lemma hasSum_integral_mul_conj (hk : DifferentiableOn ℂ k (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {h : ℝ → ℂ} (hh : Continuous h) :
    HasSum (fun n ↦ (starRingEnd ℂ) (coeff k n) *
        ∫ θ in (0)..2 * π, h θ * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n)
      (∫ θ in (0)..2 * π, h θ * (starRingEnd ℂ) (k (circleMap 0 ρ θ))) := by
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦
    sphere_subset_ball hρ1 (circleMap_mem_sphere 0 hρ0.le θ)
  have hnorm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := fun θ ↦ by rw [norm_circleMap_zero, abs_of_pos hρ0]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hh.continuousOn
  have hS := hasSum_integral_of_bound (F := fun n θ ↦ (starRingEnd ℂ) (coeff k n) *
      (h θ * (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n))
    (g := fun θ ↦ h θ * (starRingEnd ℂ) (k (circleMap 0 ρ θ)))
    ((summable_coeff hk hρ0.le hρ1).mul_right C) (fun n ↦ by fun_prop)
    (fun n θ hθ ↦ by
      simp only [norm_mul, Complex.norm_conj, norm_pow, hnorm]
      have := hC θ hθ
      calc ‖coeff k n‖ * (‖h θ‖ * ρ ^ n) = ‖coeff k n‖ * ρ ^ n * ‖h θ‖ := by ring
        _ ≤ ‖coeff k n‖ * ρ ^ n * C := by gcongr)
    (fun θ _ ↦ by
      have := ((Complex.hasSum_conj'.2 (hasSum_coeff hk (hmem θ))).mul_left (h θ))
      simpa [map_mul, map_pow, mul_left_comm] using this)
  simpa only [intervalIntegral.integral_const_mul] using hS

/-- Parseval for the area integrand: `∫₀^{2π} (k - z k') conj k dθ = 2π Σ (1 - n) |aₙ|² ρ^{2n}` on `|z| = ρ`. -/
theorem hasSum_parseval (hk : DifferentiableOn ℂ k (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ ((2 * π * (1 - n) * ‖coeff k n‖ ^ 2 * ρ ^ (2 * n) : ℝ) : ℂ))
      (∫ θ in (0)..2 * π, (k (circleMap 0 ρ θ) - circleMap 0 ρ θ * deriv k (circleMap 0 ρ θ)) *
        (starRingEnd ℂ) (k (circleMap 0 ρ θ))) := by
  have hck : Continuous (fun θ ↦ k (circleMap 0 ρ θ)) := continuous_comp_circleMap hk.continuousOn hρ0.le hρ1
  have hcd : Continuous (fun θ ↦ deriv k (circleMap 0 ρ θ)) :=
    continuous_comp_circleMap (hk.deriv isOpen_ball).continuousOn hρ0.le hρ1
  have hcz := continuous_circleMap 0 ρ
  have hS := hasSum_integral_mul_conj hk hρ0 hρ1
    (h := fun θ ↦ k (circleMap 0 ρ θ) - circleMap 0 ρ θ * deriv k (circleMap 0 ρ θ)) (hck.sub (hcz.mul hcd))
  convert hS using 1
  funext n
  simp only [sub_mul]
  have hcc : Continuous (fun θ ↦ (starRingEnd ℂ) (circleMap 0 ρ θ) ^ n) :=
    (Complex.continuous_conj.comp hcz).pow n
  rw [intervalIntegral.integral_sub, integral_deriv_mul_conj_pow hk hρ0 hρ1,
    integral_mul_conj_pow hk hρ0 hρ1]
  · have : (starRingEnd ℂ) (coeff k n) * coeff k n = (‖coeff k n‖ : ℂ) ^ 2 := conj_mul' _
    push_cast
    linear_combination (-(2 * π * (ρ : ℂ) ^ (2 * n) * (1 - n))) * this
  · exact (hck.mul hcc).intervalIntegrable _ _
  · exact ((hcz.mul hcd).mul hcc).intervalIntegrable _ _

end Parseval

/-! ## The indicator formula -/

section Indicator

variable {f : ℂ → ℂ} {ρ : ℝ}

lemma IsS.ne_zero (hf : IsS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) : f z ≠ 0 := fun h ↦
  h0 (hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm))

lemma IsS.differentiableOn_deriv (hf : IsS f) : DifferentiableOn ℂ (deriv f) (ball 0 1) :=
  hf.differentiableOn.deriv isOpen_ball

lemma IsS.dslope_ne_zero (hf : IsS f) {z₀ z : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hd : deriv f z₀ ≠ 0)
    (hz : z ∈ ball (0 : ℂ) 1) : dslope f z₀ z ≠ 0 := by
  rcases eq_or_ne z z₀ with rfl | h
  · rwa [dslope_same]
  · rw [dslope_of_ne _ h, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun h' ↦ h (hf.injOn hz hz₀ h')) (sub_ne_zero.2 h)

lemma differentiableAt_logDeriv {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h0 : L z ≠ 0) : DifferentiableAt ℂ (fun z ↦ deriv L z / L z) z :=
  ((hL.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).div
    (hL.differentiableAt (isOpen_ball.mem_nhds hz)) h0

lemma circleIntegral_logDeriv_eq_zero {L : ℂ → ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hL : DifferentiableOn ℂ L (ball 0 1)) (hL0 : ∀ z ∈ closedBall (0 : ℂ) ρ, L z ≠ 0) :
    ∮ z in C(0, ρ), deriv L z / L z = 0 := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (fun z ↦ deriv L z / L z) z := fun z hz ↦
    differentiableAt_logDeriv hL (closedBall_subset_ball hρ1 hz) (hL0 z hz)
  exact circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le countable_empty
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hd z (ball_subset_closedBall hz.1))

lemma circleIntegral_logDeriv_factor {L ψ : ℂ → ℂ} {z₀ : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ0 : ∀ z ∈ closedBall (0 : ℂ) ρ, ψ z ≠ 0)
    (hL : ∀ z, L z = (z - z₀) * ψ z) (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) :
    ∮ z in C(0, ρ), deriv L z / L z = 2 * π * I := by
  have hL' : L = fun z ↦ (z - z₀) * ψ z := funext hL
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ z₀ := by
    rintro z hz rfl
    rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hz₀; linarith
  have hψ0' : ∀ z ∈ sphere (0 : ℂ) ρ, ψ z ≠ 0 := fun z hz ↦ hψ0 z (sphere_subset_closedBall hz)
  have hsub := sphere_subset_ball hρ1
  have heq : EqOn (fun z ↦ deriv L z / L z) (fun z ↦ (z - z₀)⁻¹ + deriv ψ z / ψ z) (sphere 0 ρ) := by
    intro z hz
    have hdψ : HasDerivAt ψ (deriv ψ z) z :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have hdL : HasDerivAt L (1 * ψ z + (z - z₀) * deriv ψ z) z := by
      rw [hL']; exact ((hasDerivAt_id z).sub_const z₀).mul hdψ
    have h1 := sub_ne_zero.2 (hsph z hz)
    have h2 := hψ0' z hz
    simp only [hdL.deriv, hL z]
    field_simp
  rw [circleIntegral.integral_congr hρ0.le heq, circleIntegral.integral_add,
    circleIntegral.integral_sub_inv_of_mem_ball hz₀, circleIntegral_logDeriv_eq_zero hρ0 hρ1 hψ hψ0, add_zero]
  · exact ContinuousOn.circleIntegrable hρ0.le
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.2 (hsph z hz))
  · exact ContinuousOn.circleIntegrable hρ0.le fun z hz ↦
      (differentiableAt_logDeriv hψ (hsub hz) (hψ0' z hz)).continuousAt.continuousWithinAt

lemma circleIntegral_deriv_div_sub_self (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (hd : deriv f z₀ ≠ 0) :
    ∮ z in C(0, ρ), deriv f z / (f z - f z₀) = 2 * π * I := by
  have hz₀' : z₀ ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hz₀
  have h := circleIntegral_logDeriv_factor (L := fun z ↦ f z - f z₀) (ψ := dslope f z₀) hρ0 hρ1
    ((differentiableOn_dslope (isOpen_ball.mem_nhds hz₀')).2 hf.differentiableOn)
    (fun z hz ↦ hf.dslope_ne_zero hz₀' hd (closedBall_subset_ball hρ1 hz))
    (fun z ↦ by rw [← smul_eq_mul, sub_smul_dslope]) hz₀
  simpa using h

lemma circleIntegral_deriv_div_sub_of_notMem (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c : ℂ}
    (hc : c ∉ f '' closedBall 0 ρ) :
    ∮ z in C(0, ρ), deriv f z / (f z - c) = 0 := by
  have h := circleIntegral_logDeriv_eq_zero (L := fun z ↦ f z - c) hρ0 hρ1
    (hf.differentiableOn.sub_const c)
    (fun z hz h' ↦ hc ⟨z, hz, sub_eq_zero.1 h'⟩)
  simpa using h

lemma circleIntegrable_deriv_div (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c : ℂ}
    (hc : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ c) : CircleIntegrable (fun z ↦ deriv f z / (f z - c)) 0 ρ := by
  have hsub := sphere_subset_ball hρ1
  exact ContinuousOn.circleIntegrable hρ0.le ((hf.differentiableOn_deriv.continuousOn.mono hsub).div
    ((hf.differentiableOn.continuousOn.mono hsub).sub continuousOn_const) fun z hz ↦ sub_ne_zero.2 (hc z hz))

/-- The approximating sets: `omitted f ⊆ E f ρ` for every `ρ < 1`. -/
def E (f : ℂ → ℂ) (ρ : ℝ) : Set ℂ := {u | u = 0 ∨ u⁻¹ ∉ f '' closedBall 0 ρ}

/-- Where the indicator formula may fail: inverses of values of `f` on the circle and at critical points. -/
noncomputable def bad (f : ℂ → ℂ) (ρ : ℝ) : Set ℂ :=
  (fun w ↦ w⁻¹) '' (f '' (sphere 0 ρ ∪ {z ∈ ball (0 : ℂ) 1 | deriv f z = 0}))

/-- The kernel `f'(z)/f(z)² · (1/f(z) - u)⁻¹ = f'(z) / (f(z) (1 - u f(z)))`. -/
noncomputable def kernel (f : ℂ → ℂ) (z u : ℂ) : ℂ := deriv f z / f z ^ 2 * ((f z)⁻¹ - u)⁻¹

lemma volume_bad (hf : IsS f) (hρ1 : ρ < 1) : volume (bad f ρ) = 0 := by
  have hcrit : volume (f '' {z ∈ ball (0 : ℂ) 1 | deriv f z = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ ↦ 0) (fun z hz ↦ ?_)
      (fun _ _ ↦ by simp [ContinuousLinearMap.det])
    have h := ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt)
    rw [hz.2] at h
    have h' : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z := by
      convert h.hasFDerivAt.restrictScalars ℝ; ext; simp
    exact h'.hasFDerivWithinAt
  have hsph : volume (f '' sphere (0 : ℂ) ρ) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hf.differentiableOn.mono (sphere_subset_ball hρ1)).restrictScalars ℝ) (Measure.addHaar_sphere _ _ _)
  have hT : volume (f '' (sphere 0 ρ ∪ {z ∈ ball (0 : ℂ) 1 | deriv f z = 0})) = 0 := by
    rw [image_union]; exact measure_union_null hsph hcrit
  set T := f '' (sphere 0 ρ ∪ {z ∈ ball (0 : ℂ) 1 | deriv f z = 0})
  have hinv : volume ((fun w : ℂ ↦ w⁻¹) '' (T \ {0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun w hw ↦ ((differentiableAt_inv (𝕜 := ℂ) hw.2).restrictScalars ℝ).differentiableWithinAt)
      (measure_mono_null sdiff_subset hT)
  refine measure_mono_null (t := (fun w : ℂ ↦ w⁻¹) '' (T \ {0}) ∪ {0}) ?_
    (measure_union_null hinv (measure_singleton 0))
  rintro _ ⟨w, hw, rfl⟩
  rcases eq_or_ne w 0 with rfl | h
  · right; simp
  · left; exact ⟨w, ⟨hw, h⟩, rfl⟩

lemma measurableSet_E (hf : IsS f) (hρ1 : ρ < 1) : MeasurableSet (E f ρ) := by
  have hK : IsCompact (f '' closedBall 0 ρ) := (isCompact_closedBall 0 ρ).image_of_continuousOn
    (hf.differentiableOn.continuousOn.mono (closedBall_subset_ball hρ1))
  exact (measurableSet_singleton 0).union (hK.isClosed.measurableSet.compl.preimage measurable_inv)

lemma omitted_subset_E (hρ1 : ρ < 1) : omitted f ⊆ E f ρ := fun _ hu ↦
  hu.imp_right fun h h' ↦ h (image_mono (closedBall_subset_ball hρ1) h')

/-- The indicator formula. -/
theorem circleIntegral_kernel (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ} (hu : u ∉ bad f ρ) :
    ∮ z in C(0, ρ), kernel f z u = (E f ρ).indicator (fun _ ↦ 2 * π * I) u := by
  have hsub := sphere_subset_ball hρ1
  have hfz : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0 := fun z hz ↦ hf.ne_zero (hsub hz) (by
    rintro rfl; simp at hz; exact hρ0.ne hz)
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hd0 : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  have hself := circleIntegral_deriv_div_sub_self hf hρ0 hρ1 h0ρ hd0
  rw [hf.map_zero] at hself
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [indicator_of_mem (Or.inl rfl), ← hself]
    refine circleIntegral.integral_congr hρ0.le fun z hz ↦ ?_
    have := hfz z hz
    simp only [kernel, sub_zero, inv_inv]
    field_simp
  -- `u⁻¹` is not a value of `f` on the circle
  have hcirc : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ u⁻¹ := by
    intro z hz h
    exact hu ⟨f z, ⟨z, Or.inl hz, rfl⟩, by rw [h]; exact inv_inv u⟩
  have hsplit : ∮ z in C(0, ρ), kernel f z u =
      (∮ z in C(0, ρ), deriv f z / (f z - 0)) - ∮ z in C(0, ρ), deriv f z / (f z - u⁻¹) := by
    rw [← circleIntegral.integral_sub (circleIntegrable_deriv_div hf hρ0 hρ1 fun z hz ↦ hfz z hz)
      (circleIntegrable_deriv_div hf hρ0 hρ1 hcirc)]
    refine circleIntegral.integral_congr hρ0.le fun z hz ↦ ?_
    have h1 := hfz z hz
    have h2 := sub_ne_zero.2 (hcirc z hz)
    have h3 : (f z)⁻¹ - u ≠ 0 := by
      intro h; apply hcirc z hz; rw [sub_eq_zero] at h; rw [← h, inv_inv]
    have h4 : 1 - f z * u ≠ 0 := by
      intro h; apply h3; field_simp; linear_combination h
    have h5 : f z * u - 1 ≠ 0 := by intro h; apply h4; linear_combination -h
    simp only [kernel, sub_zero]
    field_simp
    ring
  rw [hsplit, hself]
  by_cases hE : u ∈ E f ρ
  · rw [indicator_of_mem hE]
    have hc : u⁻¹ ∉ f '' closedBall 0 ρ := hE.resolve_left hu0
    rw [circleIntegral_deriv_div_sub_of_notMem hf hρ0 hρ1 hc, sub_zero]
  · rw [indicator_of_notMem hE]
    simp only [E, mem_ofPred_eq, not_or, not_not] at hE
    obtain ⟨z₀, hz₀, hfz₀⟩ := hE.2
    have hz₀s : z₀ ∉ sphere (0 : ℂ) ρ := fun h ↦ hcirc z₀ h hfz₀
    have hz₀b : z₀ ∈ ball (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff] at hz₀; rw [mem_sphere_zero_iff_norm] at hz₀s
      rw [mem_ball_zero_iff]; exact lt_of_le_of_ne hz₀ hz₀s
    have hd : deriv f z₀ ≠ 0 := fun h ↦
      hu ⟨f z₀, ⟨z₀, Or.inr ⟨closedBall_subset_ball hρ1 hz₀, h⟩, rfl⟩, by rw [hfz₀]; exact inv_inv u⟩
    rw [← hfz₀, circleIntegral_deriv_div_sub_self hf hρ0 hρ1 hz₀b hd, sub_self]

end Indicator

/-! ## Fubini with the Cauchy transform -/

section Fubini

variable {f : ℂ → ℂ} {ρ : ℝ}

lemma lintegral_inv_lt_top (R : ℝ) : ∫⁻ v in ball (0 : ℂ) R, ‖v⁻¹‖ₑ < ⊤ := by
  have h : IntegrableOn (fun v : ℂ ↦ v⁻¹) (ball 0 R) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
      (ae_of_all _ fun v ↦ ?_) measurable_inv.aestronglyMeasurable
    rw [Real.rpow_neg_one, one_mul, norm_inv]
  exact h.hasFiniteIntegral

lemma lintegral_inv_sub_le (a : ℂ) {M : ℝ} (ha : ‖a‖ ≤ M) :
    ∫⁻ u in ball (0 : ℂ) M, ‖(a - u)⁻¹‖ₑ ≤ ∫⁻ v in ball (0 : ℂ) (2 * M), ‖v⁻¹‖ₑ := by
  calc ∫⁻ u in ball (0 : ℂ) M, ‖(a - u)⁻¹‖ₑ
      = ∫⁻ u, (ball (0 : ℂ) M).indicator (fun u ↦ ‖(a - u)⁻¹‖ₑ) u :=
        (lintegral_indicator measurableSet_ball _).symm
    _ ≤ ∫⁻ u, (ball (0 : ℂ) (2 * M)).indicator (fun v ↦ ‖v⁻¹‖ₑ) (a - u) := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ ball (0 : ℂ) M
        · have : a - u ∈ ball (0 : ℂ) (2 * M) := by
            rw [mem_ball_zero_iff] at hu ⊢
            linarith [norm_sub_le a u]
          simp [indicator_of_mem hu, indicator_of_mem this]
        · simp [indicator_of_notMem hu]
    _ = ∫⁻ v, (ball (0 : ℂ) (2 * M)).indicator (fun v ↦ ‖v⁻¹‖ₑ) v := lintegral_sub_left_eq_self _ a
    _ = _ := lintegral_indicator measurableSet_ball _

theorem integral_circleIntegral_kernel (hC : CauchyDisc) (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {M : ℝ}
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖(f z)⁻¹‖ < M) :
    ∫ u in ball (0 : ℂ) M, (∮ z in C(0, ρ), kernel f z u) =
      π * ∮ z in C(0, ρ), deriv f z / f z ^ 2 * (starRingEnd ℂ) (f z)⁻¹ := by
  have hsub := sphere_subset_ball hρ1
  have hfz : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0 := fun z hz ↦ hf.ne_zero (hsub hz) (by
    rintro rfl; simp at hz; exact hρ0.ne hz)
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ0.le
  have hcf : ContinuousOn f (sphere 0 ρ) := hf.differentiableOn.continuousOn.mono hsub
  have hcd : ContinuousOn (deriv f) (sphere 0 ρ) := hf.differentiableOn_deriv.continuousOn.mono hsub
  have hcB : ContinuousOn (fun z ↦ deriv f z / f z ^ 2) (sphere 0 ρ) :=
    hcd.div (hcf.pow 2) fun z hz ↦ pow_ne_zero 2 (hfz z hz)
  obtain ⟨CB, hCB⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hcB
  set A : ℝ → ℂ := fun θ ↦ circleMap 0 ρ θ * I * (deriv f (circleMap 0 ρ θ) / f (circleMap 0 ρ θ) ^ 2)
    with hAdef
  set G : ℝ → ℂ := fun θ ↦ (f (circleMap 0 ρ θ))⁻¹ with hGdef
  have hA : Continuous A := ((continuous_circleMap 0 ρ).mul continuous_const).mul
    (hcB.comp_continuous (continuous_circleMap 0 ρ) hmem)
  have hG : Continuous G :=
    (hcf.comp_continuous (continuous_circleMap 0 ρ) hmem).inv₀ fun θ ↦ hfz _ (hmem θ)
  have hAb : ∀ θ, ‖A θ‖ ≤ ρ * CB := fun θ ↦ by
    simp only [hAdef, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hρ0]
    exact mul_le_mul_of_nonneg_left (hCB _ (hmem θ)) hρ0.le
  have hGM : ∀ θ, ‖G θ‖ < M := fun θ ↦ hM _ (hmem θ)
  set μ := volume.restrict (ball (0 : ℂ) M)
  set ν := volume.restrict (Ioc (0 : ℝ) (2 * π))
  set F : ℂ → ℝ → ℂ := fun u θ ↦ A θ * (G θ - u)⁻¹ with hFdef
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    ((hA.measurable.comp measurable_snd).mul
      ((hG.measurable.comp measurable_snd).sub measurable_fst).inv).aestronglyMeasurable
  have hK := lintegral_inv_lt_top (2 * M)
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    calc ∫⁻ θ, ∫⁻ u, ‖Function.uncurry F (u, θ)‖ₑ ∂μ ∂ν
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (ρ * CB) * (∫⁻ v in ball (0 : ℂ) (2 * M), ‖v⁻¹‖ₑ) ∂ν := by
          refine lintegral_mono fun θ ↦ ?_
          simp only [Function.uncurry_apply_pair, hFdef, eNorm_mul]
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          refine mul_le_mul' ?_ (lintegral_inv_sub_le _ (hGM θ).le)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hAb θ)
      _ < ⊤ := by
          rw [lintegral_const]
          refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK) ?_
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hL : ∀ u, ∮ z in C(0, ρ), kernel f z u = ∫ θ, F u θ ∂ν := by
    intro u
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp only [deriv_circleMap, kernel, smul_eq_mul, hFdef, hAdef, hGdef]
    ring
  have hR : ∀ θ, ∫ u, F u θ ∂μ = A θ * (π * (starRingEnd ℂ) (G θ)) := by
    intro θ
    rw [integral_const_mul, hC M (G θ) (hGM θ)]
  calc ∫ u in ball (0 : ℂ) M, (∮ z in C(0, ρ), kernel f z u)
      = ∫ u, ∫ θ, F u θ ∂ν ∂μ := integral_congr_ae (ae_of_all _ hL)
    _ = ∫ θ, ∫ u, F u θ ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ θ, A θ * (π * (starRingEnd ℂ) (G θ)) ∂ν := integral_congr_ae (ae_of_all _ hR)
    _ = _ := by
      rw [circleIntegral, intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      simp only [deriv_circleMap, smul_eq_mul, hAdef, hGdef]
      ring

end Fubini

/-! ## The area formula and the theorem -/

section Area

variable {f : ℂ → ℂ} {ρ : ℝ}

/-- `k = z / f`. -/
noncomputable def kOf (f : ℂ → ℂ) (z : ℂ) : ℂ := (dslope f 0 z)⁻¹

lemma IsS.differentiableOn_dslope (hf : IsS f) : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
  (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 hf.differentiableOn

lemma IsS.dslope_zero_ne (hf : IsS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.dslope_ne_zero (mem_ball_self one_pos) (by rw [hf.deriv_zero]; exact one_ne_zero) hz

lemma IsS.differentiableOn_kOf (hf : IsS f) : DifferentiableOn ℂ (kOf f) (ball 0 1) :=
  hf.differentiableOn_dslope.inv fun _ hz ↦ hf.dslope_zero_ne hz

lemma IsS.coeff_zero (hf : IsS f) : coeff (kOf f) 0 = 1 := by
  simp [coeff, kOf, dslope_same, hf.deriv_zero]

lemma IsS.eq_mul_dslope (hf : IsS f) (z : ℂ) : f z = z * dslope f 0 z := by
  have := sub_smul_dslope f 0 z
  rw [hf.map_zero, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma IsS.eq_div_kOf (hf : IsS f) (z : ℂ) : f z = z / kOf f z := by
  rw [kOf, div_inv_eq_mul, hf.eq_mul_dslope]

lemma circleIntegral_eq_parseval (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∮ z in C(0, ρ), deriv f z / f z ^ 2 * (starRingEnd ℂ) (f z)⁻¹ =
      I / (ρ : ℂ) ^ 2 * ∫ θ in (0)..2 * π, (kOf f (circleMap 0 ρ θ) -
        circleMap 0 ρ θ * deriv (kOf f) (circleMap 0 ρ θ)) * (starRingEnd ℂ) (kOf f (circleMap 0 ρ θ)) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [deriv_circleMap, smul_eq_mul]
  set z := circleMap 0 ρ θ
  have hz : z ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ0.le θ
  have hz1 : z ∈ ball (0 : ℂ) 1 := sphere_subset_ball hρ1 hz
  have hz0 : z ≠ 0 := by rintro h; rw [h] at hz; simp at hz; exact hρ0.ne hz
  have hnz : ‖z‖ = ρ := by simpa using hz
  have hconj : (starRingEnd ℂ) z = (ρ : ℂ) ^ 2 / z := by
    rw [eq_div_iff hz0, conj_mul', hnz]
  have hg0 := hf.dslope_zero_ne hz1
  have hdg : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt
  have hdf : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    ((hasDerivAt_id z).mul hdg).congr_of_eventuallyEq (Eventually.of_forall hf.eq_mul_dslope)
  have hdk : HasDerivAt (kOf f) (-deriv (dslope f 0) z / dslope f 0 z ^ 2) z := hdg.inv hg0
  have hgc : (starRingEnd ℂ) (dslope f 0 z) ≠ 0 := (map_ne_zero _).2 hg0
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  rw [hdf.deriv, hdk.deriv, hf.eq_mul_dslope z]
  simp only [kOf, map_inv₀, map_mul, hconj]
  field_simp
  ring

/-- The area formula, as a bound: `vol(E ρ ∩ ball M) ≤ (π/ρ²)(1 - (m-1)|a_m|² ρ^{2m})` for `m ≥ 1`. -/
theorem volume_E_inter_le (hC : CauchyDisc) (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {M : ℝ}
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖(f z)⁻¹‖ < M) {m : ℕ} (hm : 1 ≤ m) :
    volume (E f ρ ∩ ball 0 M) ≤
      ENNReal.ofReal (π / ρ ^ 2 * (1 - (m - 1) * ‖coeff (kOf f) m‖ ^ 2 * ρ ^ (2 * m))) := by
  have hE := measurableSet_E hf hρ1
  set V := (volume (E f ρ ∩ ball 0 M)).toReal with hV
  have h1 : ∫ u in ball (0 : ℂ) M, (∮ z in C(0, ρ), kernel f z u) = V • (2 * π * I) := by
    have hae : ∀ᵐ u ∂volume.restrict (ball (0 : ℂ) M),
        (∮ z in C(0, ρ), kernel f z u) = (E f ρ).indicator (fun _ ↦ 2 * π * I) u := by
      refine ae_restrict_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_bad hf hρ1)] with u hu
      exact circleIntegral_kernel hf hρ0 hρ1 hu
    rw [integral_congr_ae hae, integral_indicator_const _ hE, measureReal_def,
      Measure.restrict_apply hE]
  rw [integral_circleIntegral_kernel hC hf hρ0 hρ1 hM, circleIntegral_eq_parseval hf hρ0 hρ1] at h1
  have hP := hasSum_parseval hf.differentiableOn_kOf hρ0 hρ1
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hPV : (∫ θ in (0)..2 * π, (kOf f (circleMap 0 ρ θ) -
        circleMap 0 ρ θ * deriv (kOf f) (circleMap 0 ρ θ)) * (starRingEnd ℂ) (kOf f (circleMap 0 ρ θ))) =
      ((2 * ρ ^ 2 * V : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [real_smul] at h1
    push_cast
    field_simp at h1
    linear_combination h1
  rw [hPV, Complex.hasSum_ofReal] at hP
  have hle := sum_le_hasSum ({0, m} : Finset ℕ) (fun n hn ↦ ?_) hP.neg
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ m)] at hle
    simp only [hf.coeff_zero, norm_one, CharP.cast_eq_zero, sub_zero, mul_one, one_pow,
      mul_zero, pow_zero] at hle
    have hfin : volume (E f ρ ∩ ball 0 M) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top |>.ne
    rw [← ENNReal.ofReal_toReal hfin, ← hV]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ2 : 0 < ρ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ2]
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn.1
    have : 2 * π * (1 - n) * ‖coeff (kOf f) n‖ ^ 2 * ρ ^ (2 * n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)) (by positivity)
    linarith

theorem volume_omitted_le_aux (hC : CauchyDisc) (hf : IsS f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m) :
    volume (omitted f) ≤
      ENNReal.ofReal (π / ρ ^ 2 * (1 - (m - 1) * ‖coeff (kOf f) m‖ ^ 2 * ρ ^ (2 * m))) := by
  obtain ⟨C, hCb⟩ : ∃ C, ∀ z ∈ sphere (0 : ℂ) ρ, ‖(f z)⁻¹‖ ≤ C := by
    have hsub : sphere (0 : ℂ) ρ ⊆ ball 0 1 := fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff]; linarith
    have hcont : ContinuousOn (fun z ↦ (f z)⁻¹) (sphere (0 : ℂ) ρ) := by
      refine (hf.differentiableOn.continuousOn.mono hsub).inv₀ fun z hz ↦ hf.ne_zero (hsub hz) ?_
      rintro rfl; simp at hz; exact hρ0.ne hz
    exact (isCompact_sphere 0 ρ).exists_bound_of_continuousOn hcont
  have hmono : Monotone (fun n : ℕ ↦ E f ρ ∩ ball (0 : ℂ) (C + 1 + n)) := fun a b hab ↦
    inter_subset_inter_right _ (ball_subset_ball (by gcongr))
  have hU : E f ρ = ⋃ n : ℕ, E f ρ ∩ ball (0 : ℂ) (C + 1 + n) := by
    ext u
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff, exists_and_left, iff_self_and]
    intro _
    obtain ⟨n, hn⟩ := exists_nat_gt (‖u‖ - C - 1)
    exact ⟨n, by linarith⟩
  calc volume (omitted f) ≤ volume (E f ρ) := measure_mono (omitted_subset_E hρ1)
    _ = ⨆ n : ℕ, volume (E f ρ ∩ ball (0 : ℂ) (C + 1 + n)) := by
      conv_lhs => rw [hU]
      exact hmono.measure_iUnion
    _ ≤ _ := iSup_le fun n ↦ volume_E_inter_le hC hf hρ0 hρ1
      (fun z hz ↦ by linarith [hCb z hz, (n.cast_nonneg : (0 : ℝ) ≤ n)]) hm

/-- Grönwall's area theorem, measure form. -/
theorem volume_omitted_le (hC : CauchyDisc) {f : ℂ → ℂ} (hf : IsS f) :
    volume (omitted f) ≤ ENNReal.ofReal Real.pi := by
  have h : ∀ ρ ∈ Ioo (0 : ℝ) 1, volume (omitted f) ≤ ENNReal.ofReal (π / ρ ^ 2) := fun ρ hρ ↦ by
    simpa using volume_omitted_le_aux hC hf hρ.1 hρ.2 (m := 1) le_rfl
  have ht : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (π / ρ ^ 2)) (𝓝[<] 1) (𝓝 (ENNReal.ofReal π)) := by
    have : Tendsto (fun ρ : ℝ ↦ π / ρ ^ 2) (𝓝 1) (𝓝 (π / 1 ^ 2)) :=
      tendsto_const_nhds.div ((continuous_pow 2).tendsto 1) (by norm_num)
    have := (ENNReal.continuous_ofReal.tendsto _).comp (this.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
    simpa [Function.comp_def] using this
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ using h ρ hρ

/-- The equality case. `G(ζ) = ζ + b` means `f z = z / (1 + b z)`. -/
theorem eq_of_volume_omitted (hC : CauchyDisc) {f : ℂ → ℂ} (hf : IsS f)
    (h : volume (omitted f) = ENNReal.ofReal Real.pi) :
    ∃ b : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = z / (1 + b * z) := by
  have key : ∀ m, 2 ≤ m → coeff (kOf f) m = 0 := by
    intro m hm
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (m - 1) * ‖coeff (kOf f) m‖ ^ 2 := ⟨_, rfl⟩
    have h1 : ∀ ρ ∈ Ioo (0 : ℝ) 1, c * ρ ^ (2 * m) ≤ 1 - ρ ^ 2 := by
      intro ρ hρ
      have h2 := h ▸ volume_omitted_le_aux hC hf hρ.1 hρ.2 (m := m) (by omega)
      rw [← hc] at h2
      rcases (ENNReal.ofReal_le_ofReal_iff').1 h2 with h' | h'
      · have hρ2 : 0 < ρ ^ 2 := by have := hρ.1; positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ2] at h'
        have : π * (ρ ^ 2 - (1 - c * ρ ^ (2 * m))) ≤ 0 := by linarith
        have := nonpos_of_mul_nonpos_right this Real.pi_pos
        linarith
      · linarith [Real.pi_pos]
    have hT1 : Tendsto (fun ρ : ℝ ↦ c * ρ ^ (2 * m)) (𝓝[<] 1) (𝓝 c) := by
      have : Continuous (fun ρ : ℝ ↦ c * ρ ^ (2 * m)) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    have hT2 : Tendsto (fun ρ : ℝ ↦ 1 - ρ ^ 2) (𝓝[<] 1) (𝓝 0) := by
      have : Continuous (fun ρ : ℝ ↦ 1 - ρ ^ 2) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim : c ≤ 0 := le_of_tendsto_of_tendsto hT1 hT2 (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ using h1 ρ hρ)
    have hm1 : (0 : ℝ) < m - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hsq : ‖coeff (kOf f) m‖ ^ 2 ≤ 0 := by
      by_contra hx
      have := mul_pos hm1 (lt_of_not_ge hx)
      linarith
    simpa using hsq
  refine ⟨coeff (kOf f) 1, fun z hz ↦ ?_⟩
  have hs := hasSum_coeff hf.differentiableOn_kOf hz
  have hs' : HasSum (fun n ↦ coeff (kOf f) n * z ^ n) (∑ n ∈ ({0, 1} : Finset ℕ), coeff (kOf f) n * z ^ n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [key n (by omega), zero_mul]
  rw [hf.eq_div_kOf z, hs.unique hs']
  simp [hf.coeff_zero, mul_comm]

end Area

end Hayman678
