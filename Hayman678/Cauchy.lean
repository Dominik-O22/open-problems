module

public import Hayman678.Common

@[expose] public section

/-!
# Hayman-Lingham 6.78: the Cauchy transform of a disc

`cauchyDisc`: for `|a| < M`, `∫_{|w|<M} (a - w)⁻¹ dA(w) = π · conj a`.

In polar coordinates `w = r e^{iθ}` the inner integral is `2π r` times the circle average of `(a - ·)⁻¹` over `|w| = r`.
That average is `1/a` for `r < |a|` (mean value property) and `0` for `r > |a|` (on the circle `(a - w)⁻¹` is the
conjugate of `-w / (r² - conj a · w)`, holomorphic on the closed disc and zero at the centre). So the integral is
`∫₀^{|a|} 2π r / a dr = π |a|² / a = π conj a`.
-/

open MeasureTheory Metric Set Complex
open scoped Real

namespace Hayman678

/-- Mean value property: inside `|w| < |a|` the function `(a - w)⁻¹` is holomorphic, so its circle average is `1/a`. -/
lemma circleAverage_inv_sub_of_lt {a : ℂ} {r : ℝ} (hr : |r| < ‖a‖) :
    Real.circleAverage (fun w ↦ (a - w)⁻¹) 0 r = a⁻¹ := by
  have hd : DifferentiableOn ℂ (fun w ↦ (a - w)⁻¹) (closedBall 0 |r|) := fun w hw ↦ by
    have : a - w ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      subst h
      rw [mem_closedBall, dist_zero_right] at hw
      linarith
    exact (((differentiableAt_const a).sub differentiableAt_id).inv this).differentiableWithinAt
  simpa using (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleAverage

/-- For `|a| < r` the circle average of `(a - w)⁻¹` over `|w| = r` vanishes. -/
lemma circleAverage_inv_sub_of_gt {a : ℂ} {r : ℝ} (hr : ‖a‖ < r) :
    Real.circleAverage (fun w ↦ (a - w)⁻¹) 0 r = 0 := by
  have hr0 : 0 < r := (norm_nonneg a).trans_lt hr
  set h : ℂ → ℂ := fun w ↦ -w / ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * w) with h_def
  have hden : ∀ w ∈ closedBall (0 : ℂ) r, (r : ℂ) ^ 2 - (starRingEnd ℂ) a * w ≠ 0 := by
    intro w hw h0
    have h2 := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h2
    rw [mem_closedBall, dist_zero_right] at hw
    nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg a), mul_lt_mul_of_pos_right hr hr0]
  have hd : DifferentiableOn ℂ h (closedBall 0 r) := fun w hw ↦ by
    have := hden w hw
    exact (DifferentiableAt.div (c := fun w : ℂ ↦ -w)
      (d := fun w : ℂ ↦ (r : ℂ) ^ 2 - (starRingEnd ℂ) a * w) (by fun_prop) (by fun_prop) this).differentiableWithinAt
  have heq : EqOn (fun w ↦ (a - w)⁻¹) ((starRingEnd ℂ) ∘ h) (sphere 0 |r|) := by
    intro w hw
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have haw : a - w ≠ 0 := by
      intro h0; rw [sub_eq_zero] at h0; subst h0; linarith
    have hconj : (starRingEnd ℂ) w = (r : ℂ) ^ 2 / w := by
      rw [eq_div_iff hw0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      push_cast; ring
    simp only [Function.comp, h_def, map_div₀, map_neg, map_sub, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_conj, hconj]
    have hr2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [show (r : ℂ) ^ 2 - a * ((r : ℂ) ^ 2 / w) = (r : ℂ) ^ 2 * (w - a) / w by field_simp]
    have hwa : w - a ≠ 0 := fun h0 ↦ haw (by rw [sub_eq_zero] at h0 ⊢; exact h0.symm)
    field_simp
    ring
  have hci : CircleIntegrable h 0 r :=
    (hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
  rw [Real.circleAverage_congr_sphere heq]
  have hL := (Complex.conjCLE.toContinuousLinearMap).circleAverage_comp_comm hci
  have hcomp : ((Complex.conjCLE.toContinuousLinearMap) ∘ h) = (starRingEnd ℂ) ∘ h := rfl
  rw [hcomp] at hL
  rw [hL, ((hd.mono (closure_ball_subset_closedBall.trans (by rw [abs_of_pos hr0])))).diffContOnCl.circleAverage]
  simp [h_def]

/-- The integral over `(-π, π)` of a function on the circle `|w| = r` is `2π` times its circle average. -/
lemma integral_Ioo_circleMap (g : ℂ → ℂ) (r : ℝ) :
    ∫ θ in Ioo (-π) π, g (circleMap 0 r θ) = (2 * π : ℝ) • Real.circleAverage g 0 r := by
  rw [Real.circleAverage_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h := ((periodic_circleMap 0 r).comp g).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  exact h

lemma polarCoord_symm_eq_circleMap (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [circleMap, Complex.exp_mul_I]

lemma continuous_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have : ⇑Complex.polarCoord.symm = fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) :=
    funext Complex.polarCoord_symm_apply
  rw [this]
  fun_prop

/-- `(a - w)⁻¹` is integrable on every disc: `|w|⁻¹` is locally integrable in the plane. -/
lemma integrableOn_inv_sub_ball (a : ℂ) (M : ℝ) : IntegrableOn (fun w ↦ (a - w)⁻¹) (ball (0 : ℂ) M) := by
  have hloc : LocallyIntegrable (fun w : ℂ ↦ w⁻¹) volume :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
      (Filter.Eventually.of_forall fun w ↦ by simp [Real.rpow_neg_one]) measurable_inv.aestronglyMeasurable
  have h1 : IntegrableOn (fun w : ℂ ↦ w⁻¹) (closedBall 0 (‖a‖ + |M|)) :=
    hloc.integrableOn_isCompact (isCompact_closedBall _ _)
  have h2 := ((Measure.measurePreserving_sub_left volume a).integrableOn_comp_preimage
    (Homeomorph.subLeft a).measurableEmbedding).mpr h1
  refine h2.mono_set fun w hw ↦ ?_
  rw [mem_ball, dist_zero_right] at hw
  simp only [mem_preimage, mem_closedBall, dist_zero_right]
  calc ‖a - w‖ ≤ ‖a‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [le_abs_self M]

theorem cauchyDisc : CauchyDisc := by
  intro M a ha
  set f : ℂ → ℂ := (ball (0 : ℂ) M).indicator fun w ↦ (a - w)⁻¹ with hf_def
  have hfm : Measurable f := ((measurable_const.sub measurable_id).inv).indicator measurableSet_ball
  have hint : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_inv_sub_ball a M)
  have hint' : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p)) polarCoord.target := by
    refine ⟨(measurable_fst.smul (hfm.comp continuous_polarCoord_symm.measurable)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun polarCoord.open_target.measurableSet
      (g := fun p ↦ ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ) ?_,
      Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖f z‖ₑ)]
    · exact hint.hasFiniteIntegral
    · intro p hp
      have : 0 < p.1 := hp.1
      simp only [Complex.real_smul, eNorm_mul, smul_eq_mul]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg this.le]
  -- the radial profile: `2π r / a` for `r < |a|`, else `0`
  set G : ℝ → ℂ := (Ioo 0 ‖a‖).indicator fun r ↦ ((2 * π * r : ℝ) : ℂ) * a⁻¹ with hG_def
  have hinner : ∀ r ∈ Ioi (0 : ℝ), r ≠ ‖a‖ → ∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ)) = G r := by
    intro r hr hra
    have hr0 : 0 < r := hr
    have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr0]
    simp_rw [polarCoord_symm_eq_circleMap]
    by_cases hrM : r < M
    · have hf' : ∀ θ, f (circleMap 0 r θ) = (a - circleMap 0 r θ)⁻¹ := fun θ ↦ by
        simp [hf_def, hnorm, hrM]
      simp_rw [hf']
      rw [integral_smul, integral_Ioo_circleMap (fun w ↦ (a - w)⁻¹)]
      rcases lt_or_gt_of_ne hra with h | h
      · rw [circleAverage_inv_sub_of_lt (by rwa [abs_of_pos hr0])]
        simp [hG_def, hr0, h]
        ring
      · rw [circleAverage_inv_sub_of_gt h]
        simp [hG_def, h.le.not_gt]
    · have hf' : ∀ θ, f (circleMap 0 r θ) = 0 := fun θ ↦ by
        simp [hf_def, hnorm, hrM]
      have : ¬ r < ‖a‖ := fun h ↦ hrM (h.trans ha)
      simp [hf', hG_def, this]
  have hG : ∫ r in Ioi (0 : ℝ), G r = (Real.pi : ℂ) * (starRingEnd ℂ) a := by
    rw [hG_def, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (norm_nonneg a),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_id]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hconj : (starRingEnd ℂ) a = (‖a‖ : ℂ) ^ 2 / a := by
      rw [eq_div_iff ha0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hconj]
    push_cast
    field_simp
    ring
  rw [← integral_indicator measurableSet_ball, ← hf_def, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hint', ← hG]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ‖a‖)] with r hr hr0
  exact hinner r hr0 hr

end Hayman678
