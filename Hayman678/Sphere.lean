module

public import Hayman678.Defs

@[expose] public section

/-!
# Hayman-Lingham 6.78: facts about spherical area

* `sphMeasure_ball_one`: the unit disc has spherical area `2π`.
* `sphMeasure_inv_image`: inversion `w ↦ 1/w` preserves spherical area.
* `sphMeasure_univ`: the whole plane has spherical area `4π`.
* `sphMeasure_le_of_volume_le`, `sphMeasure_lt_of_volume_lt`: bathtub. The density `4/(1+|w|²)²` is `≥ 1` on the unit
  disc and `≤ 1` off it, so among sets of area at most `π` the unit disc has the largest spherical area.
* `eq_zero_of_sphMeasure_closedBall`: a closed disc of radius 1 has spherical area `2π` only when centred at `0`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Hayman678

lemma sphMeasure_apply (s : Set ℂ) : sphMeasure s = ∫⁻ w in s, ENNReal.ofReal (sphDensity w) :=
  withDensity_apply' _ s

lemma continuous_sphDensity : Continuous sphDensity := by
  unfold sphDensity
  exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2) fun w ↦ (by positivity : (1 + ‖w‖ ^ 2) ^ 2 ≠ 0)

lemma measurable_sphDensity_ennreal : Measurable fun w ↦ ENNReal.ofReal (sphDensity w) :=
  continuous_sphDensity.measurable.ennreal_ofReal

lemma sphMeasure_absolutelyContinuous : sphMeasure ≪ volume :=
  withDensity_absolutelyContinuous _ _

lemma sphDensity_le_one {w : ℂ} (h : 1 ≤ ‖w‖) : ENNReal.ofReal (sphDensity w) ≤ 1 := by
  rw [ENNReal.ofReal_le_one, sphDensity, div_le_one (by positivity)]
  nlinarith [mul_le_mul h h zero_le_one (norm_nonneg w)]

lemma sphDensity_lt_one {w : ℂ} (h : 1 < ‖w‖) : ENNReal.ofReal (sphDensity w) < 1 := by
  rw [ENNReal.ofReal_lt_one, sphDensity, div_lt_one (by positivity)]
  nlinarith [mul_lt_mul'' h h zero_le_one zero_le_one]

lemma one_le_sphDensity {w : ℂ} (h : ‖w‖ ≤ 1) : 1 ≤ ENNReal.ofReal (sphDensity w) := by
  rw [ENNReal.one_le_ofReal, sphDensity, one_le_div (by positivity)]
  nlinarith [mul_le_mul h h (norm_nonneg w) zero_le_one, sq_nonneg ‖w‖]

lemma volume_ball_one : volume (ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
  rw [Complex.volume_ball, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp

/-- `∫₀¹ 4y/(1+y²)² dy = 1`. -/
lemma integral_radial_ball : ∫ y in (0 : ℝ)..1, y * (4 / (1 + y ^ 2) ^ 2) = 1 := by
  have h : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -2 * (1 + y ^ 2)⁻¹) (y * (4 / (1 + y ^ 2) ^ 2)) y := by
    intro y _
    have h1 : 1 + y ^ 2 ≠ 0 := by positivity
    convert (((hasDerivAt_pow 2 y).const_add 1).inv h1).const_mul (-2) using 1
    field_simp
    ring
  have hc : Continuous fun y : ℝ ↦ y * (4 / (1 + y ^ 2) ^ 2) :=
    continuous_id.mul (continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      fun y : ℝ ↦ (by positivity : (1 + y ^ 2) ^ 2 ≠ 0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  norm_num

theorem sphMeasure_ball_one : sphMeasure (ball (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have hint : IntegrableOn sphDensity (ball (0 : ℂ) 1) :=
    (continuous_sphDensity.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  rw [sphMeasure_apply, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun w ↦ by unfold sphDensity; positivity)]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  have hrad : (ball (0 : ℂ) 1).indicator sphDensity =
      fun w ↦ (Iio (1 : ℝ)).indicator (fun y ↦ 4 / (1 + y ^ 2) ^ 2) ‖w‖ := by
    ext w; simp [indicator, sphDensity]
  rw [hrad, integral_fun_norm_addHaar volume (fun y ↦ (Iio (1 : ℝ)).indicator (fun y ↦ 4 / (1 + y ^ 2) ^ 2) y),
    Complex.finrank_real_complex]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real]
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Iio (1 : ℝ)).indicator (fun y ↦ 4 / (1 + y ^ 2) ^ 2) y = 1 := by
    have : (fun y : ℝ ↦ y ^ (2 - 1) • (Iio (1 : ℝ)).indicator (fun y ↦ 4 / (1 + y ^ 2) ^ 2) y) =
        (Iio (1 : ℝ)).indicator (fun y ↦ y * (4 / (1 + y ^ 2) ^ 2)) := by
      ext y; by_cases hy : y < 1 <;> simp [hy]
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_radial_ball]
  rw [hvol, h1]
  simp

/-- Off the unit disc the density is at most `1`. -/
lemma lintegral_diff_ball_le (E : Set ℂ) :
    ∫⁻ w in E \ ball 0 1, ENNReal.ofReal (sphDensity w) ≤ volume (E \ ball 0 1) := by
  calc _ ≤ ∫⁻ _ in E \ ball 0 1, 1 :=
        setLIntegral_mono measurable_const fun w hw ↦ sphDensity_le_one (by simpa using hw.2)
    _ = _ := setLIntegral_one _

/-- On the unit disc the density is at least `1`. -/
lemma volume_ball_diff_le (E : Set ℂ) :
    volume (ball 0 1 \ E) ≤ ∫⁻ w in ball 0 1 \ E, ENNReal.ofReal (sphDensity w) := by
  calc _ = ∫⁻ _ in ball 0 1 \ E, 1 := (setLIntegral_one _).symm
    _ ≤ _ := setLIntegral_mono measurable_sphDensity_ennreal fun w hw ↦
        one_le_sphDensity (mem_ball_zero_iff.mp hw.1).le

/-- The bathtub comparison: if the part of `E` outside the unit disc carries at most `X` of density, and `X` is less
than the area of the part of the disc missed by `E`, then `E` has spherical area below `2π`. -/
lemma sphMeasure_lt_of_lintegral_diff (E : Set ℂ) (hE : MeasurableSet E) {X : ℝ≥0∞}
    (h₁ : ∫⁻ w in E \ ball 0 1, ENNReal.ofReal (sphDensity w) ≤ X) (h₂ : X < volume (ball 0 1 \ E)) :
    sphMeasure E < ENNReal.ofReal (2 * Real.pi) := by
  have hsplitE := lintegral_inter_add_sdiff (μ := volume) (fun w ↦ ENNReal.ofReal (sphDensity w)) E
    (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have hsplitK := lintegral_inter_add_sdiff (μ := volume) (fun w ↦ ENNReal.ofReal (sphDensity w)) (ball (0 : ℂ) 1) hE
  have hK := sphMeasure_ball_one
  rw [sphMeasure_apply] at hK ⊢
  rw [← hsplitE, ← hK, ← hsplitK, inter_comm]
  have ha : ∫⁻ w in ball 0 1 ∩ E, ENNReal.ofReal (sphDensity w) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top ?_
    rw [← hK, ← hsplitK]
    exact le_self_add
  exact ENNReal.add_lt_add_left ha ((h₁.trans_lt h₂).trans_le (volume_ball_diff_le E))

lemma sphMeasure_le_of_lintegral_diff (E : Set ℂ) (hE : MeasurableSet E) {X : ℝ≥0∞}
    (h₁ : ∫⁻ w in E \ ball 0 1, ENNReal.ofReal (sphDensity w) ≤ X) (h₂ : X ≤ volume (ball 0 1 \ E)) :
    sphMeasure E ≤ ENNReal.ofReal (2 * Real.pi) := by
  have hsplitE := lintegral_inter_add_sdiff (μ := volume) (fun w ↦ ENNReal.ofReal (sphDensity w)) E
    (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have hsplitK := lintegral_inter_add_sdiff (μ := volume) (fun w ↦ ENNReal.ofReal (sphDensity w)) (ball (0 : ℂ) 1) hE
  have hK := sphMeasure_ball_one
  rw [sphMeasure_apply] at hK ⊢
  rw [← hsplitE, ← hK, ← hsplitK, inter_comm]
  exact add_le_add le_rfl ((h₁.trans h₂).trans (volume_ball_diff_le E))

/-- Area outside the unit disc versus area of the disc missed: the first is at most the second when `vol E ≤ π`. -/
lemma volume_diff_le (E : Set ℂ) (hE : MeasurableSet E) (h : volume E ≤ ENNReal.ofReal Real.pi) :
    volume (E \ ball 0 1) ≤ volume (ball 0 1 \ E) := by
  have h1 := measure_inter_add_sdiff (μ := volume) E (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have h2 := measure_inter_add_sdiff (μ := volume) (ball (0 : ℂ) 1) hE
  rw [inter_comm] at h2
  have hfin : volume (E ∩ ball 0 1) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rwa [← ENNReal.add_le_add_iff_left hfin, h1, h2, volume_ball_one]

lemma volume_diff_lt (E : Set ℂ) (hE : MeasurableSet E) (h : volume E < ENNReal.ofReal Real.pi) :
    volume (E \ ball 0 1) < volume (ball 0 1 \ E) := by
  have h1 := measure_inter_add_sdiff (μ := volume) E (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have h2 := measure_inter_add_sdiff (μ := volume) (ball (0 : ℂ) 1) hE
  rw [inter_comm] at h2
  have hfin : volume (E ∩ ball 0 1) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rwa [← ENNReal.add_lt_add_iff_left hfin, h1, h2, volume_ball_one]

/-- `Sphere.lean`: bathtub. Among sets of area at most `π`, the unit disc has the largest spherical area, `2π`. -/
theorem sphMeasure_le_of_volume_le (E : Set ℂ) (hE : MeasurableSet E) (h : volume E ≤ ENNReal.ofReal Real.pi) :
    sphMeasure E ≤ ENNReal.ofReal (2 * Real.pi) :=
  sphMeasure_le_of_lintegral_diff E hE (lintegral_diff_ball_le E) (volume_diff_le E hE h)

/-- `Sphere.lean`: strict bathtub. -/
theorem sphMeasure_lt_of_volume_lt (E : Set ℂ) (hE : MeasurableSet E) (h : volume E < ENNReal.ofReal Real.pi) :
    sphMeasure E < ENNReal.ofReal (2 * Real.pi) :=
  sphMeasure_lt_of_lintegral_diff E hE (lintegral_diff_ball_le E) (volume_diff_lt E hE h)

/-- For `c ≠ 0` the disc `closedBall c 1` sticks out of the closed unit disc on an open set, where the density is
strictly below `1`. -/
lemma lintegral_closedBall_diff_lt {c : ℂ} (hc : c ≠ 0) :
    ∫⁻ w in closedBall c 1 \ ball 0 1, ENNReal.ofReal (sphDensity w) < volume (closedBall c 1 \ ball 0 1) := by
  set S := closedBall c 1 \ ball (0 : ℂ) 1
  set U := ball c 1 ∩ (closedBall (0 : ℂ) 1)ᶜ
  have hU : IsOpen U := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hUS : U ⊆ S := fun w hw ↦ ⟨ball_subset_closedBall hw.1, fun h ↦ hw.2 (ball_subset_closedBall h)⟩
  have hne : U.Nonempty := by
    have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    set t : ℝ := 1 / (‖c‖ * (1 + ‖c‖))
    have ht : 0 < t := by positivity
    have hct : ‖c‖ * t = 1 / (1 + ‖c‖) := by simp only [t]; field_simp
    refine ⟨c + c * t, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le, hct, div_lt_one (by positivity)]
      linarith
    · have : c + c * t = c * ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, this, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_add, mul_one, hct]
      have : 0 < 1 / (1 + ‖c‖) - (1 - ‖c‖) := by
        rw [div_sub' (by positivity)]; apply div_pos <;> nlinarith
      linarith
  have hUpos : volume U ≠ 0 := hU.measure_ne_zero volume hne
  have hle : ∀ T ⊆ S, ∫⁻ w in T, ENNReal.ofReal (sphDensity w) ≤ volume T := fun T hT ↦
    calc _ ≤ ∫⁻ _ in T, 1 :=
          setLIntegral_mono measurable_const fun w hw ↦ sphDensity_le_one (by simpa using (hT hw).2)
      _ = _ := setLIntegral_one _
  rw [← lintegral_inter_add_sdiff _ S hU.measurableSet, ← measure_inter_add_sdiff S hU.measurableSet,
    inter_eq_right.mpr hUS]
  refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ (hle _ sdiff_subset)
  · exact ((hle _ sdiff_subset).trans_lt <| (measure_mono sdiff_subset).trans_lt
      ((measure_mono sdiff_subset).trans_lt (measure_closedBall_lt_top (μ := volume) (x := c) (r := 1)))).ne
  · calc _ < ∫⁻ _ in U, 1 := setLIntegral_strict_mono hU.measurableSet hUpos measurable_const
          ((hle U hUS).trans_lt ((measure_mono hUS).trans_lt
            ((measure_mono sdiff_subset).trans_lt (measure_closedBall_lt_top (μ := volume) (x := c) (r := 1))))).ne
          (Filter.Eventually.of_forall fun w hw ↦ sphDensity_lt_one (by simpa using hw.2))
      _ = _ := setLIntegral_one _

/-- `Sphere.lean`: a closed disc of radius 1 has spherical area `2π` only when centred at `0`. -/
theorem eq_zero_of_sphMeasure_closedBall (c : ℂ) (h : sphMeasure (closedBall c 1) = ENNReal.ofReal (2 * Real.pi)) :
    c = 0 := by
  by_contra hc
  refine (sphMeasure_lt_of_lintegral_diff _ measurableSet_closedBall le_rfl
    ((lintegral_closedBall_diff_lt hc).trans_le (volume_diff_le _ measurableSet_closedBall ?_))).ne h
  rw [← volume_ball_one, Complex.volume_closedBall, Complex.volume_ball]

/-- `Sphere.lean`: inversion preserves spherical area. -/
theorem sphMeasure_inv_image (A : Set ℂ) (hA : MeasurableSet A) :
    sphMeasure ((fun w : ℂ ↦ w⁻¹) '' (A \ {0})) = sphMeasure (A \ {0}) := by
  have hS : MeasurableSet (A \ {0}) := hA.diff (measurableSet_singleton 0)
  have hderiv : ∀ x ∈ A \ {0}, HasFDerivWithinAt (fun w : ℂ ↦ w⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(x ^ 2)⁻¹)).restrictScalars ℝ) (A \ {0}) x :=
    fun x hx ↦ ((hasDerivAt_inv hx.2).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [sphMeasure_apply, sphMeasure_apply,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hderiv inv_injective.injOn]
  refine setLIntegral_congr_fun hS fun x hx ↦ ?_
  have hx0 : x ≠ 0 := hx.2
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq, sphDensity]
  field_simp
  ring

theorem sphMeasure_univ : sphMeasure Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have h2 : (fun w : ℂ ↦ w⁻¹) '' ((ball (0 : ℂ) 1)ᶜ \ {0}) = closedBall 0 1 \ {0} := by
    ext u
    simp only [mem_image, mem_sdiff, mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt,
      mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw1, hw0⟩, rfl⟩
      exact ⟨by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1, inv_ne_zero hw0⟩
    · rintro ⟨hu1, hu0⟩
      refine ⟨u⁻¹, ⟨?_, inv_ne_zero hu0⟩, inv_inv u⟩
      rw [norm_inv]
      exact one_le_inv₀ (norm_pos_iff.mpr hu0) |>.mpr hu1
  have h3 := sphMeasure_inv_image _ (measurableSet_ball (x := (0 : ℂ)) (ε := 1)).compl
  rw [h2] at h3
  have hnull0 : ∀ s, sphMeasure (s \ {0}) = sphMeasure s := fun s ↦
    measure_sdiff_null (sphMeasure_absolutelyContinuous (measure_singleton 0))
  have h4 : sphMeasure (closedBall (0 : ℂ) 1) = sphMeasure (ball 0 1) := by
    rw [← closedBall_sdiff_sphere, measure_sdiff_null
      (sphMeasure_absolutelyContinuous (Measure.addHaar_sphere volume (0 : ℂ) 1))]
  rw [hnull0, hnull0, h4] at h3
  rw [← measure_add_measure_compl (measurableSet_ball (x := (0 : ℂ)) (ε := 1)), ← h3, sphMeasure_ball_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end Hayman678
