module

public import Hayman678.AreaThm
public import Hayman678.Cauchy
public import Hayman678.Sphere

@[expose] public section

/-!
# Hayman-Lingham Problem 6.78 (Y. Avci)

For `f` in the class `S`, the spherical area of `f(D)` is at least `2π`, half the sphere, with equality only for `f(z) = z`.

The complement of `f(D)` on the sphere is carried by `w ↦ 1/w` onto `omitted f`, which by Grönwall's area theorem has
Euclidean area at most `π`. Among sets of area at most `π` the unit disc has the largest spherical area, `2π`.
-/

open MeasureTheory Metric

namespace Hayman678

/-- The image of the unit disc is open. -/
theorem isOpen_image {f : ℂ → ℂ} (hf : IsS f) : IsOpen (f '' ball 0 1) := by
  have ha : AnalyticOnNhd ℂ f (ball 0 1) := hf.differentiableOn.analyticOnNhd isOpen_ball
  rcases ha.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have := hf.injOn h12 h0 (by rw [hw _ h12, hw _ h0])
    norm_num at this
  · exact h _ subset_rfl isOpen_ball

/-- The complement of `f(D)` is the image of `omitted f \ {0}` under inversion. -/
theorem compl_image_eq {f : ℂ → ℂ} (hf : IsS f) :
    (f '' ball 0 1)ᶜ = (fun w : ℂ ↦ w⁻¹) '' (omitted f \ {0}) := by
  have h0 : (0 : ℂ) ∈ f '' ball 0 1 := ⟨0, by simp, hf.map_zero⟩
  ext w
  simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_diff, Set.mem_singleton_iff, omitted, Set.mem_setOf_eq]
  constructor
  · intro hw
    have hw0 : w ≠ 0 := by rintro rfl; exact hw h0
    refine ⟨w⁻¹, ⟨Or.inr ?_, inv_ne_zero hw0⟩, inv_inv w⟩
    simpa using hw
  · rintro ⟨u, ⟨hu | hu, hu0⟩, rfl⟩
    · exact absurd hu hu0
    · simpa using hu

theorem measurableSet_omitted {f : ℂ → ℂ} (hf : IsS f) : MeasurableSet (omitted f) := by
  have : omitted f = {0} ∪ (fun u : ℂ ↦ u⁻¹) ⁻¹' (f '' ball 0 1)ᶜ := by
    ext u; simp [omitted]
  rw [this]
  exact (measurableSet_singleton 0).union (measurable_inv (isOpen_image hf).measurableSet.compl)

/-- The spherical area of the omitted part is at most `2π`. -/
theorem sphMeasure_compl_le {f : ℂ → ℂ} (hf : IsS f) :
    sphMeasure (f '' ball 0 1)ᶜ ≤ ENNReal.ofReal (2 * Real.pi) := by
  rw [compl_image_eq hf, sphMeasure_inv_image _ (measurableSet_omitted hf)]
  exact (measure_mono Set.sdiff_subset).trans
    (sphMeasure_le_of_volume_le _ (measurableSet_omitted hf) (volume_omitted_le cauchyDisc hf))

theorem sphMeasure_add_compl {f : ℂ → ℂ} (hf : IsS f) :
    sphMeasure (f '' ball 0 1) + sphMeasure (f '' ball 0 1)ᶜ = ENNReal.ofReal (4 * Real.pi) := by
  rw [measure_add_measure_compl (isOpen_image hf).measurableSet, sphMeasure_univ]

/-- **Hayman-Lingham 6.78, the bound.** -/
theorem area_ge {f : ℂ → ℂ} (hf : IsS f) :
    ENNReal.ofReal (2 * Real.pi) ≤ sphMeasure (f '' ball 0 1) := by
  have h4 := sphMeasure_add_compl hf
  have hc := sphMeasure_compl_le hf
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsplit : ENNReal.ofReal (4 * Real.pi) = ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) := by
    rw [← ENNReal.ofReal_add hπ hπ]; ring_nf
  rw [hsplit] at h4
  by_contra hlt
  push Not at hlt
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc) hlt hc
  rw [h4] at this
  exact lt_irrefl _ this

/-- **Hayman-Lingham 6.78, the extremal function.** `f(z) = z` attains `2π`. -/
theorem area_id : sphMeasure ((fun z : ℂ ↦ z) '' ball 0 1) = ENNReal.ofReal (2 * Real.pi) := by
  simpa using sphMeasure_ball_one

/-- **Hayman-Lingham 6.78, uniqueness.** Only `f(z) = z` attains `2π`. -/
theorem eq_id_of_area_eq {f : ℂ → ℂ} (hf : IsS f)
    (h : sphMeasure (f '' ball 0 1) = ENNReal.ofReal (2 * Real.pi)) : ∀ z ∈ ball (0 : ℂ) 1, f z = z := by
  have hm := measurableSet_omitted hf
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- the omitted part has spherical area exactly `2π`
  have hc : sphMeasure (f '' ball 0 1)ᶜ = ENNReal.ofReal (2 * Real.pi) := by
    have h4 := sphMeasure_add_compl hf
    rw [h, show ENNReal.ofReal (4 * Real.pi) = ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) by
      rw [← ENNReal.ofReal_add hπ hπ]; ring_nf] at h4
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h4
  have hom : ENNReal.ofReal (2 * Real.pi) ≤ sphMeasure (omitted f) := by
    rw [← hc, compl_image_eq hf, sphMeasure_inv_image _ hm]
    exact measure_mono Set.sdiff_subset
  -- so `omitted f` has area exactly `π`, and `f` is a Möbius map
  have hv : volume (omitted f) = ENNReal.ofReal Real.pi := by
    refine le_antisymm (volume_omitted_le cauchyDisc hf) ?_
    by_contra hlt
    push Not at hlt
    exact absurd (sphMeasure_lt_of_volume_lt _ hm hlt) (not_lt.2 hom)
  obtain ⟨b, hb⟩ := eq_of_volume_omitted cauchyDisc hf hv
  -- `|b| ≤ 1`, since otherwise `f(-1/b) = 0 = f 0`
  have hb1 : ‖b‖ ≤ 1 := by
    by_contra hb1
    push Not at hb1
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb1; linarith
    have hz : -b⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hb1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have := hf.injOn hz h0 (by rw [hb _ hz, hf.map_zero]; field_simp; simp)
    simp [hb0] at this
  -- the omitted set is the closed disc `closedBall b 1`
  have hE : omitted f = closedBall b 1 := by
    ext u
    simp only [omitted, Set.mem_setOf_eq, mem_closedBall, dist_eq_norm, Set.mem_image]
    constructor
    · rintro (rfl | hu)
      · simpa using hb1
      · by_contra hgt
        push Not at hgt
        have hub : u - b ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have hu0 : u ≠ 0 := by rintro rfl; simp at hgt; linarith
        refine hu ⟨(u - b)⁻¹, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
        · rw [hb _ (by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)]
          field_simp
          ring_nf
          exact mul_inv_cancel₀ hu0
    · intro hu
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      right
      rintro ⟨z, hz, hfz⟩
      rw [hb z hz] at hfz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hfz; exact hu0 hfz.symm
      have hden : 1 + b * z ≠ 0 := by
        intro h0; rw [h0, div_zero] at hfz; exact hu0 (inv_eq_zero.1 hfz.symm)
      have hub : u - b = z⁻¹ := by
        have : u = (1 + b * z) / z := by rw [← inv_div, hfz, inv_inv]
        rw [this]; field_simp; ring
      rw [hub, norm_inv] at hu
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [inv_le_one₀ hzpos] at hu
      linarith
  have hsph : sphMeasure (closedBall b 1) = ENNReal.ofReal (2 * Real.pi) := by
    rw [← hE]
    exact le_antisymm (sphMeasure_le_of_volume_le _ hm hv.le) hom
  have hb0 := eq_zero_of_sphMeasure_closedBall b hsph
  intro z hz
  rw [hb z hz, hb0]
  simp

end Hayman678
