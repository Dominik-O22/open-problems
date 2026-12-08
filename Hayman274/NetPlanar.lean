module

public import Hayman274.NetRetract
public import Hayman274.NetMax

@[expose] public section

/-!
# The planar part (net proof, Lemmas 8, 9, 10)

Each lemma joins a point of the inner arc to a point of the rest of the boundary of `halfAnnulus ρ R` inside a region,
twice, and applies `crossing_halfAnnulus`. The boundary parameter is `-1..1` on the positive real segment, `1..3` on the
outer arc, `3..5` on the negative real segment and `5..7` on the inner arc.
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped Real

variable {N : NetData}

/-- The two radii of the half annulus, small enough and large enough. -/
structure Radii (S : InnerSectors N) (E : EndSystem N) (ρ R : ℝ) : Prop where
  pos : 0 < ρ
  lt_sector : ρ < S.ρ₀
  lt_zeros : ρ < E.R₀
  lt_end : E.R₂ < R

namespace Radii

variable {S : InnerSectors N} {E : EndSystem N} {ρ R : ℝ} (h : Radii S E ρ R)
include h

lemma lt : ρ < R := h.lt_zeros.trans_le (E.R₀_le.trans h.lt_end.le)

lemma mem_sector : ρ ∈ Ioo 0 S.ρ₀ := ⟨h.pos, h.lt_sector⟩

lemma R_pos : 0 < R := h.pos.trans h.lt

/-- The angle of the inner point of sector `i`. -/
lemma mid_mem (i : Fin N.M) : S.mid i ρ ∈ Ioo 0 π := by
  have h1 := (S.ok i).nonneg ρ h.mem_sector
  have h2 := (S.ok i).lt ρ h.mem_sector
  have h3 := (S.ok i).le_pi ρ h.mem_sector
  exact ⟨by unfold InnerSectors.mid; linarith, by unfold InnerSectors.mid; linarith⟩

lemma mid_lt {i j : Fin N.M} (hij : i < j) : S.mid i ρ < S.mid j ρ := by
  have h1 := (S.ok i).lt ρ h.mem_sector
  have h2 := (S.ok j).lt ρ h.mem_sector
  have h3 := S.ordered i j hij ρ h.mem_sector
  unfold InnerSectors.mid; linarith

/-- The inner points lie in the half annulus, in their regions. -/
lemma point_mem (i : Fin N.M) : S.point i ρ ∈ S.region i ∩ halfAnnulus ρ R := by
  have hm := S.point_mem_region i h.mem_sector
  have hn : ‖S.point i ρ‖ = ρ := norm_polar h.pos.le _
  exact ⟨hm, ((S.isRegion_region i).subset hm).1.le, hn.ge, hn.le.trans h.lt.le⟩

lemma onBoundary_point (i : Fin N.M) : OnBoundary ρ R (S.point i ρ) 3 (1 - 2 * S.mid i ρ / π) :=
  onBoundary_inner h.pos (h.mid_mem i).1.le (h.mid_mem i).2.le

lemma meet (i : Fin N.M) : ∃ z ∈ S.region i, ‖z‖ ≤ E.R₀ :=
  ⟨_, (h.point_mem i).1, (norm_polar h.pos.le _).le.trans h.lt_zeros.le⟩

/-- A point of an end on the outer arc, as a boundary point. -/
lemma outer {σ : E.ι} {Ω : Set ℂ} (hΩ : N.IsRegion Ω) (hσ : E.set σ ⊆ Ω) :
    ∃ θ, θ ∈ Ioo (E.lo σ R) (E.hi σ R) ∧ θ ∈ Ioo 0 π ∧ polar R θ ∈ Ω ∩ halfAnnulus ρ R ∧
      OnBoundary ρ R (polar R θ) 1 (2 * θ / π - 1) := by
  have hR : R ∈ Ioi E.R₂ := h.lt_end
  have h1 := (E.ok σ).nonneg R hR
  have h2 := (E.ok σ).lt R hR
  have h3 := (E.ok σ).le_pi R hR
  set θ := (E.lo σ R + E.hi σ R) / 2 with hθ
  have hθ1 : E.lo σ R < θ := by linarith
  have hθ2 : θ < E.hi σ R := by linarith
  have h0 : 0 < θ := h1.trans_lt hθ1
  have hpi : θ < π := hθ2.trans_le h3
  have hm : polar R θ ∈ Ω := hσ (polar_mem_tube (E.ok σ) hR h.R_pos hθ1 hθ2)
  have hn : ‖polar R θ‖ = R := norm_polar h.R_pos.le _
  exact ⟨θ, ⟨hθ1, hθ2⟩, ⟨h0, hpi⟩, ⟨hm, (hΩ.subset hm).1.le, h.lt.le.trans hn.ge, hn.le⟩,
    onBoundary_outer h.pos h.lt h0.le hpi.le⟩

/-- Every sector region reaches the far part of the boundary: an end (outer arc) or a pole (real segments). -/
lemma exists_farPoint (i : Fin N.M) :
    ∃ (z : ℂ) (k : ℕ) (s : ℝ), OnBoundary ρ R z k s ∧ -1 ≤ 2 * (k : ℝ) + s ∧ 2 * (k : ℝ) + s ≤ 5 ∧
      JoinedIn (insert z (S.region i ∩ halfAnnulus ρ R)) z (S.point i ρ) ∧ z ∈ halfAnnulus ρ R ∧
      (z ∈ S.region i ∨ z.im = 0) := by
  have hΩ := S.isRegion_region i
  by_cases hpole : ∃ p ∈ closure (S.region i), aeval p N.B = 0
  · obtain ⟨p, hpc, hp⟩ := hpole
    obtain ⟨hj, hpρ, hpR⟩ := joinedIn_region_pole S E h.pos h.lt_sector h.lt_zeros h.lt_end hΩ (h.meet i) hp hpc
      (h.point_mem i)
    have him := N.im_eq_zero_of_pole hp
    have hmem : p ∈ halfAnnulus ρ R := ⟨him.ge, hpρ.le, hpR.le⟩
    have hre : p = (p.re : ℂ) := Complex.ext rfl (by simp [him])
    have hn : ‖p‖ = |p.re| := by rw [hre, norm_real, Real.norm_eq_abs, ofReal_re]
    rcases le_total 0 p.re with h0 | h0
    · have hb : OnBoundary ρ R p 0 (2 * (p.re - ρ) / (R - ρ) - 1) := by
        rw [abs_of_nonneg h0] at hn
        have := onBoundary_pos h.pos h.lt (r := p.re) (by linarith) (by linarith)
        rwa [← hre] at this
      have := abs_le.1 hb.abs_le
      exact ⟨p, 0, _, hb, by push_cast; linarith, by push_cast; linarith, hj, hmem, .inr him⟩
    · have hb : OnBoundary ρ R p 2 (1 - 2 * (-p.re - ρ) / (R - ρ)) := by
        rw [abs_of_nonpos h0] at hn
        have := onBoundary_neg h.pos h.lt (r := -p.re) (by linarith) (by linarith)
        rwa [neg_neg, ← hre] at this
      have := abs_le.1 hb.abs_le
      exact ⟨p, 2, _, hb, by push_cast; linarith, by push_cast; linarith, hj, hmem, .inr him⟩
  · push Not at hpole
    obtain ⟨σ, -, hσ⟩ := exists_poleType_end E hΩ (h.meet i) hpole
    obtain ⟨θ, -, -, hm, hb⟩ := h.outer hΩ hσ
    have := abs_le.1 hb.abs_le
    refine ⟨polar R θ, 1, _, hb, by push_cast; linarith, by push_cast; linarith, ?_, hm.2, .inl hm.1⟩
    rw [insert_eq_of_mem hm]
    exact joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end hΩ (h.meet i) hm (h.point_mem i)

end Radii

lemma exists_radii (S : InnerSectors N) (E : EndSystem N) : ∃ ρ R, Radii S E ρ R := by
  have h : 0 < min S.ρ₀ E.R₀ := lt_min S.ρ₀_pos E.R₀_pos
  exact ⟨min S.ρ₀ E.R₀ / 2, E.R₂ + 1, half_pos h, (half_lt_self h).trans_le (min_le_left _ _),
    (half_lt_self h).trans_le (min_le_right _ _), lt_add_one _⟩

/-- The parameter of the inner point of sector `i`. -/
private lemma inner_param {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    5 < 2 * ((3 : ℕ) : ℝ) + (1 - 2 * θ / π) ∧ 2 * ((3 : ℕ) : ℝ) + (1 - 2 * θ / π) < 7 := by
  have h1 : 0 < 2 * θ / π := div_pos (by linarith [h.1]) Real.pi_pos
  have h2 : 2 * θ / π < 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith [h.2]
  push_cast; constructor <;> linarith

private lemma inner_param_lt {θ θ' : ℝ} (h : θ < θ') :
    2 * ((3 : ℕ) : ℝ) + (1 - 2 * θ' / π) < 2 * ((3 : ℕ) : ℝ) + (1 - 2 * θ / π) := by
  have : 2 * θ / π < 2 * θ' / π := div_lt_div_of_pos_right (by linarith) Real.pi_pos
  push_cast; linarith

private lemma outer_param {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    1 < 2 * ((1 : ℕ) : ℝ) + (2 * θ / π - 1) ∧ 2 * ((1 : ℕ) : ℝ) + (2 * θ / π - 1) < 3 := by
  have h1 : 0 < 2 * θ / π := div_pos (by linarith [h.1]) Real.pi_pos
  have h2 : 2 * θ / π < 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith [h.2]
  push_cast; constructor <;> linarith

/-- Adjacent sectors lie in different regions. -/
lemma region_ne_of_adjacent (S : InnerSectors N) {i j : Fin N.M} (hij : j.val = i.val + 1) :
    S.region i ≠ S.region j := by
  intro h
  have hi := S.point_mem i S.half_mem
  have hj := S.point_mem j S.half_mem
  have h1 := S.alternate i j hij _ hi _ hj
  have h2 := (S.isRegion_region i).im_mul_im_pos (S.set_subset_region i hi) (h ▸ S.set_subset_region j hj)
  exact lt_asymm h1 h2

/-- **Lemma 8**: the `M` sectors lie in `M` distinct regions. -/
theorem region_injective (S : InnerSectors N) (E : EndSystem N) : Function.Injective S.region := by
  obtain ⟨ρ, R, h⟩ := exists_radii S E
  suffices ∀ i j : Fin N.M, i < j → S.region i ≠ S.region j by
    intro i j hij
    rcases lt_trichotomy i j with hl | he | hl
    · exact absurd hij (this i j hl)
    · exact he
    · exact absurd hij.symm (this j i hl)
  intro i j hij heq
  rcases (Nat.succ_le_of_lt (Fin.lt_def.1 hij)).eq_or_lt with hadj | hfar
  · exact region_ne_of_adjacent S (i := i) (j := j) hadj.symm heq
  set k : Fin N.M := ⟨i.val + 1, hfar.trans j.isLt⟩ with hk
  have hik : i < k := Fin.lt_def.2 (Nat.lt_succ_self _)
  have hkj : k < j := Fin.lt_def.2 hfar
  have hne : S.region i ≠ S.region k := region_ne_of_adjacent S rfl
  obtain ⟨z, kz, sz, hz, hz0, hz5, hzj, hzA, hzm⟩ := h.exists_farPoint k
  have hVj : JoinedIn (S.region i ∩ halfAnnulus ρ R) (S.point j ρ) (S.point i ρ) :=
    joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region i) (h.meet i)
      (heq ▸ h.point_mem j) (h.point_mem i)
  have hj := inner_param (h.mid_mem j)
  have hi := inner_param (h.mid_mem i)
  obtain ⟨w, hwU, hwV⟩ := crossing_halfAnnulus h.pos h.lt hz (h.onBoundary_point j) (h.onBoundary_point k)
    (h.onBoundary_point i) (hz5.trans_lt hj.1) (inner_param_lt (h.mid_lt hkj)) (inner_param_lt (h.mid_lt hik))
    (by linarith) (insert_subset hzA inter_subset_right) inter_subset_right hzj hVj
  rcases mem_insert_iff.1 hwU with rfl | hw
  · -- The far point itself is not in `Ω_i`.
    rcases hzm with hm | him
    · exact hne ((S.isRegion_region i).eq_of_inter (S.isRegion_region k) ⟨w, hwV.1, hm⟩)
    · exact (((S.isRegion_region i).subset hwV.1).1).ne' him
  · exact hne ((S.isRegion_region i).eq_of_inter (S.isRegion_region k) ⟨w, hwV.1, hw.1⟩)

/-- Paths in two different sector regions, with interlaced end points, cannot exist. -/
private lemma false_of_crossing {S : InnerSectors N} {E : EndSystem N} {ρ R : ℝ} (h : Radii S E ρ R)
    {i j : Fin N.M} (hij : i ≠ j) {a b c e : ℂ} {ka kb kc ke : ℕ} {sa sb sc se : ℝ}
    (ha : OnBoundary ρ R a ka sa) (hb : OnBoundary ρ R b kb sb)
    (hc : OnBoundary ρ R c kc sc) (he : OnBoundary ρ R e ke se)
    (hab : 2 * (ka : ℝ) + sa < 2 * kb + sb) (hbc : 2 * (kb : ℝ) + sb < 2 * kc + sc)
    (hce : 2 * (kc : ℝ) + sc < 2 * ke + se) (hea : 2 * (ke : ℝ) + se < 2 * ka + sa + 8)
    {U : Set ℂ} (hU : U ⊆ halfAnnulus ρ R) (hUi : ∀ w ∈ U, w ∈ S.region i ∨ w.im = 0)
    (hac : JoinedIn U a c) (hbe : JoinedIn (S.region j ∩ halfAnnulus ρ R) b e) : False := by
  obtain ⟨w, hwU, hwV⟩ := crossing_halfAnnulus h.pos h.lt ha hb hc he hab hbc hce hea hU inter_subset_right hac hbe
  rcases hUi w hwU with hw | him
  · exact hij (region_injective S E ((S.isRegion_region i).eq_of_inter (S.isRegion_region j) ⟨w, hw, hwV.1⟩))
  · exact (((S.isRegion_region j).subset hwV.1).1).ne' him

/-- As `false_of_crossing`, with the other path being `b` to `e`. -/
private lemma false_of_crossing' {S : InnerSectors N} {E : EndSystem N} {ρ R : ℝ} (h : Radii S E ρ R)
    {i j : Fin N.M} (hij : i ≠ j) {a b c e : ℂ} {ka kb kc ke : ℕ} {sa sb sc se : ℝ}
    (ha : OnBoundary ρ R a ka sa) (hb : OnBoundary ρ R b kb sb)
    (hc : OnBoundary ρ R c kc sc) (he : OnBoundary ρ R e ke se)
    (hab : 2 * (ka : ℝ) + sa < 2 * kb + sb) (hbc : 2 * (kb : ℝ) + sb < 2 * kc + sc)
    (hce : 2 * (kc : ℝ) + sc < 2 * ke + se) (hea : 2 * (ke : ℝ) + se < 2 * ka + sa + 8)
    {U : Set ℂ} (hU : U ⊆ halfAnnulus ρ R) (hUi : ∀ w ∈ U, w ∈ S.region i ∨ w.im = 0)
    (hac : JoinedIn (S.region j ∩ halfAnnulus ρ R) a c) (hbe : JoinedIn U b e) : False := by
  obtain ⟨w, hwV, hwU⟩ := crossing_halfAnnulus h.pos h.lt ha hb hc he hab hbc hce hea inter_subset_right hU hac hbe
  rcases hUi w hwU with hw | him
  · exact hij (region_injective S E ((S.isRegion_region i).eq_of_inter (S.isRegion_region j) ⟨w, hw, hwV.1⟩))
  · exact (((S.isRegion_region j).subset hwV.1).1).ne' him

private lemma mem_or_im_of_insert {S : InnerSectors N} {i : Fin N.M} {p : ℂ} (hp : p.im = 0) {A : Set ℂ} :
    ∀ w ∈ insert p (S.region i ∩ A), w ∈ S.region i ∨ w.im = 0 := by
  rintro w (rfl | hw)
  exacts [.inr hp, .inl hw.1]

/-- **Lemma 9**, positive pole: if `Ω_i` has a pole `p > 0` on its boundary, no `Ω_j` with `j < i` has an end. -/
theorem no_end_below_of_pos_pole (S : InnerSectors N) (E : EndSystem N) {i j : Fin N.M} (hji : j < i) {p : ℂ}
    (hp : aeval p N.B = 0) (hp0 : 0 < p.re) (hpc : p ∈ closure (S.region i)) (σ : E.ι) : ¬E.set σ ⊆ S.region j := by
  intro hσ
  obtain ⟨ρ, R, h⟩ := exists_radii S E
  have him := N.im_eq_zero_of_pole hp
  have hre : p = (p.re : ℂ) := Complex.ext rfl (by simp [him])
  have hn : ‖p‖ = p.re := by rw [hre, norm_real, Real.norm_of_nonneg hp0.le, ofReal_re]
  obtain ⟨hpath, hpρ, hpR⟩ := joinedIn_region_pole S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region i)
    (h.meet i) hp hpc (h.point_mem i)
  have hbp : OnBoundary ρ R p 0 (2 * (p.re - ρ) / (R - ρ) - 1) := by
    have := onBoundary_pos h.pos h.lt (r := p.re) (by linarith) (by linarith)
    rwa [← hre] at this
  obtain ⟨θ, -, hθ, hm, hbz⟩ := h.outer (S.isRegion_region j) hσ
  have hz := outer_param hθ
  have hi := inner_param (h.mid_mem i)
  have hj := inner_param (h.mid_mem j)
  have hp1 : -1 < 2 * ((0 : ℕ) : ℝ) + (2 * (p.re - ρ) / (R - ρ) - 1) := by
    have : 0 < 2 * (p.re - ρ) / (R - ρ) := div_pos (by linarith) (sub_pos.2 h.lt)
    push_cast; linarith
  have hp2 : 2 * ((0 : ℕ) : ℝ) + (2 * (p.re - ρ) / (R - ρ) - 1) ≤ 1 := by
    have := (abs_le.1 hbp.abs_le).2
    push_cast; linarith
  refine false_of_crossing h hji.ne' hbp hbz (h.onBoundary_point i) (h.onBoundary_point j) (hp2.trans_lt hz.1)
    (by linarith) (inner_param_lt (h.mid_lt hji)) (by linarith)
    (insert_subset ⟨him.ge, hpρ.le, hpR.le⟩ inter_subset_right) (mem_or_im_of_insert him) hpath ?_
  exact joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region j) (h.meet j) hm
    (h.point_mem j)

/-- **Lemma 9**, negative pole: if `Ω_i` has a pole `p < 0` on its boundary, no `Ω_j` with `i < j` has an end. -/
theorem no_end_above_of_neg_pole (S : InnerSectors N) (E : EndSystem N) {i j : Fin N.M} (hij : i < j) {p : ℂ}
    (hp : aeval p N.B = 0) (hp0 : p.re < 0) (hpc : p ∈ closure (S.region i)) (σ : E.ι) : ¬E.set σ ⊆ S.region j := by
  intro hσ
  obtain ⟨ρ, R, h⟩ := exists_radii S E
  have him := N.im_eq_zero_of_pole hp
  have hre : p = (p.re : ℂ) := Complex.ext rfl (by simp [him])
  have hn : ‖p‖ = -p.re := by rw [hre, norm_real, Real.norm_of_nonpos hp0.le, ofReal_re]
  obtain ⟨hpath, hpρ, hpR⟩ := joinedIn_region_pole S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region i)
    (h.meet i) hp hpc (h.point_mem i)
  have hbp : OnBoundary ρ R p 2 (1 - 2 * (-p.re - ρ) / (R - ρ)) := by
    have := onBoundary_neg h.pos h.lt (r := -p.re) (by linarith) (by linarith)
    rwa [neg_neg, ← hre] at this
  obtain ⟨θ, -, hθ, hm, hbz⟩ := h.outer (S.isRegion_region j) hσ
  have hz := outer_param hθ
  have hi := inner_param (h.mid_mem i)
  have hj := inner_param (h.mid_mem j)
  have hp1 : 3 < 2 * ((2 : ℕ) : ℝ) + (1 - 2 * (-p.re - ρ) / (R - ρ)) := by
    have : 2 * (-p.re - ρ) / (R - ρ) < 2 := by
      rw [div_lt_iff₀ (sub_pos.2 h.lt)]; linarith
    push_cast; linarith
  have hp2 : 2 * ((2 : ℕ) : ℝ) + (1 - 2 * (-p.re - ρ) / (R - ρ)) ≤ 5 := by
    have := (abs_le.1 hbp.abs_le).2
    push_cast; linarith
  have hpath' : JoinedIn (S.region j ∩ halfAnnulus ρ R) (polar R θ) (S.point j ρ) :=
    joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region j) (h.meet j) hm
      (h.point_mem j)
  exact false_of_crossing' h hij.ne hbz hbp (h.onBoundary_point j) (h.onBoundary_point i) (hz.2.trans hp1)
    (hp2.trans_lt hj.1) (inner_param_lt (h.mid_lt hij)) (by linarith)
    (insert_subset ⟨him.ge, hpρ.le, hpR.le⟩ inter_subset_right) (mem_or_im_of_insert him) hpath' hpath

/-- Disjoint ends keep their angular order on every circle. -/
lemma EndSystem.hi_le_lo (E : EndSystem N) {σ τ : E.ι} (hστ : σ ≠ τ) {R : ℝ} (hR : E.R₂ < R)
    (h : E.hi σ R ≤ E.lo τ R) : ∀ r ∈ Ioi E.R₂, E.hi σ r ≤ E.lo τ r := by
  intro r hr
  by_contra hcon
  have hpos : ∀ r ∈ Ioi E.R₂, 0 < r := fun r hr ↦ (E.R₀_pos.trans_le E.R₀_le).trans hr
  -- On every circle one of the two ends comes first.
  have sep : ∀ r ∈ Ioi E.R₂, E.hi σ r ≤ E.lo τ r ∨ E.hi τ r ≤ E.lo σ r := by
    intro r hr
    by_contra hc
    push Not at hc
    have h1 := (E.ok σ).lt r hr
    have h2 := (E.ok τ).lt r hr
    obtain ⟨θ, ha, hb⟩ := exists_between (max_lt (lt_min h1 hc.2) (lt_min hc.1 h2))
    rw [max_lt_iff] at ha
    rw [lt_min_iff] at hb
    exact (E.disjoint hστ).le_bot ⟨polar_mem_tube (E.ok σ) hr (hpos r hr) ha.1 hb.1,
      polar_mem_tube (E.ok τ) hr (hpos r hr) ha.2 hb.2⟩
  have h2 : E.hi τ r ≤ E.lo σ r := (sep r hr).resolve_left hcon
  -- The difference of the middles changes sign between `R` and `r`, but never vanishes.
  set f : ℝ → ℝ := fun r ↦ E.lo σ r + E.hi σ r - (E.lo τ r + E.hi τ r) with hf
  have hc : ContinuousOn f (Ioi E.R₂) :=
    ((E.ok σ).cont_lo.add (E.ok σ).cont_hi).sub ((E.ok τ).cont_lo.add (E.ok τ).cont_hi)
  have hfR : f R ≤ 0 := by
    have := (E.ok σ).lt R hR
    have := (E.ok τ).lt R hR
    simp only [hf]; linarith
  have hfr : 0 ≤ f r := by
    have := (E.ok σ).lt r hr
    have := (E.ok τ).lt r hr
    simp only [hf]; linarith
  obtain ⟨u, hu, hu0⟩ := isPreconnected_Ioi.intermediate_value (a := R) (b := r) hR hr hc ⟨hfR, hfr⟩
  have := (E.ok σ).lt u hu
  have := (E.ok τ).lt u hu
  simp only [hf] at hu0
  rcases sep u hu with h3 | h3 <;> linarith

/-- **Lemma 10**: the ends are ordered like the regions. -/
theorem index_le_of_lt (S : InnerSectors N) (E : EndSystem N) {i j : Fin N.M} (hij : i < j) {σ τ : E.ι}
    (hσ : E.set σ ⊆ S.region i) (hτ : E.set τ ⊆ S.region j) : E.index σ ≤ E.index τ := by
  obtain ⟨ρ, R, h⟩ := exists_radii S E
  have hne : S.region i ≠ S.region j := fun e ↦ hij.ne (region_injective S E e)
  obtain ⟨θ, hθI, hθ, hm, hb⟩ := h.outer (S.isRegion_region i) hσ
  obtain ⟨θ', hθI', hθ', hm', hb'⟩ := h.outer (S.isRegion_region j) hτ
  have hστ : σ ≠ τ := by
    rintro rfl
    have hmem := polar_mem_tube (E.ok σ) h.lt_end h.R_pos hθI.1 hθI.2
    exact hne ((S.isRegion_region i).eq_of_inter (S.isRegion_region j) ⟨_, hσ hmem, hτ hmem⟩)
  have hlt : θ < θ' := by
    rcases lt_trichotomy θ θ' with hl | he | hl
    · exact hl
    · exact (hne ((S.isRegion_region i).eq_of_inter (S.isRegion_region j) ⟨_, hm.1, he ▸ hm'.1⟩)).elim
    refine (false_of_crossing h hij.ne' hb' hb (h.onBoundary_point j) (h.onBoundary_point i) ?_ ?_
      (inner_param_lt (h.mid_lt hij)) ?_ inter_subset_right (fun w hw ↦ .inl hw.1)
      (joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region j) (h.meet j) hm'
        (h.point_mem j))
      (joinedIn_region_halfAnnulus S E h.pos h.lt_sector h.lt_zeros h.lt_end (S.isRegion_region i) (h.meet i) hm
        (h.point_mem i))).elim
    · have : 2 * θ' / π < 2 * θ / π := div_lt_div_of_pos_right (by linarith) Real.pi_pos
      push_cast; linarith
    · exact (outer_param hθ).2.trans (by linarith [(inner_param (h.mid_mem j)).1])
    · linarith [(inner_param (h.mid_mem i)).2, (outer_param hθ').1]
  -- So `σ` comes before `τ` on the circle of radius `R`, hence on every circle.
  have hR : E.hi σ R ≤ E.lo τ R := by
    by_contra hc
    have h1 := (E.ok σ).lt R h.lt_end
    have h2 := (E.ok τ).lt R h.lt_end
    obtain ⟨u, ha, hb⟩ := exists_between (max_lt (lt_min h1 (hθI.1.trans (hlt.trans hθI'.2)))
      (lt_min (not_le.1 hc) h2))
    rw [max_lt_iff] at ha
    rw [lt_min_iff] at hb
    exact (E.disjoint hστ).le_bot ⟨polar_mem_tube (E.ok σ) h.lt_end h.R_pos ha.1 hb.1,
      polar_mem_tube (E.ok τ) h.lt_end h.R_pos ha.2 hb.2⟩
  exact E.index_mono σ τ (E.hi_le_lo hστ h.lt_end hR)

end Hayman274.Net
