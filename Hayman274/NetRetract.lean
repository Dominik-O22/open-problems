module

public import Hayman274.NetTube
public import Hayman274.NetCrossing
public import Hayman274.NetLocal

@[expose] public section

/-!
# Retraction into the half annulus (net proof, Lemma 7)

Take `0 < ρ < min S.ρ₀ E.R₀` and `R > E.R₂`. In a tube, `(r, t)` with `t` the relative angle, move `r` to `ρ` if
`r < ρ` (inner sectors) and to `R` if `r > R` (ends). By `S.cover` and `E.cover` this retracts a region onto its part
in `halfAnnulus ρ R`. The path to a pole is only claimed for real poles, where the retraction is the identity
(`joinedIn_region_pole`).
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped Real

variable {N : NetData} (S : InnerSectors N)

lemma InnerSectors.point_mem (i : Fin N.M) {r : ℝ} (hr : r ∈ Ioo 0 S.ρ₀) : S.point i r ∈ S.set i := by
  have h := (S.ok i).lt r hr
  exact polar_mem_tube (S.ok i) hr hr.1 (by unfold InnerSectors.mid; linarith) (by unfold InnerSectors.mid; linarith)

lemma InnerSectors.half_mem : S.ρ₀ / 2 ∈ Ioo 0 S.ρ₀ :=
  ⟨half_pos S.ρ₀_pos, half_lt_self S.ρ₀_pos⟩

lemma InnerSectors.isRegion_region (i : Fin N.M) : N.IsRegion (S.region i) :=
  ⟨_, S.free i (S.point_mem i S.half_mem), rfl⟩

lemma InnerSectors.set_subset_region (i : Fin N.M) : S.set i ⊆ S.region i :=
  (isPreconnected_tube (S.ok i) isPreconnected_Ioo Ioo_subset_Ioi_self).subset_connectedComponentIn
    (S.point_mem i S.half_mem) (S.free i)

lemma InnerSectors.point_mem_region (i : Fin N.M) {r : ℝ} (hr : r ∈ Ioo 0 S.ρ₀) : S.point i r ∈ S.region i :=
  S.set_subset_region i (S.point_mem i hr)

/-- Move `z` to the radius `r` inside a tube, keeping its relative angle between the walls. -/
noncomputable def slide (lo hi : ℝ → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  polar r (lo r + (z.arg - lo ‖z‖) / (hi ‖z‖ - lo ‖z‖) * (hi r - lo r))

section Slide

variable {I : Set ℝ} {lo hi : ℝ → ℝ}

lemma slide_self (h : TubeOK I lo hi) {z : ℂ} (hz : z ∈ tube I lo hi) : slide lo hi ‖z‖ z = z := by
  have hd : hi ‖z‖ - lo ‖z‖ ≠ 0 := (sub_pos.2 (h.lt _ hz.1)).ne'
  rw [slide, div_mul_cancel₀ _ hd, add_sub_cancel, polar_norm_arg]

lemma slide_mem (h : TubeOK I lo hi) {z : ℂ} (hz : z ∈ tube I lo hi) {r : ℝ} (hr : r ∈ I) (hr0 : 0 < r) :
    slide lo hi r z ∈ tube I lo hi := by
  have hd : 0 < hi ‖z‖ - lo ‖z‖ := sub_pos.2 (h.lt _ hz.1)
  have hd' : 0 < hi r - lo r := sub_pos.2 (h.lt r hr)
  have ht0 : 0 < (z.arg - lo ‖z‖) / (hi ‖z‖ - lo ‖z‖) := div_pos (sub_pos.2 hz.2.1) hd
  have ht1 : (z.arg - lo ‖z‖) / (hi ‖z‖ - lo ‖z‖) < 1 := by rw [div_lt_one hd]; linarith [hz.2.2]
  exact polar_mem_tube h hr hr0 (by nlinarith) (by nlinarith)

lemma norm_slide {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖slide lo hi r z‖ = r := norm_polar hr _

lemma continuousOn_slide (h : TubeOK I lo hi) {c : ℝ → ℝ} (hc : Continuous c) {W : Set ℂ} (hW : W ⊆ tube I lo hi)
    (hcI : ∀ z ∈ W, c ‖z‖ ∈ I) : ContinuousOn (fun z ↦ slide lo hi (c ‖z‖) z) W := by
  have hn : MapsTo (fun z : ℂ ↦ ‖z‖) W I := fun z hz ↦ (hW hz).1
  have hcn : MapsTo (fun z : ℂ ↦ c ‖z‖) W I := hcI
  have hcc : Continuous fun z : ℂ ↦ c ‖z‖ := hc.comp continuous_norm
  have harg : ContinuousOn arg W := fun z hz ↦
    (continuousAt_arg (mem_slitPlane_iff.2 (.inr (im_pos_of_mem_tube h (hW hz)).ne'))).continuousWithinAt
  have hlo := h.cont_lo.comp continuous_norm.continuousOn hn
  have hhi := h.cont_hi.comp continuous_norm.continuousOn hn
  have hlo' := h.cont_lo.comp hcc.continuousOn hcn
  have hhi' := h.cont_hi.comp hcc.continuousOn hcn
  have hθ : ContinuousOn (fun z ↦ lo (c ‖z‖) + (z.arg - lo ‖z‖) / (hi ‖z‖ - lo ‖z‖) * (hi (c ‖z‖) - lo (c ‖z‖))) W :=
    hlo'.add (((harg.sub hlo).div (hhi.sub hlo) fun z hz ↦ (sub_pos.2 (h.lt _ (hW hz).1)).ne').mul (hhi'.sub hlo'))
  exact (continuous_ofReal.comp_continuousOn hcc.continuousOn).mul
    (((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const).cexp)

lemma isOpen_tube (h : TubeOK I lo hi) (hI : IsOpen I) : IsOpen (tube I lo hi) := by
  have hH : IsOpen {z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} :=
    (isOpen_lt continuous_const continuous_im).inter (hI.preimage continuous_norm)
  have harg : ContinuousOn arg {z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} := fun z hz ↦
    (continuousAt_arg (mem_slitPlane_iff.2 (.inr hz.1.ne'))).continuousWithinAt
  have hn : MapsTo (fun z : ℂ ↦ ‖z‖) {z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} I := fun z hz ↦ hz.2
  have h1 : ContinuousOn (fun z : ℂ ↦ z.arg - lo ‖z‖) {z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} :=
    harg.sub (h.cont_lo.comp continuous_norm.continuousOn hn)
  have h2 : ContinuousOn (fun z : ℂ ↦ hi ‖z‖ - z.arg) {z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} :=
    (h.cont_hi.comp continuous_norm.continuousOn hn).sub harg
  have heq : tube I lo hi = ({z : ℂ | 0 < z.im ∧ ‖z‖ ∈ I} ∩ (fun z ↦ z.arg - lo ‖z‖) ⁻¹' Ioi 0) ∩
      (fun z ↦ hi ‖z‖ - z.arg) ⁻¹' Ioi 0 := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
    exact ⟨fun hz ↦ ⟨⟨⟨im_pos_of_mem_tube h hz, hz.1⟩, hz.2.1⟩, hz.2.2⟩, fun hz ↦ ⟨hz.1.1.2, hz.1.2, hz.2⟩⟩
  have h3 := h1.isOpen_inter_preimage hH (isOpen_Ioi (a := (0 : ℝ)))
  rw [heq]
  have := (h2.mono inter_subset_left).isOpen_inter_preimage h3 (isOpen_Ioi (a := (0 : ℝ)))
  exact this

end Slide

/-- **Lemma 7**: the part of a region in the half annulus is path connected. -/
lemma joinedIn_region_halfAnnulus (E : EndSystem N) {ρ R : ℝ} (hρ : 0 < ρ) (hρS : ρ < S.ρ₀) (hρE : ρ < E.R₀)
    (hR : E.R₂ < R) {Ω : Set ℂ} (hΩ : N.IsRegion Ω) (hmeet : ∃ z ∈ Ω, ‖z‖ ≤ E.R₀) {a b : ℂ}
    (ha : a ∈ Ω ∩ halfAnnulus ρ R) (hb : b ∈ Ω ∩ halfAnnulus ρ R) : JoinedIn (Ω ∩ halfAnnulus ρ R) a b := by
  classical
  have hρR₂ : ρ < E.R₂ := hρE.trans_le E.R₀_le
  have hρR : ρ < R := hρR₂.trans hR
  have hR₂0 : 0 < E.R₂ := E.R₀_pos.trans_le E.R₀_le
  have hρmem : ρ ∈ Ioo 0 S.ρ₀ := ⟨hρ, hρS⟩
  -- Two sectors, or two ends, through the same point are equal.
  have hsec (i j : Fin N.M) (z : ℂ) (hi : z ∈ S.set i) (hj : z ∈ S.set j) : i = j := by
    by_contra h
    wlog hij : i < j generalizing i j
    · exact this j i hj hi (Ne.symm h) (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm h))
    have := S.ordered i j hij _ hi.1
    linarith [hi.2.2, hj.2.1]
  have hend (σ τ : E.ι) (z : ℂ) (hσ : z ∈ E.set σ) (hτ : z ∈ E.set τ) : σ = τ := by
    by_contra h
    exact (E.disjoint h).le_bot ⟨hσ, hτ⟩
  have hin (z : ℂ) (hz : z ∈ Ω) (hzρ : ‖z‖ < ρ) : ∃ i, z ∈ S.set i := S.cover z (hΩ.subset hz) (hzρ.trans hρS)
  have hout (z : ℂ) (hz : z ∈ Ω) (hzR : E.R₂ < ‖z‖) : ∃ σ, z ∈ E.set σ := E.cover Ω hΩ hmeet z hz hzR
  -- The retraction.
  set g : ℂ → ℂ := fun z ↦
    if h : ∃ i, z ∈ S.set i ∧ ‖z‖ < ρ then slide (S.lo h.choose) (S.hi h.choose) ρ z
    else if h : ∃ σ, z ∈ E.set σ ∧ R < ‖z‖ then slide (E.lo h.choose) (E.hi h.choose) R z
    else z with hg
  have hg_in (i : Fin N.M) (z : ℂ) (hz : z ∈ S.set i) (hzR : ‖z‖ < R) :
      g z = slide (S.lo i) (S.hi i) (max ρ ‖z‖) z := by
    rcases lt_or_ge ‖z‖ ρ with h | h
    · have hex : ∃ j, z ∈ S.set j ∧ ‖z‖ < ρ := ⟨i, hz, h⟩
      simp only [hg, dite_eq_left hex]
      rw [hsec _ i z hex.choose_spec.1 hz, max_eq_left h.le]
    · have h1 : ¬∃ j, z ∈ S.set j ∧ ‖z‖ < ρ := fun ⟨_, _, h'⟩ ↦ h.not_gt h'
      have h2 : ¬∃ σ, z ∈ E.set σ ∧ R < ‖z‖ := fun ⟨_, _, h'⟩ ↦ lt_asymm hzR h'
      simp only [hg, dite_eq_right h1, dite_eq_right h2]
      rw [max_eq_right h, slide_self (S.ok i) hz]
  have hg_out (σ : E.ι) (z : ℂ) (hz : z ∈ E.set σ) (hzρ : ρ < ‖z‖) :
      g z = slide (E.lo σ) (E.hi σ) (min R ‖z‖) z := by
    have h1 : ¬∃ j, z ∈ S.set j ∧ ‖z‖ < ρ := fun ⟨_, _, h'⟩ ↦ lt_asymm hzρ h'
    rcases lt_or_ge R ‖z‖ with h | h
    · have hex : ∃ τ, z ∈ E.set τ ∧ R < ‖z‖ := ⟨σ, hz, h⟩
      simp only [hg, dite_eq_right h1, dite_eq_left hex]
      rw [hend _ σ z hex.choose_spec.1 hz, min_eq_left h.le]
    · have h2 : ¬∃ τ, z ∈ E.set τ ∧ R < ‖z‖ := fun ⟨_, _, h'⟩ ↦ h.not_gt h'
      simp only [hg, dite_eq_right h1, dite_eq_right h2]
      rw [min_eq_right h, slide_self (E.ok σ) hz]
  have hg_mid (z : ℂ) (h1 : ρ ≤ ‖z‖) (h2 : ‖z‖ ≤ R) : g z = z := by
    have h1' : ¬∃ j, z ∈ S.set j ∧ ‖z‖ < ρ := fun ⟨_, _, h'⟩ ↦ h1.not_gt h'
    have h2' : ¬∃ τ, z ∈ E.set τ ∧ R < ‖z‖ := fun ⟨_, _, h'⟩ ↦ h2.not_gt h'
    simp only [hg, dite_eq_right h1', dite_eq_right h2']
  -- It maps `Ω` into the half annulus part of `Ω` ...
  have hmaps : ∀ z ∈ Ω, g z ∈ Ω ∩ halfAnnulus ρ R := by
    intro z hz
    have htube {I : Set ℝ} {lo hi : ℝ → ℝ} (h : TubeOK I lo hi) (hI : IsPreconnected I) (hI0 : I ⊆ Ioi 0)
        (hf : tube I lo hi ⊆ N.free) (hzT : z ∈ tube I lo hi) {r : ℝ} (hr : r ∈ I) (h1 : ρ ≤ r) (h2 : r ≤ R) :
        slide lo hi r z ∈ Ω ∩ halfAnnulus ρ R := by
      have hm := slide_mem h hzT hr (hI0 hr)
      have hsub := hΩ.subset_of_inter (isPreconnected_tube h hI hI0) hf ⟨z, hzT, hz⟩
      have hn : ‖slide lo hi r z‖ = r := norm_slide (hρ.le.trans h1) z
      exact ⟨hsub hm, (im_pos_of_mem_tube h hm).le, h1.trans_eq hn.symm, hn.trans_le h2⟩
    rcases lt_or_ge ‖z‖ ρ with h | h
    · obtain ⟨i, hi⟩ := hin z hz h
      rw [hg_in i z hi (h.trans hρR), max_eq_left h.le]
      exact htube (S.ok i) isPreconnected_Ioo Ioo_subset_Ioi_self (S.free i) hi hρmem le_rfl hρR.le
    rcases lt_or_ge R ‖z‖ with h' | h'
    · obtain ⟨σ, hσ⟩ := hout z hz (hR.trans h')
      rw [hg_out σ z hσ (hρR.trans h'), min_eq_left h'.le]
      exact htube (E.ok σ) isPreconnected_Ioi (Ioi_subset_Ioi hR₂0.le) (E.free σ) hσ hR hρR.le le_rfl
    · rw [hg_mid z h h']
      exact ⟨hz, (hΩ.subset hz).1.le, h, h'⟩
  -- ... and is continuous on `Ω`.
  have hcont : ContinuousOn g Ω := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have local_eq {W : Set ℂ} {f : ℂ → ℂ} (hW : IsOpen W) (hzW : z ∈ W) (hf : ContinuousOn f W)
        (he : ∀ w ∈ W, g w = f w) : ContinuousAt g z :=
      (hf.continuousAt (hW.mem_nhds hzW)).congr (eventuallyEq_of_mem (hW.mem_nhds hzW) fun w hw ↦ (he w hw).symm)
    rcases lt_or_ge E.R₂ ‖z‖ with h | h
    · obtain ⟨σ, hσ⟩ := hout z hz h
      have hW : IsOpen (E.set σ ∩ {w | ρ < ‖w‖}) :=
        (isOpen_tube (E.ok σ) isOpen_Ioi).inter (isOpen_lt continuous_const continuous_norm)
      refine local_eq hW ⟨hσ, hρR₂.trans h⟩ ?_ fun w hw ↦ hg_out σ w hw.1 hw.2
      exact continuousOn_slide (E.ok σ) (c := fun r ↦ min R r) (by fun_prop) inter_subset_left
        fun w hw ↦ lt_min hR hw.1.1
    rcases lt_or_ge ‖z‖ S.ρ₀ with h' | h'
    · obtain ⟨i, hi⟩ := S.cover z (hΩ.subset hz) h'
      have hW : IsOpen (S.set i ∩ {w | ‖w‖ < R}) :=
        (isOpen_tube (S.ok i) isOpen_Ioo).inter (isOpen_lt continuous_norm continuous_const)
      refine local_eq hW ⟨hi, h.trans_lt hR⟩ ?_ fun w hw ↦ hg_in i w hw.1 hw.2
      exact continuousOn_slide (S.ok i) (c := fun r ↦ max ρ r) (by fun_prop) inter_subset_left
        fun w hw ↦ ⟨hρ.trans_le (le_max_left _ _), max_lt hρS hw.1.1.2⟩
    · have hW : IsOpen {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      exact local_eq hW ⟨hρS.trans_le h', h.trans_lt hR⟩ continuousOn_id fun w hw ↦ hg_mid w hw.1.le hw.2.le
  -- Push a path in `Ω` through the retraction.
  have hpath : IsPathConnected Ω := (hΩ.isOpen.isConnected_iff_isPathConnected).1 ⟨hΩ.nonempty, hΩ.isPreconnected⟩
  obtain ⟨γ, hγ⟩ := hpath.joinedIn a ha.1 b hb.1
  have hfix (w : ℂ) (hw : w ∈ Ω ∩ halfAnnulus ρ R) : g w = w := hg_mid w hw.2.2.1 hw.2.2.2
  have hrange : range γ ⊆ Ω := range_subset_iff.2 hγ
  refine ⟨(γ.map' (hcont.mono hrange)).cast (hfix a ha).symm (hfix b hb).symm, fun t ↦ ?_⟩
  exact hmaps _ (hγ t)

/-- **Lemma 7** at a real pole on the boundary. -/
lemma joinedIn_region_pole (E : EndSystem N) {ρ R : ℝ} (hρ : 0 < ρ) (hρS : ρ < S.ρ₀) (hρE : ρ < E.R₀)
    (hR : E.R₂ < R) {Ω : Set ℂ} (hΩ : N.IsRegion Ω) (hmeet : ∃ z ∈ Ω, ‖z‖ ≤ E.R₀) {p : ℂ} (hp : aeval p N.B = 0)
    (hpc : p ∈ closure Ω) {a : ℂ} (ha : a ∈ Ω ∩ halfAnnulus ρ R) :
    JoinedIn (insert p (Ω ∩ halfAnnulus ρ R)) p a ∧ ρ < ‖p‖ ∧ ‖p‖ < R := by
  have hpE : ‖p‖ < R := (E.bound p (.inr hp)).trans_le (E.R₀_le.trans hR.le)
  have hpρ : ρ < ‖p‖ := hρS.trans (not_le.1 fun h ↦ (S.regular p h).2 hp)
  have hV : {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R} ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨hpρ, hpE⟩
  obtain ⟨w, hw, hpw⟩ := exists_joinedIn_pole N hΩ hp hpc hV
  have hsub : Ω ∩ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R} ⊆ Ω ∩ halfAnnulus ρ R := fun z hz ↦
    ⟨hz.1, (hΩ.subset hz.1).1.le, hz.2.1.le, hz.2.2.le⟩
  have hwV : w ∈ Ω ∩ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R} := by
    refine ⟨hw, ?_⟩
    rcases (mem_insert_iff.1 hpw.target_mem) with h | h
    · exact absurd (h ▸ (hΩ.subset hw).1) (by rw [N.im_eq_zero_of_pole hp]; exact lt_irrefl _)
    · exact h.2
  refine ⟨(hpw.mono (insert_subset_insert hsub)).trans ?_, hpρ, hpE⟩
  exact (joinedIn_region_halfAnnulus S E hρ hρS hρE hR hΩ hmeet (hsub hwV) ha).mono (subset_insert _ _)

end Hayman274.Net
