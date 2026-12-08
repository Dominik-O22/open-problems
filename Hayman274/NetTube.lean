module

public import Hayman274.NetDefs

@[expose] public section

/-!
# Tubes are connected
-/

namespace Hayman274.Net

open Complex Set Filter Topology
open scoped Real

/-- A tube over a preconnected set of positive radii is preconnected. -/
lemma isPreconnected_tube {I : Set ℝ} {lo hi : ℝ → ℝ} (h : TubeOK I lo hi) (hI : IsPreconnected I) (hI0 : I ⊆ Ioi 0) :
    IsPreconnected (tube I lo hi) := by
  set f : ℝ × ℝ → ℂ := fun p ↦ polar p.1 (lo p.1 + p.2 * (hi p.1 - lo p.1)) with hf
  have hf' : ContinuousOn f (I ×ˢ Ioo 0 1) := by
    have hfst : MapsTo Prod.fst (I ×ˢ Ioo (0 : ℝ) 1) I := fun p hp ↦ hp.1
    have hθ : ContinuousOn (fun p : ℝ × ℝ ↦ lo p.1 + p.2 * (hi p.1 - lo p.1)) (I ×ˢ Ioo 0 1) :=
      (h.cont_lo.comp continuousOn_fst hfst).add (continuousOn_snd.mul
        ((h.cont_hi.comp continuousOn_fst hfst).sub (h.cont_lo.comp continuousOn_fst hfst)))
    exact (continuous_ofReal.comp_continuousOn continuousOn_fst).mul
      (((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const).cexp)
  have himage : f '' (I ×ˢ Ioo 0 1) = tube I lo hi := by
    apply Subset.antisymm
    · rintro z ⟨⟨r, t⟩, ⟨hr, ht0, ht1⟩, rfl⟩
      have hd : 0 < hi r - lo r := sub_pos.2 (h.lt r hr)
      exact polar_mem_tube h hr (hI0 hr) (by dsimp only; nlinarith) (by dsimp only; nlinarith)
    · rintro z ⟨hr, h1, h2⟩
      have hd : 0 < hi ‖z‖ - lo ‖z‖ := sub_pos.2 (h.lt _ hr)
      refine ⟨(‖z‖, (z.arg - lo ‖z‖) / (hi ‖z‖ - lo ‖z‖)), ⟨hr, div_pos (sub_pos.2 h1) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]; linarith
      · simp only [hf, div_mul_cancel₀ _ hd.ne', add_sub_cancel, polar_norm_arg]
  exact himage ▸ (hI.prod isPreconnected_Ioo).image f hf'

end Hayman274.Net
