module

public import Hayman274.NetPolar

@[expose] public section

/-!
# The sectors at `0` (net proof, (1c))

`Φ - 1 = z^M g(z)` with `g 0 ≠ 0` real. On a small circle `M θ + arg (g (r e^{iθ}) / g 0)` is strictly increasing in
`θ ∈ [0, π]` and takes the values `kπ`, `k = 0..M`, once each. Those angles are the walls of the sectors. At `θ = 0, π`
the function `g` is real, so the outer walls are `0, π`. All of this is `exists_sectors` with `h = g / g 0`.
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped Real

/-- (1c): the `M` sectors at `0` exist. -/
theorem exists_innerSectors (N : NetData) : Nonempty (InnerSectors N) := by
  have h0A : aeval (0 : ℂ) N.A ≠ 0 := by
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, N.A0]; simp
  have h0B : aeval (0 : ℂ) N.B ≠ 0 := by
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, N.B0]; simp
  have hΦ : AnalyticAt ℂ (fun z ↦ N.Φ z - 1) 0 := by
    have han (p : ℝ[X]) : AnalyticAt ℂ (fun z : ℂ ↦ aeval z p) 0 := p.differentiable_aeval.analyticAt 0
    exact (((han N.A).mul (han N.Q).neg.cexp).div (han N.B) h0B).sub analyticAt_const
  obtain ⟨g, hg, hg0, heq⟩ := hΦ.analyticOrderAt_eq_natCast.1 N.order
  simp only [sub_zero, smul_eq_mul] at heq
  have hof : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := continuous_ofReal.tendsto' 0 0 ofReal_zero
  -- `g` is real on the real axis, first away from `0` and then at `0`.
  have hgre : ∀ᶠ x : ℝ in 𝓝 0, x ≠ 0 → (g x).im = 0 := by
    filter_upwards [hof.eventually heq] with x hx hx0
    have h1 : ((x ^ N.M : ℝ) * g x).im = 0 := by
      rw [ofReal_pow, ← hx, sub_im, N.Φ_ofReal_im, one_im, sub_zero]
    rw [im_ofReal_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hx0)
  have hg0im : (g 0).im = 0 := by
    have hlim : Tendsto (fun x : ℝ ↦ (g x).im) (𝓝[≠] 0) (𝓝 (g 0).im) :=
      ((continuous_im.tendsto _).comp (hg.continuousAt.tendsto.comp hof)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hgre.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
    exact (hx hx0).symm
  set c := (g 0).re with hc
  have hgc : g 0 = c := Complex.ext (by simp [hc]) (by simpa using hg0im)
  have hc0 : c ≠ 0 := fun e ↦ hg0 (by rw [hgc, e, ofReal_zero])
  set h : ℂ → ℂ := fun z ↦ g z / g 0 with hh
  have hhreal : ∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0 := by
    filter_upwards [hgre] with x hx
    have hgx : (g x).im = 0 := by
      rcases eq_or_ne x 0 with rfl | hx0
      exacts [by simpa using hg0im, hx hx0]
    simp [hh, hgc, div_ofReal_im, hgx]
  obtain ⟨ρ, hρ, w, hok, hle, hsign, hcover⟩ := exists_sectors N.M_pos (h := h) (hg.div analyticAt_const hg0)
    (div_self hg0) hhreal
  -- A smaller disc, with no zero or pole and with `Φ - 1 = z^M g`.
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), N.Φ z - 1 = z ^ N.M * g z ∧ aeval z N.A ≠ 0 ∧ aeval z N.B ≠ 0 :=
    heq.and ((N.A.continuous_aeval.continuousAt.eventually_ne h0A).and
      (N.B.continuous_aeval.continuousAt.eventually_ne h0B))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ₀ := min ρ (ε / 2) with hρ₀
  have H' : ∀ z : ℂ, ‖z‖ ≤ ρ₀ → N.Φ z - 1 = z ^ N.M * g z ∧ aeval z N.A ≠ 0 ∧ aeval z N.B ≠ 0 := fun z hz ↦ by
    refine H ?_
    rw [dist_zero_right]
    exact (hz.trans (min_le_right _ _)).trans_lt (by linarith)
  have hsub : Ioo 0 ρ₀ ⊆ Ioo 0 ρ := Ioo_subset_Ioo_right (min_le_left _ _)
  have htube (i : ℕ) : tube (Ioo 0 ρ₀) (w i) (w (i + 1)) ⊆ tube (Ioo 0 ρ) (w i) (w (i + 1)) :=
    fun z hz ↦ ⟨hsub hz.1, hz.2⟩
  have him : ∀ z : ℂ, ‖z‖ ≤ ρ₀ → (N.Φ z).im = c * (z ^ N.M * h z).im := fun z hz ↦ by
    have : N.Φ z - 1 = (c : ℂ) * (z ^ N.M * h z) := by
      rw [(H' z hz).1, ← hgc]
      simp only [hh]
      field_simp
    rw [← im_ofReal_mul, ← this, sub_im, one_im, sub_zero]
  have hok' (i : Fin N.M) : TubeOK (Ioo 0 ρ₀) (w i) (w (i + 1)) := (hok i i.2).comp continuousOn_id hsub
  have hne : ∀ i : Fin N.M, ∀ z ∈ tube (Ioo 0 ρ₀) (w i) (w (i + 1)),
      0 < (-1) ^ (i : ℕ) * (z ^ N.M * h z).im := fun i z hz ↦ hsign i i.2 z (htube i hz)
  refine ⟨{
    ρ₀ := ρ₀
    ρ₀_pos := lt_min hρ (half_pos hε)
    lo := fun i ↦ w i
    hi := fun i ↦ w (i + 1)
    ok := hok'
    regular := fun z hz ↦ (H' z hz).2
    ordered := fun i j hij r hr ↦ hle _ _ hij j.2.le r (hsub hr)
    free := fun i z hz ↦ ⟨im_pos_of_mem_tube (hok' i) hz, ?_⟩
    cover := fun z hz hzρ ↦ ?_
    alternate := fun i j hij z hz u hu ↦ ?_ }⟩
  · rw [him z hz.1.2.le]
    exact mul_ne_zero hc0 (right_ne_zero_of_mul (hne i z hz).ne')
  · have hne' : (z ^ N.M * h z).im ≠ 0 := right_ne_zero_of_mul (him z hzρ.le ▸ hz.2)
    obtain ⟨i, hi, hzi⟩ := hcover z (hzρ.trans_le (min_le_left _ _)) hz.1 hne'
    exact ⟨⟨i, hi⟩, ⟨norm_pos_iff.2 fun e ↦ by simpa [e] using hz.1, hzρ⟩, hzi.2⟩
  · have h1 := hne i z hz
    have h2 := hne j u hu
    rw [hij, pow_succ] at h2
    have h3 := mul_pos h1 h2
    have h4 : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h5 : (z ^ N.M * h z).im * (u ^ N.M * h u).im < 0 := by
      have : (-1 : ℝ) ^ (i : ℕ) * (z ^ N.M * h z).im * ((-1) ^ (i : ℕ) * -1 * (u ^ N.M * h u).im)
          = -(((-1) ^ (i : ℕ)) ^ 2 * ((z ^ N.M * h z).im * (u ^ N.M * h u).im)) := by ring
      rw [this, h4, one_mul] at h3
      linarith
    rw [him z hz.1.2.le, him u hu.1.2.le, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.2 hc0) h5

end Hayman274.Net
