module

public import Hayman274.NetDefs

@[expose] public section

/-!
# Local structure at zeros and poles (net proof, Lemma 1, (1a), (1b), (1.1))

The coordinate `ζ` with `Φ - Φ z₀ = ζ^m`. For real `z₀` the claim that `ζ` keeps the upper half plane needs an argument:
`ζ` is conjugation equivariant with `ζ' z₀ > 0`, so strict differentiability between `z` and `conj z` shows that
`Im ζ z` has the sign of `Im z`.
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate

/-- **Lemma 1**, any point: a zero of order `m` is the `m`-th power of a local coordinate. -/
lemma exists_pow_coordinate {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) {m : ℕ} (hm : m ≠ 0)
    (hord : analyticOrderAt f z₀ = m) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ e z₀ = 0 ∧ ∀ z ∈ e.source, f z = e z ^ m := by
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hord
  -- an `m`-th root `h` of `g` near `z₀`
  obtain ⟨h, hh, hh0, hhm⟩ : ∃ h : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, h z ^ m = g z := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (g z₀) hpos
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hg0 (by simpa [zero_pow hm] using hw.symm)
    have hu : AnalyticAt ℂ (fun z ↦ g z / g z₀) z₀ := hg.div_const
    have hslit : g z₀ / g z₀ ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
    have hlog : AnalyticAt ℂ (fun z ↦ Complex.log (g z / g z₀)) z₀ :=
      (analyticAt_clog hslit).comp (f := fun z ↦ g z / g z₀) (x := z₀) hu
    refine ⟨fun z ↦ w * cexp (Complex.log (g z / g z₀) / m), analyticAt_const.mul (hlog.div_const.cexp),
      by simp [div_self hg0, hw0], ?_⟩
    filter_upwards [hu.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit)] with z hz
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm', exp_log (slitPlane_ne_zero hz), hw]
    field_simp
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z ↦ (z - z₀) * h z := ⟨_, rfl⟩
  have hψa : AnalyticAt ℂ ψ z₀ := by
    rw [hψdef]; exact (analyticAt_id.sub analyticAt_const).mul hh
  have hψd : HasDerivAt ψ (h z₀) z₀ := by
    have hd : HasDerivAt (fun z ↦ (z - z₀) * h z) (1 * h z₀ + (z₀ - z₀) * deriv h z₀) z₀ :=
      ((hasDerivAt_id' z₀).sub_const z₀).mul hh.differentiableAt.hasDerivAt
    rw [hψdef]
    convert hd using 1
    simp
  have hS : HasStrictDerivAt ψ (h z₀) z₀ := by
    rw [← hψd.deriv]
    exact hψa.hasStrictDerivAt
  have hF := hS.hasStrictFDerivAt_equiv hh0
  have hSn : {z | f z = ψ z ^ m} ∈ 𝓝 z₀ := by
    filter_upwards [hfg, hhm] with z hz hhz
    show f z = ψ z ^ m
    rw [hz, hψdef]
    simp only [mul_pow, hhz, smul_eq_mul]
  refine ⟨(hF.toOpenPartialHomeomorph ψ).restr {z | f z = ψ z ^ m}, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨hF.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.2 hSn⟩
  · rw [OpenPartialHomeomorph.restr_apply, hF.toOpenPartialHomeomorph_coe, hψdef]
    simp
  · intro z hz
    rw [OpenPartialHomeomorph.restr_source] at hz
    rw [OpenPartialHomeomorph.restr_apply, hF.toOpenPartialHomeomorph_coe]
    exact interior_subset hz.2

/-- **Lemma 1**, real point of a real function: the coordinate is real and keeps the upper half plane. -/
lemma exists_real_pow_coordinate {f : ℂ → ℂ} (hsymm : ∀ z, f (conj z) = conj (f z)) {x₀ : ℝ}
    (hf : AnalyticAt ℂ f x₀) {m : ℕ} (hm : m ≠ 0) (hord : analyticOrderAt f x₀ = m) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ (x₀ : ℂ) ∈ e.source ∧ e x₀ = 0 ∧
      (∀ z ∈ e.source, f z = ε * e z ^ m) ∧ (∀ z ∈ e.source, (0 < (e z).im ↔ 0 < z.im)) ∧
      ∀ z ∈ e.source, ((e z).im = 0 ↔ z.im = 0) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hord
  simp only [smul_eq_mul] at hfg
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (x₀ : ℂ)) (𝓝 x₀) := by
    simpa using Complex.continuous_conj.tendsto (x₀ : ℂ)
  -- the unit part `g` is conjugation equivariant: away from `x₀` by division, at `x₀` by continuity
  have hgne : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), g (conj z) = conj (g z) := by
    filter_upwards [(hfg.and (hconj.eventually hfg)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z ⟨h1, h2⟩ hz
    have hz' : conj z - (x₀ : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h ↦ hz (by simpa using congrArg conj h)
    refine mul_left_cancel₀ (pow_ne_zero m hz') ?_
    rw [← h2, hsymm, h1, map_mul, map_pow, map_sub, conj_ofReal]
  have hgx : conj (g x₀) = g x₀ := by
    refine tendsto_nhds_unique (f := fun z ↦ conj (g z)) (l := 𝓝[≠] (x₀ : ℂ)) ?_ ?_
    · exact (Complex.continuous_conj.continuousAt.comp hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    · exact ((hg.continuousAt.tendsto.comp hconj).mono_left nhdsWithin_le_nhds).congr' hgne
  have hgconj : ∀ᶠ z in 𝓝 (x₀ : ℂ), g (conj z) = conj (g z) := by
    filter_upwards [eventually_nhdsWithin_iff.1 hgne] with z hz
    rcases eq_or_ne z x₀ with rfl | h
    · rw [conj_ofReal, hgx]
    · exact hz h
  -- `g x₀` is a nonzero real `a`, and `ε` is its sign
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g x₀ = a := ⟨_, (conj_eq_iff_re.1 hgx).symm⟩
  have ha0 : a ≠ 0 := fun h ↦ hg0 (by rw [ha, h, ofReal_zero])
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ |a| = ε * a := by
    rcases ha0.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h, neg_one_mul]⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h, one_mul]⟩
  have hε2 : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the real `m`-th root `h` of `ε g`
  obtain ⟨ρ, hρ0, hρm⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ m = |a| :=
    ⟨|a| ^ (m : ℝ)⁻¹, Real.rpow_pos_of_pos (abs_pos.2 ha0) _, Real.rpow_inv_natCast_pow (abs_nonneg a) hm⟩
  have hu : AnalyticAt ℂ (fun z ↦ g z / g x₀) x₀ := hg.div_const
  have hslit : g x₀ / g x₀ ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
  have hlog : AnalyticAt ℂ (fun z ↦ Complex.log (g z / g x₀)) x₀ :=
    (analyticAt_clog hslit).comp (f := fun z ↦ g z / g x₀) (x := (x₀ : ℂ)) hu
  have hev : ∀ᶠ z in 𝓝 (x₀ : ℂ), g z / g x₀ ∈ slitPlane :=
    hu.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit)
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℂ, h = fun z ↦ (ρ : ℂ) * cexp (Complex.log (g z / g x₀) / m) := ⟨_, rfl⟩
  have hh : AnalyticAt ℂ h x₀ := by rw [hhdef]; exact analyticAt_const.mul hlog.div_const.cexp
  have hhx : h x₀ = ρ := by simp [hhdef, div_self hg0]
  have hhm : ∀ᶠ z in 𝓝 (x₀ : ℂ), g z = ε * h z ^ m := by
    filter_upwards [hev] with z hz
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0
    simp only [hhdef, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ hm', exp_log (slitPlane_ne_zero hz), ha, ← ofReal_pow, hρm, hεa, ofReal_mul]
    field_simp
    linear_combination -g z * hε2
  have hhconj : ∀ᶠ z in 𝓝 (x₀ : ℂ), h (conj z) = conj (h z) := by
    filter_upwards [hgconj, hev] with z hz hs
    have hq : g (conj z) / g x₀ = conj (g z / g x₀) := by rw [map_div₀, hz, hgx]
    simp only [hhdef, map_mul, conj_ofReal, ← exp_conj, map_div₀ _ (Complex.log _), map_natCast]
    rw [hq, log_conj _ (slitPlane_arg_ne_pi hs)]
  -- the coordinate `ψ = (z - x₀) h`
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z ↦ (z - x₀) * h z := ⟨_, rfl⟩
  have hψa : AnalyticAt ℂ ψ x₀ := by
    rw [hψdef]; exact (analyticAt_id.sub analyticAt_const).mul hh
  have hψd : HasDerivAt ψ ρ x₀ := by
    have hd : HasDerivAt (fun z ↦ (z - x₀) * h z) (1 * h x₀ + (x₀ - x₀) * deriv h x₀) x₀ :=
      ((hasDerivAt_id' (x₀ : ℂ)).sub_const (x₀ : ℂ)).mul hh.differentiableAt.hasDerivAt
    rw [hψdef]
    convert hd using 1
    simp [hhx]
  have hS : HasStrictDerivAt ψ (ρ : ℂ) x₀ := by
    rw [← hψd.deriv]
    exact hψa.hasStrictDerivAt
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  have hF := hS.hasStrictFDerivAt_equiv hρ'
  -- strict differentiability between `z` and `conj z` compares the imaginary parts
  have him : ∀ᶠ z in 𝓝 (x₀ : ℂ), |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im| := by
    have hpair : Tendsto (fun z : ℂ ↦ (z, conj z)) (𝓝 (x₀ : ℂ)) (𝓝 ((x₀ : ℂ), (x₀ : ℂ))) :=
      tendsto_id.prodMk_nhds hconj
    have ho := hpair.eventually (hS.hasStrictFDerivAt.isLittleO.def (half_pos hρ0))
    filter_upwards [ho, hhconj] with z hz hhz
    have hψc : ψ (conj z) = conj (ψ z) := by simp only [hψdef, hhz, map_mul, map_sub, conj_ofReal]
    have e1 : ψ z - ψ (conj z) - (z - conj z) * ρ = ((2 * ((ψ z).im - ρ * z.im) : ℝ) : ℂ) * Complex.I := by
      rw [hψc, sub_conj, sub_conj]
      push_cast
      ring
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hz
    rw [e1, sub_conj, norm_mul, norm_mul, norm_I, mul_one, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_two] at hz
    linarith
  have hSn : {z | f z = ε * ψ z ^ m ∧ |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im|} ∈ 𝓝 (x₀ : ℂ) := by
    filter_upwards [hfg, hhm, him] with z hz hhz hi
    refine ⟨?_, hi⟩
    rw [hz, hhz, hψdef, mul_pow]
    ring
  have hsign : ∀ z : ℂ, |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im| →
      (0 < (ψ z).im ↔ 0 < z.im) ∧ ((ψ z).im = 0 ↔ z.im = 0) := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [abs_of_neg h] at h1 h2
      have : (ψ z).im < 0 := by nlinarith [mul_neg_of_pos_of_neg hρ0 h]
      exact ⟨iff_of_false this.le.not_gt h.le.not_gt, iff_of_false this.ne h.ne⟩
    · rw [h, abs_zero, mul_zero] at h1 h2
      rw [mul_zero] at h1 h2
      have : (ψ z).im = 0 := by linarith
      rw [this, h]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [abs_of_pos h] at h1 h2
      have : 0 < (ψ z).im := by nlinarith [mul_pos hρ0 h]
      exact ⟨iff_of_true this h, iff_of_false this.ne' h.ne'⟩
  have hmem : ∀ z ∈ ((hF.toOpenPartialHomeomorph ψ).restr
      {z | f z = ε * ψ z ^ m ∧ |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im|}).source,
      f z = ε * ψ z ^ m ∧ |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im| := fun z hz ↦ by
    rw [OpenPartialHomeomorph.restr_source] at hz
    exact interior_subset hz.2
  refine ⟨(hF.toOpenPartialHomeomorph ψ).restr
    {z | f z = ε * ψ z ^ m ∧ |(ψ z).im - ρ * z.im| ≤ ρ / 2 * |z.im|}, ε, hε, ?_, ?_,
    fun z hz ↦ (hmem z hz).1, fun z hz ↦ (hsign z (hmem z hz).2).1, fun z hz ↦ (hsign z (hmem z hz).2).2⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨hF.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.2 hSn⟩
  · show ψ x₀ = 0
    simp [hψdef]

/-- A real polynomial that vanishes on a neighbourhood of a point is zero (identity theorem). -/
lemma eq_zero_of_eventually_aeval {q : ℝ[X]} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, aeval w q = 0) : q = 0 := by
  have hq : AnalyticOnNhd ℂ (fun w : ℂ ↦ aeval w q) univ := fun w _ ↦
    (Polynomial.differentiable_aeval q).analyticAt w
  have h0 := hq.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) h
  refine (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).1 (Polynomial.funext fun w ↦ ?_)
  simpa [eval_map, aeval_def] using h0 (mem_univ w)

/-- Inversion preserves "not real" (the imaginary part of `c⁻¹` vanishes exactly when that of `c` does). -/
lemma im_inv_ne_zero_iff {c : ℂ} : (c⁻¹).im ≠ 0 ↔ c.im ≠ 0 := by
  rw [inv_im]
  constructor
  · intro h hc
    exact h (by rw [hc]; simp)
  · intro h
    have hc0 : c ≠ 0 := fun h0 ↦ h (by rw [h0]; simp)
    exact div_ne_zero (neg_ne_zero.2 h) (normSq_pos.2 hc0).ne'

/-- **(1a)**: a real pole on the boundary of a region is the end point of a short path in the region. -/
lemma exists_joinedIn_pole (N : NetData) {Ω : Set ℂ} (hΩ : N.IsRegion Ω) {p : ℂ} (hp : aeval p N.B = 0)
    (hpc : p ∈ closure Ω) {V : Set ℂ} (hV : V ∈ 𝓝 p) : ∃ w ∈ Ω, JoinedIn (insert p (Ω ∩ V)) p w := by
  obtain ⟨z₁, -, hΩeq⟩ := hΩ
  have hΩfree : Ω ⊆ N.free := hΩeq ▸ connectedComponentIn_subset _ _
  -- `Ψ = 1 / Φ` is analytic at the pole `p`, where it vanishes to a finite order
  have hpA : aeval p N.A ≠ 0 := fun h ↦ N.pole_ne_zero h hp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun z ↦ aeval z N.B * cexp (aeval z N.Q) / aeval z N.A := ⟨_, rfl⟩
  have hΨz : ∀ z, Ψ z = aeval z N.B * cexp (aeval z N.Q) / aeval z N.A := fun z ↦ by rw [hΨ]
  have hΦΨ : ∀ z, N.Φ z = (Ψ z)⁻¹ := fun z ↦ by
    simp only [NetData.Φ, hΨz, inv_div, Complex.exp_neg]
    ring
  have hBa : AnalyticAt ℂ (fun z ↦ aeval z N.B) p := (Polynomial.differentiable_aeval N.B).analyticAt p
  have hQa : AnalyticAt ℂ (fun z ↦ cexp (aeval z N.Q)) p :=
    ((Polynomial.differentiable_aeval N.Q).analyticAt p).cexp
  have hAa : AnalyticAt ℂ (fun z ↦ aeval z N.A) p := (Polynomial.differentiable_aeval N.A).analyticAt p
  have hΨa : AnalyticAt ℂ Ψ p := by
    rw [hΨ]
    exact (hBa.mul hQa).div hAa hpA
  have hΨp : Ψ p = 0 := by rw [hΨz, hp, zero_mul, zero_div]
  have hfin : analyticOrderAt Ψ p ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hA' : ∀ᶠ z in 𝓝 p, aeval z N.A ≠ 0 := hAa.continuousAt.eventually_ne hpA
    have hB0 : ∀ᶠ z in 𝓝 p, aeval z N.B = 0 := by
      filter_upwards [htop, hA'] with z hz hA
      rw [hΨz, div_eq_zero_iff, mul_eq_zero] at hz
      rcases hz with (hz | hz) | hz
      · exact hz
      · exact absurd hz (exp_ne_zero _)
      · exact absurd hz hA
    have hB := eq_zero_of_eventually_aeval hB0
    have hB1 := N.B0
    rw [hB, eval_zero] at hB1
    exact zero_ne_one hB1
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h0 : analyticOrderAt Ψ p = 0 := by rw [← hm]; simp
    exact (hΨa.analyticOrderAt_eq_zero.1 h0) hΨp
  obtain ⟨e, hpe, he0, hee⟩ := exists_pow_coordinate hΨa hm0 hm.symm
  -- `Ψ` is real on the real axis, by conjugation symmetry
  have hΨconj : ∀ z, Ψ (conj z) = conj (Ψ z) := fun z ↦ by
    simp only [hΨz, NetData.conj_aeval, map_div₀, map_mul, exp_conj]
  have hΨreal : ∀ z : ℂ, z.im = 0 → (Ψ z).im = 0 := fun z hz ↦ by
    have h := hΨconj z
    rw [conj_eq_iff_im.2 hz] at h
    exact conj_eq_iff_im.1 h.symm
  -- the pole `p` is real and `e` sends it to `0`
  have hsymm0 : e.symm 0 = p := by rw [← he0]; exact e.left_inv hpe
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hpe
  have hnhds : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
    inter_mem (e.open_target.mem_nhds h0t)
      ((e.continuousAt_symm h0t).preimage_mem_nhds (by rw [hsymm0]; exact hV))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  -- a point of `Ω` close to `p`
  have hzt : e.source ∩ e ⁻¹' Metric.ball 0 r ∈ 𝓝 p :=
    inter_mem (e.open_source.mem_nhds hpe)
      ((e.continuousAt hpe).preimage_mem_nhds (by rw [he0]; exact Metric.ball_mem_nhds 0 hr))
  obtain ⟨z, ⟨hzs, hzb⟩, hzΩ⟩ := mem_closure_iff_nhds.1 hpc _ hzt
  have hzfree : z ∈ N.free := hΩfree hzΩ
  have hΩz : connectedComponentIn N.free z = Ω := by
    rw [hΩeq] at hzΩ ⊢
    exact (connectedComponentIn_eq hzΩ).symm
  -- the segment from `p` to `z` in the coordinate, and its preimage
  have hζm : (Ψ z).im ≠ 0 := by
    rw [← im_inv_ne_zero_iff, ← hΦΨ]
    exact hzfree.2
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * e z ∈ Metric.ball 0 r := by
    intro s hs
    have hzb' : ‖e z‖ < r := by rw [← dist_zero_right]; exact Metric.mem_ball.1 hzb
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖(s : ℂ) * e z‖ = s * ‖e z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      _ ≤ ‖e z‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
      _ < r := hzb'
  have hmapsto : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * e z ∈ e.target := fun s hs ↦
    (hball (hstep s hs)).1
  -- the image of `(0, 1]` is connected, lies in the free set, and contains `z`
  set C : Set ℂ := (fun s : ℝ ↦ e.symm ((s : ℂ) * e z)) '' Ioc 0 1 with hCdef
  have hCcont : ContinuousOn (fun s : ℝ ↦ e.symm ((s : ℂ) * e z)) (Ioc 0 1) := by
    refine (e.continuousOn_symm.comp (by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) * e z).continuousOn ?_)
    exact fun s hs ↦ hmapsto s (Ioc_subset_Icc_self hs)
  have hC_conn : IsPreconnected C := isPreconnected_Ioc.image _ hCcont
  have hzC : z ∈ C := ⟨1, ⟨one_pos, le_rfl⟩, by simp [e.left_inv hzs]⟩
  -- every point of `C` is not real and has `Φ` non-real
  have hC_im : ∀ u ∈ C, (Ψ u).im ≠ 0 ∧ u.im ≠ 0 := by
    rintro u ⟨s, hs, rfl⟩
    have hue : e (e.symm ((s : ℂ) * e z)) = (s : ℂ) * e z := e.right_inv (hmapsto s (Ioc_subset_Icc_self hs))
    have hus : e.symm ((s : ℂ) * e z) ∈ e.source := e.map_target (hmapsto s (Ioc_subset_Icc_self hs))
    have hΨu : (Ψ (e.symm ((s : ℂ) * e z))).im ≠ 0 := by
      rw [hee _ hus, hue, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
      refine mul_ne_zero (pow_pos hs.1 m).ne' ?_
      rw [← hee z hzs]
      exact hζm
    exact ⟨hΨu, fun h ↦ hΨu (hΨreal _ h)⟩
  -- `C` lies in the upper half plane: it is connected, avoids the real axis, and contains `z`
  have hCup : C ⊆ {w | 0 < w.im} := by
    have hu : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hv : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hd : Disjoint {w : ℂ | 0 < w.im} {w : ℂ | w.im < 0} :=
      Set.disjoint_left.2 fun w (h1 : 0 < w.im) (h2 : w.im < 0) ↦ lt_asymm h1 h2
    have hcover : C ⊆ {w : ℂ | 0 < w.im} ∪ {w : ℂ | w.im < 0} := fun w hw ↦ by
      rcases lt_or_gt_of_ne (hC_im w hw).2 with h | h
      exacts [Or.inr h, Or.inl h]
    exact hC_conn.subset_left_of_subset_union hu hv hd hcover ⟨z, hzC, hzfree.1⟩
  have hCfree : C ⊆ N.free := fun u hu ↦ ⟨hCup hu, by rw [hΦΨ]; exact (im_inv_ne_zero_iff).2 (hC_im u hu).1⟩
  have hCΩ : C ⊆ Ω := by
    rw [← hΩz]
    exact hC_conn.subset_connectedComponentIn hzC hCfree
  -- the path `t ↦ e⁻¹(t ζ)` from `p` to `z`
  have hcontγ : Continuous fun t : unitInterval ↦ e.symm (((t : ℝ) : ℂ) * e z) :=
    e.continuousOn_symm.comp_continuous (by fun_prop) fun t ↦ hmapsto t t.2
  let γ : Path p z :=
    { toFun := fun t ↦ e.symm (((t : ℝ) : ℂ) * e z)
      continuous_toFun := hcontγ
      source' := by simp [hsymm0]
      target' := by simp [e.left_inv hzs] }
  refine ⟨z, hzΩ, γ, fun t ↦ ?_⟩
  by_cases ht : (t : ℝ) = 0
  · have hγp : γ t = p := by
      show e.symm (((t : ℝ) : ℂ) * e z) = p
      rw [ht, ofReal_zero, zero_mul, hsymm0]
    rw [hγp]
    exact Set.mem_insert _ _
  · have ht' : (t : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2⟩
    exact Set.mem_insert_of_mem _ ⟨hCΩ ⟨t, ht', rfl⟩, (hball (hstep t t.2)).2⟩

/-- The sector index `⌊m arg ζ / π⌋` of a point off the net `Im ζ^m = 0`: it lies strictly inside its sector. -/
lemma sector_of_im_pow_ne_zero {m : ℕ} (hm : m ≠ 0) {ζ : ℂ} (h : (ζ ^ m).im ≠ 0) :
    ζ.arg ∈ Ioo (⌊m * ζ.arg / π⌋ * π / m) ((⌊m * ζ.arg / π⌋ + 1) * π / m) ∧
      ⌊m * ζ.arg / π⌋ ∈ Finset.Ico (-m : ℤ) m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hint : ∀ j : ℤ, (m : ℝ) * ζ.arg / π ≠ j := by
    intro j hj
    rw [div_eq_iff Real.pi_ne_zero] at hj
    refine h ?_
    rw [← polar_norm_arg ζ, polar, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← ofReal_pow, im_ofReal_mul,
      ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im, hj, Real.sin_int_mul_pi, mul_zero]
  have hlt : (⌊m * ζ.arg / π⌋ : ℝ) < m * ζ.arg / π := lt_of_le_of_ne (Int.floor_le _) (hint _).symm
  have hgt := Int.lt_floor_add_one ((m : ℝ) * ζ.arg / π)
  have hup : (m : ℝ) * ζ.arg / π ≤ m := by
    rw [div_le_iff₀ Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (arg_le_pi ζ) hm0.le
  have hlow : -(m : ℝ) < m * ζ.arg / π := by
    rw [lt_div_iff₀ Real.pi_pos, neg_mul, ← mul_neg]
    exact mul_lt_mul_of_pos_left (neg_pi_lt_arg ζ) hm0
  refine ⟨⟨?_, ?_⟩, Finset.mem_Ico.2 ⟨?_, ?_⟩⟩
  · rw [div_lt_iff₀ hm0, mul_comm ζ.arg]
    exact (lt_div_iff₀ Real.pi_pos).1 hlt
  · rw [lt_div_iff₀ hm0, mul_comm ζ.arg]
    exact (div_lt_iff₀ Real.pi_pos).1 hgt
  · exact Int.le_floor.2 (by push_cast; exact hlow.le)
  · exact Int.floor_lt.2 (by exact_mod_cast lt_of_le_of_ne hup (by exact_mod_cast hint m))

/-- A point of the open sector `k` has `arg` equal to its angle, sector index `k` and is off the net. -/
lemma polar_sector {m : ℕ} (hm : m ≠ 0) {k : ℤ} (hk : k ∈ Finset.Ico (-m : ℤ) m) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (k * π / m) ((k + 1) * π / m)) :
    (polar ρ θ).arg = θ ∧ ⌊m * θ / π⌋ = k ∧ (polar ρ θ ^ m).im ≠ 0 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  have h1 : (k : ℝ) * π < θ * m := (div_lt_iff₀ hm0).1 hθ.1
  have h2 : θ * m < (k + 1) * π := (lt_div_iff₀ hm0).1 hθ.2
  have hk1' : -(m : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hk2
  have hlow : -π < θ := lt_of_mul_lt_mul_right (by nlinarith [Real.pi_pos]) hm0.le
  have hup : θ ≤ π := le_of_lt (lt_of_mul_lt_mul_right (by nlinarith [Real.pi_pos]) hm0.le)
  have hfloor : ⌊m * θ / π⌋ = k := by
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ Real.pi_pos]
      linarith
    · rw [div_lt_iff₀ Real.pi_pos]
      linarith
  refine ⟨?_, hfloor, ?_⟩
  · rw [polar, exp_mul_I, arg_mul_cos_add_sin_mul_I hρ ⟨hlow, hup⟩]
  · rw [polar, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← ofReal_pow, im_ofReal_mul, ← ofReal_natCast,
      ← ofReal_mul, exp_ofReal_mul_I_im]
    refine mul_ne_zero (pow_pos hρ m).ne' fun hs ↦ ?_
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hs
    have hj1 : (k : ℝ) < j := lt_of_mul_lt_mul_right (by linarith) Real.pi_pos.le
    have hj2 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith) Real.pi_pos.le
    have : k < j := by exact_mod_cast hj1
    have : j < k + 1 := by exact_mod_cast hj2
    omega

/-- The sector count behind (1b). Near `z`, where `Φ = ε ζ^m`, each region with `z` in its closure contains a whole
sector of the coordinate `ζ`; `K` lists the sectors that points of regions near `z` can have. -/
lemma encard_regions_le_card (N : NetData) {z : ℂ} (e : OpenPartialHomeomorph ℂ ℂ) (hz : z ∈ e.source)
    (he0 : e z = 0) {m : ℕ} (hm : m ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (hΦ : ∀ u ∈ e.source, N.Φ u = ε * e u ^ m)
    {V : Set ℂ} (hV : V ∈ 𝓝 z) (K : Finset ℤ) (hKI : K ⊆ Finset.Ico (-m : ℤ) m)
    (hK : ∀ u ∈ e.source, u ∈ N.free → ⌊m * (e u).arg / π⌋ ∈ K)
    (hup : ∀ u ∈ e.source, u ∈ V → ⌊m * (e u).arg / π⌋ ∈ K → (e u ^ m).im ≠ 0 → 0 < u.im) :
    {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}.encard ≤ K.card := by
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hz
  have hsymm0 : e.symm 0 = z := by rw [← he0]; exact e.left_inv hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds h0t)
    ((e.continuousAt_symm h0t).preimage_mem_nhds (show V ∈ 𝓝 (e.symm 0) by rwa [hsymm0])))
  have hfree_im : ∀ u ∈ e.source, (N.Φ u).im = ε * (e u ^ m).im := fun u hu ↦ by rw [hΦ u hu, im_ofReal_mul]
  -- a point of each region close to `z`
  have hpt : ∀ Ω ∈ {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}, ∃ w ∈ Ω, w ∈ e.source ∧ ‖e w‖ < r := by
    intro Ω hΩ
    have hnhds : e.source ∩ e ⁻¹' Metric.ball 0 r ∈ 𝓝 z :=
      inter_mem (e.open_source.mem_nhds hz)
        ((e.continuousAt hz).preimage_mem_nhds (by rw [he0]; exact Metric.ball_mem_nhds 0 hr))
    obtain ⟨w, ⟨hws, hwb⟩, hwΩ⟩ := mem_closure_iff_nhds.1 hΩ.2 _ hnhds
    exact ⟨w, hwΩ, hws, by simpa using hwb⟩
  choose! w hwΩ hws hwr using hpt
  have hoff : ∀ Ω ∈ {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}, (e (w Ω) ^ m).im ≠ 0 := fun Ω hΩ h ↦
    (hΩ.1.subset (hwΩ Ω hΩ)).2 (by rw [hfree_im _ (hws Ω hΩ), h, mul_zero])
  have hmaps : ∀ Ω ∈ {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}, ⌊m * (e (w Ω)).arg / π⌋ ∈ K := fun Ω hΩ ↦
    hK _ (hws Ω hΩ) (hΩ.1.subset (hwΩ Ω hΩ))
  rw [← encard_coe_eq_coe_finsetCard]
  refine encard_le_encard_of_injOn (f := fun Ω ↦ ⌊m * (e (w Ω)).arg / π⌋) hmaps fun Ω hΩ Ω' hΩ' heq ↦ ?_
  simp only at heq
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊m * (e (w Ω)).arg / π⌋ := ⟨_, rfl⟩
  have hkK : k ∈ K := hk ▸ hmaps Ω hΩ
  -- the preimage of the sector `k` is a connected subset of `free`
  set S : Set ℂ := (fun p : ℝ × ℝ ↦ polar p.1 p.2) '' (Ioo 0 r ×ˢ Ioo (k * π / m) ((k + 1) * π / m)) with hSdef
  have hSball : S ⊆ Metric.ball 0 r := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff, norm_polar hp.1.1.le]
    exact hp.1.2
  have hSpre : IsPreconnected S := by
    refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    unfold polar
    fun_prop
  have hCpre : IsPreconnected (e.symm '' S) :=
    hSpre.image _ (e.continuousOn_symm.mono fun x hx ↦ (hball (hSball hx)).1)
  have hCfree : e.symm '' S ⊆ N.free := by
    rintro _ ⟨x, hx, rfl⟩
    have hxt : x ∈ e.target := (hball (hSball hx)).1
    have hus : e.symm x ∈ e.source := e.map_target hxt
    have hex : e (e.symm x) = x := e.right_inv hxt
    have hxV : e.symm x ∈ V := (hball (hSball hx)).2
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨harg, hfl, hne⟩ := polar_sector hm (hKI hkK) hp.1.1 hp.2
    have hne' : (e (e.symm x) ^ m).im ≠ 0 := by rwa [hex, ← hpx]
    refine ⟨hup _ hus hxV ?_ hne', ?_⟩
    · rw [hex, ← hpx]
      dsimp only
      rw [harg, hfl]
      exact hkK
    · rw [hfree_im _ hus]
      exact mul_ne_zero hε hne'
  have hmem : ∀ Ω₁ ∈ {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}, ⌊m * (e (w Ω₁)).arg / π⌋ = k → w Ω₁ ∈ e.symm '' S := by
    intro Ω₁ h₁ hk₁
    have hne := hoff Ω₁ h₁
    have hζ : e (w Ω₁) ≠ 0 := fun h ↦ hne (by rw [h, zero_pow hm, zero_im])
    have hsec := (sector_of_im_pow_ne_zero hm hne).1
    rw [hk₁] at hsec
    exact ⟨e (w Ω₁), ⟨(‖e (w Ω₁)‖, (e (w Ω₁)).arg), ⟨⟨norm_pos_iff.2 hζ, hwr Ω₁ h₁⟩, hsec⟩,
      polar_norm_arg _⟩, e.left_inv (hws Ω₁ h₁)⟩
  have h1 := hmem Ω hΩ hk.symm
  have h2 := hmem Ω' hΩ' (heq.symm.trans hk.symm)
  have hs1 := hΩ.1.subset_of_inter hCpre hCfree ⟨_, h1, hwΩ Ω hΩ⟩
  have hs2 := hΩ'.1.subset_of_inter hCpre hCfree ⟨_, h2, hwΩ Ω' hΩ'⟩
  exact hΩ.1.eq_of_inter hΩ'.1 ⟨_, hs1 h1, hs2 h1⟩

/-- The numerator, over `ℂ`, is not zero. -/
lemma map_A_ne_zero (N : NetData) : N.A.map (algebraMap ℝ ℂ) ≠ 0 :=
  Polynomial.map_ne_zero fun h ↦ by simpa [h] using N.A0

/-- A zero of `Φ` has order equal to its multiplicity as a root of the numerator, and that order is not `0`. -/
lemma analyticOrderAt_Φ (N : NetData) {z : ℂ} (hz : aeval z N.A = 0) :
    AnalyticAt ℂ N.Φ z ∧ (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z ≠ 0 ∧
      analyticOrderAt N.Φ z = (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hB : aeval z N.B ≠ 0 := N.pole_ne_zero hz
  have hunit : AnalyticAt ℂ (fun w ↦ cexp (-aeval w N.Q) / aeval w N.B) z :=
    (((Polynomial.differentiable_aeval N.Q).analyticAt z).neg.cexp).div
      ((Polynomial.differentiable_aeval N.B).analyticAt z) hB
  have hΦ : AnalyticAt ℂ N.Φ z := by
    have := ((Polynomial.differentiable_aeval N.A).analyticAt z).mul hunit
    refine this.congr (.of_forall fun w ↦ ?_)
    simp only [NetData.Φ, Pi.mul_apply, mul_div_assoc]
  have h0 : (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z ≠ 0 :=
    ((rootMultiplicity_pos (map_A_ne_zero N)).2 (by rwa [IsRoot, eval_map_algebraMap])).ne'
  obtain ⟨R, hR, hRz⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (map_A_ne_zero N) z
  refine ⟨hΦ, h0, hΦ.analyticOrderAt_eq_natCast.2
    ⟨fun w ↦ R.eval w * (cexp (-aeval w N.Q) / aeval w N.B), ?_, ?_, .of_forall fun w ↦ ?_⟩⟩
  · exact ((Polynomial.differentiable R).analyticAt z).mul hunit
  · exact mul_ne_zero (fun h ↦ hRz (dvd_iff_isRoot.2 h)) (div_ne_zero (exp_ne_zero _) hB)
  · have hA : aeval w N.A = (w - z) ^ (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z * R.eval w := by
      rw [← eval_map_algebraMap]
      conv_lhs => rw [hR]
      rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [NetData.Φ, hA, smul_eq_mul, mul_assoc, mul_div_assoc, mul_div_assoc]

/-- (1b), upper half plane: a zero of multiplicity `m` is on the boundary of at most `2 m` regions. -/
lemma encard_regions_at_zero (N : NetData) {z : ℂ} (hz : aeval z N.A = 0) (him : 0 < z.im) :
    {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}.encard ≤ 2 * (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  obtain ⟨hΦ, hm, hord⟩ := analyticOrderAt_Φ N hz
  obtain ⟨e, hze, he0, hee⟩ := exists_pow_coordinate hΦ hm hord
  obtain ⟨m, hmdef⟩ : ∃ m, m = (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z := ⟨_, rfl⟩
  rw [← hmdef] at hm hee ⊢
  have h := encard_regions_le_card N e hze he0 hm one_ne_zero (fun u hu ↦ by rw [hee u hu, ofReal_one, one_mul])
    (V := {u | 0 < u.im}) ((isOpen_lt continuous_const continuous_im).mem_nhds him) (Finset.Ico (-m : ℤ) m)
    subset_rfl (fun u hu hf ↦ (sector_of_im_pow_ne_zero hm (by rw [← hee u hu]; exact hf.2)).2)
    (fun _ _ huV _ _ ↦ huV)
  have hcard : (Finset.Ico (-m : ℤ) m).card = 2 * m := by rw [Int.card_Ico]; omega
  rw [hcard] at h
  exact_mod_cast h

/-- (1b), real axis: a real zero of multiplicity `m` is on the boundary of at most `m` regions. -/
lemma encard_regions_at_real_zero (N : NetData) {z : ℂ} (hz : aeval z N.A = 0) (him : z.im = 0) :
    {Ω | N.IsRegion Ω ∧ z ∈ closure Ω}.encard ≤ (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by rw [him, ofReal_im])⟩
  obtain ⟨hΦ, hm, hord⟩ := analyticOrderAt_Φ N hz
  obtain ⟨e, ε, hε, hxe, he0, hee, hpos, -⟩ := exists_real_pow_coordinate N.Φ_conj hΦ hm hord
  obtain ⟨m, hmdef⟩ : ∃ m, m = (N.A.map (algebraMap ℝ ℂ)).rootMultiplicity (x : ℂ) := ⟨_, rfl⟩
  rw [← hmdef] at hm hee ⊢
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h := encard_regions_le_card N e hxe he0 hm hε0 hee (V := univ) univ_mem (Finset.Ico (0 : ℤ) m)
    (Finset.Ico_subset_Ico_left (by omega)) (fun u hu hf ↦ ?_) (fun u hu _ hk hne ↦ ?_)
  · simpa using h
  · have hne : (e u ^ m).im ≠ 0 := fun h0 ↦ hf.2 (by rw [hee u hu, im_ofReal_mul, h0, mul_zero])
    have harg : 0 ≤ (e u).arg := arg_nonneg_iff.2 ((hpos u hu).2 hf.1).le
    refine Finset.mem_Ico.2 ⟨Int.floor_nonneg.2 (by positivity), ?_⟩
    exact (Finset.mem_Ico.1 (sector_of_im_pow_ne_zero hm hne).2).2
  · refine (hpos u hu).1 ?_
    have hsec := (sector_of_im_pow_ne_zero hm hne).1.1
    have hk0 : (0 : ℝ) ≤ ⌊m * (e u).arg / π⌋ := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    have harg : 0 < (e u).arg := lt_of_le_of_lt (by positivity) hsec
    refine lt_of_le_of_ne (arg_nonneg_iff.1 harg.le) fun h0 ↦ hne ?_
    have hreal : e u = ((e u).re : ℂ) := Complex.ext rfl (by rw [← h0, ofReal_im])
    rw [hreal, ← ofReal_pow, ofReal_im]

/-- **(1.1)**: at most `deg A` regions have a zero of `Φ` on their boundary. -/
theorem card_le_natDegree_of_zero_mem_closure (N : NetData) {ι : Type*} [Fintype ι] (Ω : ι → Set ℂ)
    (hΩ : ∀ i, N.IsRegion (Ω i)) (hinj : Function.Injective Ω)
    (hz : ∀ i, ∃ z ∈ closure (Ω i), aeval z N.A = 0) : Fintype.card ι ≤ N.A.natDegree := by
  classical
  choose z hzc hzA using hz
  set P := N.A.map (algebraMap ℝ ℂ) with hP
  set Z := P.roots.toFinset with hZ
  have hmemZ : ∀ w, w ∈ Z ↔ aeval w N.A = 0 := fun w ↦ by
    rw [hZ, Multiset.mem_toFinset, mem_roots (map_A_ne_zero N), IsRoot, eval_map_algebraMap]
  have hzim : ∀ i, 0 ≤ (z i).im := fun i ↦
    closure_minimal (fun u hu ↦ ((hΩ i).subset hu).1.le) (isClosed_le continuous_const continuous_im) (hzc i)
  -- the regions assigned to one zero
  have hfib : ∀ w ∈ Z, ∀ n : ℕ, {Ω | N.IsRegion Ω ∧ w ∈ closure Ω}.encard ≤ n →
      (Finset.univ.filter fun i ↦ z i = w).card ≤ n := by
    intro w _ n hn
    have h : (↑(Finset.univ.filter fun i ↦ z i = w) : Set ι).encard ≤ {Ω | N.IsRegion Ω ∧ w ∈ closure Ω}.encard := by
      refine encard_le_encard_of_injOn (f := Ω) (fun i hi ↦ ?_) hinj.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi
      exact ⟨hΩ i, hi ▸ hzc i⟩
    rw [encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans hn
  have hbound : ∀ w ∈ Z, (Finset.univ.filter fun i ↦ z i = w).card ≤
      (if 0 < w.im then P.rootMultiplicity w else 0) + (if w.im < 0 then 0 else P.rootMultiplicity w) := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · rw [ite_eq_right h.le.not_gt, ite_eq_left h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi ↦ (hzim i).not_gt (hi ▸ h)
    · rw [ite_eq_right h.le.not_gt, ite_eq_right h.ge.not_gt, zero_add]
      exact hfib w hw _ (encard_regions_at_real_zero N ((hmemZ w).1 hw) h)
    · rw [ite_eq_left h, ite_eq_right h.le.not_gt, ← two_mul]
      exact hfib w hw _ (by exact_mod_cast encard_regions_at_zero N ((hmemZ w).1 hw) h)
  -- conjugation pairs the upper zeros with the lower ones
  have hPconj : P.map (starRingEnd ℂ) = P := by
    rw [hP, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x ↦ conj_ofReal x
  have hmult : ∀ w : ℂ, P.rootMultiplicity (conj w) = P.rootMultiplicity w := fun w ↦ by
    have h := eq_rootMultiplicity_map (p := P) (f := starRingEnd ℂ) (RingHom.injective _) w
    rw [hPconj] at h
    exact h.symm
  have hconjZ : ∀ w ∈ Z, conj w ∈ Z := fun w hw ↦ by
    rw [hmemZ, NetData.conj_aeval, (hmemZ w).1 hw, map_zero]
  have hswap : ∑ w ∈ Z, (if 0 < w.im then P.rootMultiplicity w else 0) =
      ∑ w ∈ Z, (if w.im < 0 then P.rootMultiplicity w else 0) := by
    refine Finset.sum_nbij' conj conj hconjZ hconjZ (fun w _ ↦ conj_conj w) (fun w _ ↦ conj_conj w) fun w _ ↦ ?_
    simp only [conj_im, neg_lt_zero, hmult]
  calc Fintype.card ι = ∑ w ∈ Z, (Finset.univ.filter fun i ↦ z i = w).card :=
        Finset.card_eq_sum_card_fiberwise fun i _ ↦ (hmemZ _).2 (hzA i)
    _ ≤ ∑ w ∈ Z, ((if 0 < w.im then P.rootMultiplicity w else 0) +
          (if w.im < 0 then 0 else P.rootMultiplicity w)) := Finset.sum_le_sum hbound
    _ = ∑ w ∈ Z, P.rootMultiplicity w := by
        rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp
    _ = P.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq]
        simp only [count_roots, hZ]
    _ ≤ N.A.natDegree := (card_roots' P).trans (natDegree_map_le ..)

end Hayman274.Net
