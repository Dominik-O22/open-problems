module

public import Hayman274.NetPolar

@[expose] public section

/-!
# The ends at `∞` (net proof, Lemmas 3 and 4)

**Lemma 3** (`Q = 0`, `ν = deg B - deg A > 0`). `Φ z = c u^ν h u` with `u = 1 / z`, `h` analytic and `h 0 = 1`.
Since `Φ` is real, the ends are the sectors of `u ^ ν * h u` at `0` (`exists_sectors`) with `r` replaced by `1 / r`.

**Lemma 4** (`d = deg Q > 0`). No complex logarithm is needed: `Im log Φ (r e^{iθ})` is, up to the multiple of `π` it
has at `θ = 0`, the integral `ψ r θ` of `Re (w Φ'(w) / Φ(w))` over the arc (`arcArg`). Near `θ = kπ/d`, within
`π / (3d)`, the function `±ψ r` increases and its level sets are the walls of the ends.

The error in (2.4) is `π C r^(d-1)`, and `R₁` is chosen with `4 π C / R₁ ≤ |q_d|`. The inequalities
`-(Bd + 2π) < mπ` and `(m+1)π < Bd + 2π` of an admissible `m` are strict.
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial Bornology
open scoped Real ComplexConjugate

/-! ## Polynomials at `∞` -/

/-- `p z` in terms of the reversed polynomial at `1 / z`. -/
private lemma aeval_eq_pow_mul_reverse (p : ℝ[X]) {z : ℂ} (hz : z ≠ 0) :
    aeval z p = z ^ p.natDegree * aeval z⁻¹ p.reverse := by
  have := invertibleOfNonzero hz
  rw [aeval_def, aeval_def, ← invOf_eq_inv, ← eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z p, mul_comm]

private lemma aeval_zero_reverse (p : ℝ[X]) : aeval (0 : ℂ) p.reverse = p.leadingCoeff := by
  rw [← coeff_zero_eq_aeval_zero', coeff_zero_reverse, Complex.coe_algebraMap]

/-- All roots of a nonzero polynomial lie in some disc. -/
private lemma eventually_aeval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : ∀ᶠ z : ℂ in cobounded ℂ, aeval z p ≠ 0 := by
  have hfin : {z : ℂ | aeval z p = 0}.Finite := by
    refine ((p.map (algebraMap ℝ ℂ)).roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hp), IsRoot, eval_map_algebraMap]
    exact hz
  exact le_cofinite ℂ hfin.compl_mem_cofinite

private lemma exists_norm_aeval_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖aeval z p‖ ≤ C * ‖z‖ ^ n := by
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖p.coeff i‖, by positivity, fun z hz ↦ ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  rw [norm_smul, norm_pow]
  gcongr
  exact Finset.mem_range_succ_iff.1 hi

private lemma exists_le_norm_aeval {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ c, 0 < c ∧ ∀ᶠ z : ℂ in cobounded ℂ, c * ‖z‖ ^ p.natDegree ≤ ‖aeval z p‖ := by
  have hlc : 0 < ‖(p.leadingCoeff : ℂ)‖ := by simpa using hp
  refine ⟨‖(p.leadingCoeff : ℂ)‖ / 2, half_pos hlc, ?_⟩
  have h : Tendsto (fun z : ℂ ↦ ‖aeval z⁻¹ p.reverse‖) (cobounded ℂ) (𝓝 ‖(p.leadingCoeff : ℂ)‖) := by
    rw [← aeval_zero_reverse]
    exact ((p.reverse.continuous_aeval.tendsto 0).comp tendsto_inv₀_cobounded).norm
  filter_upwards [h.eventually_const_le (half_lt_self hlc), eventually_ne_cobounded (0 : ℂ)] with z hz hz0
  rw [aeval_eq_pow_mul_reverse p hz0, norm_mul, norm_pow, mul_comm (‖z‖ ^ _)]
  gcongr

/-- `z p'(z) / p(z)` is bounded at `∞`. -/
private lemma exists_norm_mul_derivative_div_le {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ z : ℂ in cobounded ℂ, ‖z * aeval z p.derivative / aeval z p‖ ≤ C := by
  have hdeg : (X * p.derivative).natDegree ≤ p.natDegree := by
    rcases eq_or_ne p.derivative 0 with h | h
    · simp [h]
    · have := natDegree_derivative_le p
      have : p.natDegree ≠ 0 := fun e ↦ h (derivative_of_natDegree_zero e)
      rw [natDegree_X_mul h]; lia
  obtain ⟨C, hC, hup⟩ := exists_norm_aeval_le hdeg
  obtain ⟨c, hc, hlow⟩ := exists_le_norm_aeval hp
  refine ⟨C / c, div_nonneg hC hc.le, ?_⟩
  filter_upwards [hlow, eventually_cobounded_le_norm (1 : ℝ)] with z hz hz1
  have hpos : 0 < c * ‖z‖ ^ p.natDegree := mul_pos hc (pow_pos (one_pos.trans_le hz1) _)
  have h1 := hup z hz1
  rw [map_mul, aeval_X] at h1
  rw [norm_div]
  calc ‖z * aeval z p.derivative‖ / ‖aeval z p‖ ≤ C * ‖z‖ ^ p.natDegree / (c * ‖z‖ ^ p.natDegree) := by
        gcongr
    _ = C / c := mul_div_mul_right _ _ (pow_ne_zero _ (one_pos.trans_le hz1).ne')

/-! ## Lemma 3 -/

/-- **Lemma 3**: ends for `Q = 0` and `deg A < deg B`. All have index `0` and zero type. -/
theorem exists_endSystem_of_d_eq_zero (N : NetData) (hd : N.d = 0) (hν : N.A.natDegree < N.B.natDegree) :
    Nonempty (EndSystem N) := by
  have hA : N.A ≠ 0 := fun e ↦ by simpa [e] using N.A0
  have hB : N.B ≠ 0 := fun e ↦ by simpa [e] using N.B0
  have hQ : N.Q = 0 := by
    rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, N.Q0, C_0]
  set ν := N.B.natDegree - N.A.natDegree with hνdef
  have hν0 : 0 < ν := Nat.sub_pos_of_lt hν
  have hlA : (N.A.leadingCoeff : ℂ) ≠ 0 := by simpa using hA
  have hlB : (N.B.leadingCoeff : ℂ) ≠ 0 := by simpa using hB
  set c : ℝ := N.A.leadingCoeff / N.B.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hA) (leadingCoeff_ne_zero.2 hB)
  set h : ℂ → ℂ := fun u ↦ (aeval u N.A.reverse / N.A.leadingCoeff) / (aeval u N.B.reverse / N.B.leadingCoeff)
    with hh
  have hh0 : h 0 = 1 := by simp only [hh, aeval_zero_reverse, div_self hlA, div_self hlB, div_one]
  have hhan : AnalyticAt ℂ h 0 := by
    have han (p : ℝ[X]) : AnalyticAt ℂ (fun z : ℂ ↦ aeval z p) 0 := p.differentiable_aeval.analyticAt 0
    refine ((han _).div analyticAt_const hlA).div ((han _).div analyticAt_const hlB) ?_
    simp only [aeval_zero_reverse, div_self hlB]
    exact one_ne_zero
  have hhconj : ∀ u, h (conj u) = conj (h u) := fun u ↦ by
    simp only [hh, NetData.conj_aeval, map_div₀, conj_ofReal]
  have hhreal : ∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0 := .of_forall fun x ↦ by
    have := hhconj x
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.1 this.symm
  obtain ⟨ρ, hρ, w, hok, hle, hsign, hcover⟩ := exists_sectors hν0 hhan hh0 hhreal
  have hΦ : ∀ z : ℂ, z ≠ 0 → N.Φ z = c * (z⁻¹ ^ ν * h z⁻¹) := fun z hz ↦ by
    have hdeg : N.B.natDegree = N.A.natDegree + ν := by lia
    rw [NetData.Φ, hQ, map_zero, neg_zero, Complex.exp_zero, mul_one, aeval_eq_pow_mul_reverse N.A hz,
      aeval_eq_pow_mul_reverse N.B hz, hdeg, pow_add]
    simp only [hh, hc, ofReal_div, inv_pow]
    field_simp
  -- `Φ` at `z` is read off at the point `v` of the same angle and the inverse radius.
  set v : ℂ → ℂ := fun z ↦ conj z⁻¹ with hv
  have hvz : ∀ z : ℂ, z ≠ 0 → ‖v z‖ = ‖z‖⁻¹ ∧ (v z).arg = z.arg ∧ (0 < z.im → 0 < (v z).im) := fun z hz ↦ by
    have e : v z = ((normSq z)⁻¹ : ℝ) * z := by
      simp only [hv, Complex.inv_def, map_mul, conj_conj, conj_ofReal, mul_comm]
    have hpos : 0 < (normSq z)⁻¹ := inv_pos.2 (normSq_pos.2 hz)
    refine ⟨by simp [hv], by rw [e, arg_real_mul _ hpos], fun him ↦ ?_⟩
    rw [e, im_ofReal_mul]
    exact mul_pos hpos him
  have him : ∀ z : ℂ, z ≠ 0 → (N.Φ z).im = -c * (v z ^ ν * h (v z)).im := fun z hz ↦ by
    have : N.Φ z = c * conj (v z ^ ν * h (v z)) := by
      rw [hΦ z hz, map_mul, map_pow, ← hhconj]
      simp only [hv, conj_conj]
    rw [this, im_ofReal_mul, conj_im, mul_neg, neg_mul]
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    (eventually_aeval_ne_zero (mul_ne_zero hA hB))
  set R₀ := max R 1 with hR₀
  set R₂ := max R₀ ρ⁻¹ with hR₂
  have hR₀pos : 0 < R₀ := one_pos.trans_le (le_max_right _ _)
  have hinv : MapsTo (fun r : ℝ ↦ r⁻¹) (Ioi R₂) (Ioo 0 ρ) := fun r hr ↦ by
    have hr0 : 0 < r := hR₀pos.trans ((le_max_left _ _).trans_lt hr)
    exact ⟨inv_pos.2 hr0, inv_lt_of_inv_lt₀ hρ ((le_max_right _ _).trans_lt hr)⟩
  have hok' (i : Fin ν) : TubeOK (Ioi R₂) (fun r ↦ w i r⁻¹) (fun r ↦ w (i + 1) r⁻¹) :=
    (hok i i.2).comp (continuousOn_inv₀.mono fun r hr ↦ (hR₀pos.trans ((le_max_left _ _).trans_lt hr)).ne') hinv
  have hz0 : ∀ z : ℂ, R₂ < ‖z‖ → z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 (hR₀pos.trans ((le_max_left _ _).trans_lt hz))
  have hmem (i : Fin ν) (z : ℂ) (hz : R₂ < ‖z‖) :
      z ∈ tube (Ioi R₂) (fun r ↦ w i r⁻¹) (fun r ↦ w (i + 1) r⁻¹) ↔ v z ∈ tube (Ioo 0 ρ) (w i) (w (i + 1)) := by
    obtain ⟨h1, h2, -⟩ := hvz z (hz0 z hz)
    simp only [tube, mem_ofPred_eq, h1, h2]
    exact ⟨fun H ↦ ⟨hinv hz, H.2⟩, fun H ↦ ⟨hz, H.2⟩⟩
  have htend : Tendsto N.Φ (cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℂ ↦ (c : ℂ) * (u ^ ν * h u)) (𝓝 0) (𝓝 0) := by
      have := (((continuousAt_id.pow ν).mul hhan.continuousAt).const_mul (c : ℂ)).tendsto
      simpa [zero_pow hν0.ne'] using this
    refine (h1.comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (hΦ z hz).symm
  refine ⟨{
    R₀ := R₀
    R₂ := R₂
    R₀_pos := hR₀pos
    R₀_le := le_max_left _ _
    bound := fun z hz ↦ lt_of_not_ge fun hge ↦ hR (x := z) ((le_max_left _ _).trans hge) (by
      rw [map_mul, mul_eq_zero]; exact hz)
    ι := Fin ν
    lo := fun i r ↦ w i r⁻¹
    hi := fun i r ↦ w (i + 1) r⁻¹
    index := fun _ ↦ 0
    ok := hok'
    disjoint := fun i j hij ↦ disjoint_left.2 fun z hzi hzj ↦ ?_
    free := fun i z hz ↦ ⟨im_pos_of_mem_tube (hok' i) hz, ?_⟩
    cover := fun Ω hΩ _ z hz hzR ↦ ?_
    index_le := fun _ ↦ zero_le
    tendsto_zero := fun _ _ ↦ htend.mono_left inf_le_left
    tendsto_top := fun _ hσ ↦ (hσ (.inl hd)).elim
    index_mono := fun _ _ _ ↦ le_rfl }⟩
  · have hr : ‖z‖⁻¹ ∈ Ioo 0 ρ := hinv hzi.1
    have key : ∀ a b : Fin ν, a < b → w (a + 1) ‖z‖⁻¹ ≤ w b ‖z‖⁻¹ := fun a b hab ↦
      hle _ _ hab b.2.le _ hr
    rcases hij.lt_or_gt with h | h
    · exact lt_irrefl _ ((hzi.2.2.trans_le (key i j h)).trans hzj.2.1)
    · exact lt_irrefl _ ((hzj.2.2.trans_le (key j i h)).trans hzi.2.1)
  · have hzR : R₂ < ‖z‖ := hz.1
    rw [him z (hz0 z hzR)]
    exact mul_ne_zero (neg_ne_zero.2 hc0)
      (right_ne_zero_of_mul (hsign i i.2 _ ((hmem i z hzR).1 hz)).ne')
  · have hzf := hΩ.subset hz
    obtain ⟨h1, -, h3⟩ := hvz z (hz0 z hzR)
    obtain ⟨i, hi, hvi⟩ := hcover (v z) (h1 ▸ (hinv hzR).2) (h3 hzf.1)
      (right_ne_zero_of_mul (him z (hz0 z hzR) ▸ hzf.2))
    exact ⟨⟨i, hi⟩, (hmem ⟨i, hi⟩ z hzR).2 hvi⟩

/-! ## Lemma 4 -/

namespace NetData

variable (N : NetData)

/-- `z Φ'(z) / Φ(z)`. -/
private noncomputable def zlog (z : ℂ) : ℂ :=
  z * (aeval z N.A.derivative / aeval z N.A - aeval z N.Q.derivative - aeval z N.B.derivative / aeval z N.B)

/-- The change of `Im log Φ` along the arc of radius `max r R` from angle `0` to `θ`. The radius is clamped at `R` so
that the function is continuous on the whole plane. -/
private noncomputable def arcArg (R r θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, (N.zlog (polar (max r R) t)).re

variable {N}

private lemma hasDerivAt_Φ_polar {r θ : ℝ} (hA : aeval (polar r θ) N.A ≠ 0) (hB : aeval (polar r θ) N.B ≠ 0) :
    HasDerivAt (fun t ↦ N.Φ (polar r t)) (N.Φ (polar r θ) * (N.zlog (polar r θ) * I)) θ := by
  set z := polar r θ with hz
  have hΦ : HasDerivAt N.Φ (N.Φ z * (aeval z N.A.derivative / aeval z N.A - aeval z N.Q.derivative
      - aeval z N.B.derivative / aeval z N.B)) z := by
    refine (((N.A.hasDerivAt_aeval z).mul (N.Q.hasDerivAt_aeval z).neg.cexp).div
      (N.B.hasDerivAt_aeval z) hB).congr_deriv ?_
    simp only [Φ, Pi.mul_apply, Pi.neg_apply]
    field_simp
    ring
  refine (hΦ.comp θ (hz ▸ hasDerivAt_polar r θ)).congr_deriv ?_
  rw [zlog]; ring

variable {R : ℝ}

/-- No zero and no pole of `Φ` outside the open disc of radius `R`. -/
private def Outside (N : NetData) (R : ℝ) : Prop := ∀ z : ℂ, R ≤ ‖z‖ → aeval z N.A ≠ 0 ∧ aeval z N.B ≠ 0

private lemma continuous_zlog_polar (hR : N.Outside R) (hR0 : 0 ≤ R) :
    Continuous fun p : ℝ × ℝ ↦ N.zlog (polar (max p.1 R) p.2) := by
  have hp : Continuous fun p : ℝ × ℝ ↦ polar (max p.1 R) p.2 :=
    continuous_polar.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
  have hne (p : ℝ × ℝ) := hR (polar (max p.1 R) p.2)
    (by rw [norm_polar (hR0.trans (le_max_right _ _))]; exact le_max_right _ _)
  have hev (q : ℝ[X]) : Continuous fun p : ℝ × ℝ ↦ aeval (polar (max p.1 R) p.2) q := q.continuous_aeval.comp hp
  exact hp.mul ((((hev _).div (hev _) fun p ↦ (hne p).1).sub (hev _)).sub
    ((hev _).div (hev _) fun p ↦ (hne p).2))

private lemma continuous_arcArg (hR : N.Outside R) (hR0 : 0 ≤ R) : Continuous fun p : ℝ × ℝ ↦ N.arcArg R p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (f := fun (p : ℝ × ℝ) t ↦ (N.zlog (polar (max p.1 R) t)).re) (s := Prod.snd)
    (continuous_re.comp ((continuous_zlog_polar hR hR0).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))) continuous_snd

private lemma hasDerivAt_arcArg (hR : N.Outside R) (hR0 : 0 ≤ R) {r : ℝ} (hr : R ≤ r) (θ : ℝ) :
    HasDerivAt (N.arcArg R r) (N.zlog (polar r θ)).re θ := by
  have hc : Continuous fun t ↦ (N.zlog (polar (max r R) t)).re :=
    continuous_re.comp ((continuous_zlog_polar hR hR0).comp (continuous_const.prodMk continuous_id))
  exact (hc.integral_hasStrictDerivAt 0 θ).hasDerivAt.congr_deriv (by rw [max_eq_left hr])

/-- `arcArg` is the argument of `Φ`, up to the sign of `Φ` on the positive real axis. -/
private lemma exists_im_Φ_polar (hR : N.Outside R) (hR0 : 0 ≤ R) {r : ℝ} (hr : R ≤ r) (θ : ℝ) :
    ∃ c ≠ (0 : ℝ), (N.Φ (polar r θ)).im = c * Real.sin (N.arcArg R r θ) := by
  have hc : Continuous fun t ↦ N.zlog (polar r t) := by
    have := (continuous_zlog_polar hR hR0).comp (continuous_const (y := r) |>.prodMk continuous_id)
    simpa only [Function.comp_def, id, max_eq_left hr] using this
  have hne (t : ℝ) := hR (polar r t) (by rwa [norm_polar (hR0.trans hr)])
  set G : ℝ → ℂ := fun θ ↦ ∫ t in (0 : ℝ)..θ, N.zlog (polar r t) with hG
  have hG' (t : ℝ) : HasDerivAt G (N.zlog (polar r t)) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set H : ℝ → ℂ := fun t ↦ N.Φ (polar r t) * exp (-(G t * I)) with hH
  have hH' (t : ℝ) : HasDerivAt H 0 t := by
    refine ((hasDerivAt_Φ_polar (hne t).1 (hne t).2).mul ((hG' t).mul_const I).neg.cexp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hconst : H θ = H 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hH' t).differentiableAt) (fun t ↦ (hH' t).deriv) θ 0
  have hΦ : N.Φ (polar r θ) = N.Φ r * exp (G θ * I) := by
    simp only [hH, hG, intervalIntegral.integral_same, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      polar_zero] at hconst
    rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : (G θ).re = N.arcArg R r θ := by
    have := reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 θ)
    simpa only [arcArg, max_eq_left hr, reCLM_apply] using this.symm
  have hΦr : (N.Φ r).re ≠ 0 := fun e ↦ by
    have h0 : N.Φ r = 0 := Complex.ext e (N.Φ_ofReal_im r)
    have := hne 0
    rw [polar_zero] at this
    exact div_ne_zero (mul_ne_zero this.1 (Complex.exp_ne_zero _)) this.2 h0
  refine ⟨(N.Φ r).re * Real.exp (-(G θ).im), mul_ne_zero hΦr (Real.exp_ne_zero _), ?_⟩
  rw [hΦ, mul_im, N.Φ_ofReal_im, zero_mul, add_zero, exp_im, mul_I_re, mul_I_im, hre, mul_assoc]

/-- On the negative real axis `arcArg` is a constant multiple of `π`. -/
private lemma arcArg_pi (hR : N.Outside R) (hR0 : 0 ≤ R) :
    (∀ r s, N.arcArg R r π = N.arcArg R s π) ∧ ∀ r, Real.sin (N.arcArg R r π) = 0 := by
  have hsin (r : ℝ) : Real.sin (N.arcArg R r π) = 0 := by
    have hmax : N.arcArg R r π = N.arcArg R (max r R) π := by simp only [arcArg, max_assoc, max_self]
    obtain ⟨c, hc, h⟩ := exists_im_Φ_polar hR hR0 (le_max_right r R) π
    rw [polar_pi, N.Φ_ofReal_im] at h
    rw [hmax]
    exact (mul_eq_zero.1 h.symm).resolve_left hc
  refine ⟨fun r s ↦ ?_, hsin⟩
  have hc : Continuous fun r ↦ N.arcArg R r π :=
    (continuous_arcArg hR hR0).comp (continuous_id.prodMk continuous_const)
  have key : ∀ r s, ¬ N.arcArg R r π < N.arcArg R s π := fun r s hlt ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (hsin r)
    obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 (hsin s)
    have hkl : k < l := by exact_mod_cast lt_of_mul_lt_mul_right (hk ▸ hl ▸ hlt) Real.pi_pos.le
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    have hmid : (k + 1 / 2) * π ∈ uIcc (N.arcArg R r π) (N.arcArg R s π) := by
      rw [← hk, ← hl]
      refine Icc_subset_uIcc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc.continuousOn hmid
    refine sin_ne_zero_of_mem_Ioo (m := k) (x := (k + 1 / 2) * π) ?_ (ht ▸ hsin t)
    constructor <;> nlinarith [Real.pi_pos]
  exact le_antisymm (not_lt.1 (key s r)) (not_lt.1 (key r s))

end NetData

/-- `θ` lies in the window of the direction `kπ/d`. -/
private lemma mem_window {d k : ℕ} (hd : 0 < d) {θ : ℝ} :
    θ ∈ Icc (max 0 ((k * π - π / 3) / d)) (min π ((k * π + π / 3) / d)) ↔
      θ ∈ Icc 0 π ∧ |d * θ - k * π| ≤ π / 3 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mem_Icc, max_le_iff, le_min_iff, mem_Icc, abs_le, div_le_iff₀ hd', le_div_iff₀ hd', mul_comm θ]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

private lemma half_le_cos {x : ℝ} (hx : |x| ≤ π / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx

private lemma half_le_sin_pi_div_three : 1 / 2 ≤ Real.sin (π / 3) := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

/-- Away from all the windows the sine of `dθ` is large. -/
private lemma half_le_abs_sin {x : ℝ} {k : ℤ} (h1 : π / 3 < |x - k * π|) (h2 : |x - k * π| ≤ π / 2) :
    1 / 2 ≤ |Real.sin x| := by
  have hs : |Real.sin x| = |Real.sin (x - k * π)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have h3 : |Real.sin (x - k * π)| = Real.sin |x - k * π| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (h2.trans (by linarith [Real.pi_pos]))
  rw [hs, h3, ← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 (by linarith [Real.pi_pos])

/-- (2.3): `Re (z Φ' / Φ) = -d q_d r^d cos dθ + O(r^(d-1))` outside a disc without zeros and poles. -/
private lemma NetData.exists_zlog_estimate (N : NetData) (hd : 0 < N.d) :
    ∃ R₀ C₀ : ℝ, 1 ≤ R₀ ∧ 0 ≤ C₀ ∧ N.Outside R₀ ∧ ∀ r, R₀ ≤ r → ∀ t : ℝ,
      |(N.zlog (polar r t)).re + N.d * N.Q.leadingCoeff * r ^ N.d * Real.cos (N.d * t)| ≤ C₀ * r ^ (N.d - 1) := by
  have hA : N.A ≠ 0 := fun e ↦ by simpa [e] using N.A0
  have hB : N.B ≠ 0 := fun e ↦ by simpa [e] using N.B0
  set d := N.d with hddef
  set q := N.Q.leadingCoeff with hqdef
  have hQ' : (X * N.Q.derivative - C (d * q) * X ^ d).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul_X_pow]
    split_ifs with h
    · have : N.Q.coeff (m + 1) = q := by rw [h]; rfl
      rw [this, ← h]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show N.Q.natDegree < m + 1 by change d < m + 1; lia), zero_mul,
        sub_zero]
  obtain ⟨CA, hCA, hCAev⟩ := exists_norm_mul_derivative_div_le hA
  obtain ⟨CB, hCB, hCBev⟩ := exists_norm_mul_derivative_div_le hB
  obtain ⟨CQ, hCQ, hCQle⟩ := exists_norm_aeval_le hQ'
  have hzlog : ∀ᶠ z : ℂ in cobounded ℂ, ‖N.zlog z + d * q * z ^ d‖ ≤ (CA + CQ + CB) * ‖z‖ ^ (d - 1) := by
    filter_upwards [hCAev, hCBev, eventually_cobounded_le_norm (1 : ℝ)] with z h1 h2 h3
    have e : N.zlog z + d * q * z ^ d = z * aeval z N.A.derivative / aeval z N.A
        - aeval z (X * N.Q.derivative - C (d * q) * X ^ d) - z * aeval z N.B.derivative / aeval z N.B := by
      simp only [NetData.zlog, map_sub, map_mul, aeval_X, aeval_C, map_pow, Complex.coe_algebraMap, ofReal_natCast]
      ring
    have hpow : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ h3
    rw [e, add_mul, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ (hCQle z h3))) ?_)
    exacts [h1.trans (le_mul_of_one_le_right hCA hpow), h2.trans (le_mul_of_one_le_right hCB hpow)]
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    ((eventually_aeval_ne_zero (mul_ne_zero hA hB)).and hzlog)
  have hR₀1 : 1 ≤ max R 1 := le_max_right _ _
  refine ⟨max R 1, CA + CQ + CB, hR₀1, by positivity, fun z hz ↦ ?_, fun r hr t ↦ ?_⟩
  · have := (hR (x := z) ((le_max_left _ _).trans hz)).1
    rw [map_mul] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have hr0 : 0 ≤ r := zero_le_one.trans (hR₀1.trans hr)
  have h := (hR (x := polar r t) ((le_max_left R 1).trans (hr.trans_eq (norm_polar hr0 t).symm))).2
  rw [norm_polar hr0] at h
  have e : (N.zlog (polar r t) + d * q * polar r t ^ d).re
      = (N.zlog (polar r t)).re + d * q * r ^ d * Real.cos (d * t) := by
    have : (d : ℂ) * q * polar r t ^ d = ((d * q * r ^ d : ℝ) : ℂ) * exp ((d * t : ℝ) * I) := by
      rw [polar, mul_pow, ← exp_nat_mul]; push_cast; ring_nf
    rw [add_re, this, re_ofReal_mul, exp_ofReal_mul_I_re]
  exact e ▸ (abs_re_le_norm _).trans h

/-- (2.4), by integrating (2.3) along the arc: `ψ = -q_d r^d sin dθ + O(π r^(d-1))`. -/
private lemma NetData.abs_arcArg_add_le {N : NetData} {R₀ C₀ r θ : ℝ} (hout : N.Outside R₀) (hR₀ : 0 ≤ R₀)
    (hC₀ : 0 ≤ C₀)
    (h23 : ∀ r, R₀ ≤ r → ∀ t : ℝ,
      |(N.zlog (polar r t)).re + N.d * N.Q.leadingCoeff * r ^ N.d * Real.cos (N.d * t)| ≤ C₀ * r ^ (N.d - 1))
    (hr : R₀ ≤ r) (hθ : θ ∈ Icc 0 π) :
    |N.arcArg R₀ r θ + N.Q.leadingCoeff * r ^ N.d * Real.sin (N.d * θ)| ≤ π * (C₀ * r ^ (N.d - 1)) := by
  set d := N.d with hd
  set q := N.Q.leadingCoeff with hq
  have hsin (t : ℝ) : HasDerivAt (fun t ↦ q * r ^ d * Real.sin (d * t)) (d * q * r ^ d * Real.cos (d * t)) t := by
    refine (((hasDerivAt_id t).const_mul (d : ℝ)).sin.const_mul (q * r ^ d)).congr_deriv ?_
    simp only [id_eq]; ring
  have hder (t : ℝ) := (NetData.hasDerivAt_arcArg hout hR₀ hr t).add (hsin t)
  have hcont : Continuous fun t ↦ (N.zlog (polar r t)).re + d * q * r ^ d * Real.cos (d * t) := by
    have := (NetData.continuous_zlog_polar hout hR₀).comp (continuous_const (y := r) |>.prodMk continuous_id)
    simp only [Function.comp_def, id, max_eq_left hr] at this
    exact (continuous_re.comp this).add (by fun_prop)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ) (fun t _ ↦ hder t)
    (hcont.intervalIntegrable _ _)
  have h0 : N.arcArg R₀ r 0 = 0 := intervalIntegral.integral_same
  simp only [Pi.add_apply, h0, mul_zero, Real.sin_zero, add_zero, sub_zero] at hint
  rw [← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₀ * r ^ (d - 1))
    (f := fun t ↦ (N.zlog (polar r t)).re + d * q * r ^ d * Real.cos (d * t)) fun t _ ↦ h23 r hr t).trans ?_
  rw [sub_zero, abs_of_nonneg hθ.1, mul_comm]
  exact mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg hC₀ (pow_nonneg (hR₀.trans hr) _))

/-- Step 1 of Lemma 4. If `|ψ| ≤ Bd` on the arc of radius `R₁`, then `|ψ| < Bd + π` outside that arc on every region
that comes inside it. -/
private lemma NetData.IsRegion.abs_arcArg_lt {N : NetData} {Ω : Set ℂ} (hΩ : N.IsRegion Ω) {R₀ R₁ Bd : ℝ}
    (hout : N.Outside R₀) (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R₁) (hBd : ∀ θ ∈ Icc 0 π, |N.arcArg R₀ R₁ θ| ≤ Bd)
    (hmeet : ∃ w ∈ Ω, ‖w‖ ≤ R₁) {z : ℂ} (hz : z ∈ Ω) (hzR : R₁ < ‖z‖) : |N.arcArg R₀ ‖z‖ z.arg| < Bd + π := by
  have hsin : ∀ w ∈ Ω, R₀ ≤ ‖w‖ → Real.sin (N.arcArg R₀ ‖w‖ w.arg) ≠ 0 := fun w hw hwR ↦ by
    obtain ⟨c, -, h⟩ := NetData.exists_im_Φ_polar hout hR₀ hwR w.arg
    rw [polar_norm_arg] at h
    exact right_ne_zero_of_mul (h ▸ (hΩ.subset hw).2)
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨m, hm⟩ := exists_int_mem_Ioo_of_sin_ne_zero (hsin z hz (hR.trans hzR.le))
  set g : ℂ → ℝ := fun w ↦ N.arcArg R₀ ‖w‖ w.arg with hg
  have hgc : ∀ w ∈ Ω, ContinuousAt g w := fun w hw ↦ by
    have harg : ContinuousAt arg w := continuousAt_arg (.inr (hΩ.subset hw).1.ne')
    exact (NetData.continuous_arcArg hout hR₀).continuousAt.comp (f := fun w : ℂ ↦ (‖w‖, w.arg))
      (continuous_norm.continuousAt.prodMk harg)
  -- An interval of values that misses `[-Bd, Bd]`.
  have hfar : ∀ x ∈ Icc (m * π) ((m + 1) * π), Bd < |x| := by
    rintro x ⟨hx1, hx2⟩
    rcases le_abs.1 hcon with h | h
    · exact lt_of_lt_of_le (by linarith [hm.2]) (le_abs_self x)
    · exact lt_of_lt_of_le (by linarith [hm.1]) (neg_le_abs x)
  -- The points of `Ω` outside the disc with a value in that interval are clopen in `Ω`.
  set U : Set ℂ := {w | R₁ < ‖w‖ ∧ g w ∈ Ioo (m * π) ((m + 1) * π)} with hU
  have hUopen : IsOpen (Ω ∩ U) := by
    refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
    exact inter_mem (hΩ.isOpen.mem_nhds hw.1)
      (inter_mem (continuous_norm.continuousAt.eventually_const_lt hw.2.1)
        ((hgc w hw.1).eventually_mem (isOpen_Ioo.mem_nhds hw.2.2)))
  have hclosed : closure (Ω ∩ U) ∩ Ω ⊆ Ω ∩ U := by
    rintro w ⟨hwc, hwΩ⟩
    have : (𝓝[Ω ∩ U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwc
    have hnormw : R₁ ≤ ‖w‖ :=
      ge_of_tendsto (continuous_norm.continuousWithinAt (s := Ω ∩ U))
        (eventually_mem_nhdsWithin.mono fun u hu ↦ hu.2.1.le)
    have hgw : g w ∈ Icc (m * π) ((m + 1) * π) :=
      isClosed_Icc.mem_of_tendsto ((hgc w hwΩ).continuousWithinAt (s := Ω ∩ U))
        (eventually_mem_nhdsWithin.mono fun u hu ↦ Ioo_subset_Icc_self hu.2.2)
    have hsinw : Real.sin (g w) ≠ 0 := hsin w hwΩ (hR.trans hnormw)
    refine ⟨hwΩ, hnormw.lt_of_ne fun e ↦ ?_, hgw.1.lt_of_ne fun e ↦ hsinw ?_, hgw.2.lt_of_ne fun e ↦ hsinw ?_⟩
    · have h := hBd _ ⟨arg_nonneg_iff.2 (hΩ.subset hwΩ).1.le, arg_le_pi w⟩
      rw [show N.arcArg R₀ R₁ w.arg = g w by simp only [hg, ← e]] at h
      exact (hfar _ hgw).not_ge h
    · rw [← e, Real.sin_int_mul_pi]
    · rw [e, show ((m : ℝ) + 1) * π = ((m + 1 : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
  have hsub := hΩ.isPreconnected.subset_of_closure_inter_subset hUopen ⟨z, hz, hz, hzR, hm⟩ hclosed
  obtain ⟨w, hw, hwR⟩ := hmeet
  exact hwR.not_gt (hsub hw).2.1

/-- In the window of `kπ/d` the real part of `Q` grows with the sign of `q_d (-1)^k`. -/
private lemma NetData.eventually_re_aeval_Q (N : NetData) (hd : 0 < N.d) :
    ∀ᶠ z : ℂ in cobounded ℂ, ∀ k : ℕ, |N.d * z.arg - k * π| ≤ π / 3 →
      (0 < N.Q.leadingCoeff * (-1) ^ k → |N.Q.leadingCoeff| / 4 * ‖z‖ ≤ (aeval z N.Q).re) ∧
      (¬0 < N.Q.leadingCoeff * (-1) ^ k → (aeval z N.Q).re ≤ -(|N.Q.leadingCoeff| / 4) * ‖z‖) := by
  have hQ : N.Q ≠ 0 := fun e ↦ hd.ne' (by rw [NetData.d, e, natDegree_zero])
  set d := N.d with hddef
  set q := N.Q.leadingCoeff with hqdef
  have hq : q ≠ 0 := leadingCoeff_ne_zero.2 hQ
  have hq' : 0 < |q| := abs_pos.2 hq
  obtain ⟨CE, -, hCE⟩ := exists_norm_aeval_le (p := N.Q.eraseLead) (n := d - 1) (eraseLead_natDegree_le _)
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ), eventually_cobounded_le_norm (4 * CE / |q|)]
    with z hz1 hzC k hk
  set r := ‖z‖ with hr
  have hcos := half_le_cos hk
  rw [Real.cos_sub_nat_mul_pi] at hcos
  have hQz : aeval z N.Q = aeval z N.Q.eraseLead + (q : ℂ) * z ^ d := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow N.Q]
    rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Complex.coe_algebraMap]
    rfl
  have hlead : ((q : ℂ) * z ^ d).re = q * r ^ d * Real.cos (d * z.arg) := by
    have : (q : ℂ) * z ^ d = ((q * r ^ d : ℝ) : ℂ) * exp ((d * z.arg : ℝ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← exp_nat_mul]
      rw [← hr]; push_cast; ring_nf
    rw [this, re_ofReal_mul, exp_ofReal_mul_I_re]
  have herase : |(aeval z N.Q.eraseLead).re| ≤ |q| * r ^ d / 4 := by
    refine (abs_re_le_norm _).trans ((hCE z hz1).trans ?_)
    have h1 : 4 * CE ≤ r * |q| := (div_le_iff₀ hq').1 hzC
    have h2 : (0 : ℝ) ≤ r ^ (d - 1) := pow_nonneg (norm_nonneg _) _
    rw [← hr, show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hd]]
    linarith only [mul_le_mul_of_nonneg_right h1 h2]
  have hrd : |q| * r ≤ |q| * r ^ d := mul_le_mul_of_nonneg_left (le_self_pow₀ hz1 hd.ne') hq'.le
  have hmain : |q| * r ^ d * (1 / 2) ≤ |q| * r ^ d * ((-1) ^ k * Real.cos (d * z.arg)) :=
    mul_le_mul_of_nonneg_left hcos (mul_nonneg hq'.le (pow_nonneg (norm_nonneg _) _))
  have h1 := abs_le.1 herase
  have hunit : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have habs : |q * (-1) ^ k| = |q| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hsplit : q * r ^ d * Real.cos (d * z.arg)
      = (q * (-1) ^ k) * (r ^ d * ((-1) ^ k * Real.cos (d * z.arg))) := by
    linear_combination (-(q * r ^ d * Real.cos (d * z.arg))) * hunit
  rw [hQz, add_re, hlead, hsplit]
  constructor
  · intro hpos
    rw [abs_of_pos hpos] at habs
    rw [habs]
    linarith only [h1.1, hmain, hrd]
  · intro hneg
    have hne : q * (-1) ^ k ≠ 0 := mul_ne_zero hq (pow_ne_zero _ (by norm_num))
    rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hneg) hne)] at habs
    rw [show q * (-1) ^ k = -|q| by linarith only [habs], neg_mul]
    linarith only [h1.2, hmain, hrd]

private lemma NetData.norm_Φ (N : NetData) (z : ℂ) :
    ‖N.Φ z‖ = ‖aeval z N.A‖ * Real.exp (-(aeval z N.Q).re) / ‖aeval z N.B‖ := by
  rw [NetData.Φ, norm_div, norm_mul, Complex.norm_exp, neg_re]

/-- `Φ → 0` where `Re Q` grows. -/
private lemma NetData.tendsto_Φ_zero (N : NetData) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ z in l, c * ‖z‖ ≤ (aeval z N.Q).re) : Tendsto N.Φ l (𝓝 0) := by
  have hB : N.B ≠ 0 := fun e ↦ by simpa [e] using N.B0
  obtain ⟨U, hU, hUle⟩ := exists_norm_aeval_le (p := N.A) le_rfl
  obtain ⟨m, hm, hmev⟩ := exists_le_norm_aeval hB
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop := tendsto_norm_cobounded_atTop.mono_left hl
  refine squeeze_zero_norm' (a := fun z : ℂ ↦ U / m * (‖z‖ ^ (N.A.natDegree : ℝ) * Real.exp (-c * ‖z‖))) ?_ ?_
  · filter_upwards [h, (eventually_cobounded_le_norm (1 : ℝ)).filter_mono hl, hmev.filter_mono hl]
      with z hz hz1 hzB
    have hBz : m ≤ ‖aeval z N.B‖ := (le_mul_of_one_le_right hm.le (one_le_pow₀ hz1)).trans hzB
    have hexp : -(aeval z N.Q).re ≤ -c * ‖z‖ := by linarith only [hz]
    rw [N.norm_Φ, Real.rpow_natCast]
    calc ‖aeval z N.A‖ * Real.exp (-(aeval z N.Q).re) / ‖aeval z N.B‖
        ≤ U * ‖z‖ ^ N.A.natDegree * Real.exp (-c * ‖z‖) / m := by
          gcongr
          exact hUle z hz1
      _ = _ := by ring
  · simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N.A.natDegree : ℝ) c hc).comp hnorm).const_mul
      (U / m)

/-- `Φ → ∞` where `-Re Q` grows. -/
private lemma NetData.tendsto_norm_Φ_atTop (N : NetData) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ z in l, (aeval z N.Q).re ≤ -c * ‖z‖) : Tendsto (fun z ↦ ‖N.Φ z‖) l atTop := by
  have hA : N.A ≠ 0 := fun e ↦ by simpa [e] using N.A0
  have hB : N.B ≠ 0 := fun e ↦ by simpa [e] using N.B0
  obtain ⟨U, hU, hUle⟩ := exists_norm_aeval_le (p := N.B) le_rfl
  obtain ⟨m, hm, hmev⟩ := exists_le_norm_aeval hA
  obtain ⟨m', hm', hm'ev⟩ := exists_le_norm_aeval hB
  have hUpos : 0 < U := by
    refine hU.lt_of_ne fun e ↦ ?_
    obtain ⟨z, h1, h2⟩ := ((eventually_cobounded_le_norm (1 : ℝ)).and (eventually_aeval_ne_zero hB)).exists
    have := hUle z h1
    rw [← e, zero_mul, norm_le_zero_iff] at this
    exact h2 this
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop := tendsto_norm_cobounded_atTop.mono_left hl
  refine tendsto_atTop_mono' _ ?_
    (((tendsto_exp_mul_div_rpow_atTop (N.B.natDegree : ℝ) c hc).comp hnorm).const_mul_atTop (div_pos hm hUpos))
  filter_upwards [h, (eventually_cobounded_le_norm (1 : ℝ)).filter_mono hl, hmev.filter_mono hl,
    hm'ev.filter_mono hl] with z hz hz1 hzA hzB
  have hAz : m ≤ ‖aeval z N.A‖ := (le_mul_of_one_le_right hm.le (one_le_pow₀ hz1)).trans hzA
  have hBz : 0 < ‖aeval z N.B‖ := (mul_pos hm' (pow_pos (one_pos.trans_le hz1) _)).trans_le hzB
  have hexp : c * ‖z‖ ≤ -(aeval z N.Q).re := by linarith only [hz]
  simp only [Function.comp_apply]
  rw [N.norm_Φ, Real.rpow_natCast]
  calc m / U * (Real.exp (c * ‖z‖) / ‖z‖ ^ N.B.natDegree)
      = m * Real.exp (c * ‖z‖) / (U * ‖z‖ ^ N.B.natDegree) := by ring
    _ ≤ ‖aeval z N.A‖ * Real.exp (-(aeval z N.Q).re) / ‖aeval z N.B‖ := by
      gcongr
      exact hUle z hz1

/-- Every point of `[0, π]` outside the windows has `|sin dθ| ≥ 1/2`. -/
private lemma exists_window_or_half_le_abs_sin (d : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    (∃ k ≤ d, |d * θ - k * π| ≤ π / 3) ∨ 1 / 2 ≤ |Real.sin (d * θ)| := by
  set x := d * θ with hx
  set j : ℤ := round (x / π) with hj
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hθ.1
  have hxd : x ≤ d * π := mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg _)
  have hround : |x - j * π| ≤ π / 2 := by
    have e : x - j * π = (x / π - j) * π := by field_simp
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    calc |x / π - j| * π ≤ 1 / 2 * π := mul_le_mul_of_nonneg_right (abs_sub_round _) Real.pi_pos.le
      _ = π / 2 := by ring
  by_cases hnear : |x - j * π| ≤ π / 3
  swap
  · exact .inr (half_le_abs_sin (not_le.1 hnear) hround)
  have hj0 : 0 ≤ j := by
    have h1 := (abs_le.1 hround).2
    have : (-1 : ℝ) < j := lt_of_mul_lt_mul_right (by linarith only [h1, hx0, Real.pi_pos]) Real.pi_pos.le
    have : -1 < j := by exact_mod_cast this
    lia
  have hjd : j ≤ d := by
    have h1 := (abs_le.1 hround).1
    have : (j : ℝ) < d + 1 := lt_of_mul_lt_mul_right (by linarith only [h1, hxd, Real.pi_pos]) Real.pi_pos.le
    have : j < d + 1 := by exact_mod_cast this
    lia
  have hjnat : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
  exact .inl ⟨j.toNat, by lia, by rwa [hjnat]⟩

/-- **Lemma 4**: ends for `deg Q ≥ 1`. The end `(k, m)` is the set of angles in the window of `kπ/d` where `s k * ψ`
lies in `(mπ, (m+1)π)`, with `s k = ±1` chosen so that `s k * ψ` increases there. -/
theorem exists_endSystem_of_d_pos (N : NetData) (hd : 0 < N.d) : Nonempty (EndSystem N) := by
  obtain ⟨R₀, C₀, hR₀1, hC₀, hout, h23⟩ := N.exists_zlog_estimate hd
  have hR₀0 : 0 ≤ R₀ := zero_le_one.trans hR₀1
  have hQ : N.Q ≠ 0 := fun e ↦ hd.ne' (by rw [NetData.d, e, natDegree_zero])
  set d := N.d with hddef
  set q := N.Q.leadingCoeff with hqdef
  have hq : q ≠ 0 := leadingCoeff_ne_zero.2 hQ
  have hq' : 0 < |q| := abs_pos.2 hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := one_pos.trans_le hd'
  -- `R₁` is large enough for the error in (2.4) to be at most a quarter of the main term.
  set R₁ := max R₀ (4 * π * C₀ / |q|) with hR₁
  have hR₀₁ : R₀ ≤ R₁ := le_max_left _ _
  have herr : ∀ r, R₁ ≤ r → π * (C₀ * r ^ (d - 1)) ≤ |q| * r ^ d / 4 := fun r hr ↦ by
    have h1 : 4 * π * C₀ ≤ r * |q| := (div_le_iff₀ hq').1 ((le_max_right _ _).trans hr)
    have h2 : (0 : ℝ) ≤ r ^ (d - 1) := pow_nonneg (hR₀0.trans (hR₀₁.trans hr)) _
    rw [show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hd]]
    linarith only [mul_le_mul_of_nonneg_right h1 h2]
  have h24 : ∀ r, R₁ ≤ r → ∀ θ ∈ Icc 0 π, |N.arcArg R₀ r θ + q * r ^ d * Real.sin (d * θ)| ≤ |q| * r ^ d / 4 :=
    fun r hr θ hθ ↦ (NetData.abs_arcArg_add_le hout hR₀0 hC₀ h23 (hR₀₁.trans hr) hθ).trans (herr r hr)
  -- `Bd` bounds the argument on the arc of radius `R₁`, and `R₂`.
  obtain ⟨Bd, hBd⟩ : ∃ Bd, ∀ θ ∈ Icc 0 π, |N.arcArg R₀ R₁ θ| ≤ Bd :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((NetData.continuous_arcArg hout hR₀0).comp (continuous_const (y := R₁) |>.prodMk continuous_id)).continuousOn
  have hBd0 : 0 ≤ Bd := (abs_nonneg _).trans (hBd 0 ⟨le_rfl, Real.pi_pos.le⟩)
  set R₂ := max R₁ (4 * (Bd + 2 * π) / |q|) with hR₂
  have hR₁₂ : R₁ ≤ R₂ := le_max_left _ _
  have hR₁r : ∀ r, R₂ < r → R₁ ≤ r := fun r hr ↦ hR₁₂.trans hr.le
  have hR₀r : ∀ r, R₂ < r → R₀ ≤ r := fun r hr ↦ hR₀₁.trans (hR₁r r hr)
  have hbig : ∀ r, R₂ < r → Bd + 2 * π ≤ |q| * r ^ d / 4 := fun r hr ↦ by
    have h1 : 4 * (Bd + 2 * π) ≤ r * |q| := (div_le_iff₀ hq').1 ((le_max_right _ _).trans hr.le)
    have h2 : r ≤ r ^ d := le_self_pow₀ (hR₀1.trans (hR₀r r hr)) hd.ne'
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hq'.le]
  -- On the window of `kπ/d` the function `s k * ψ` increases.
  set s : ℕ → ℝ := fun k ↦ -(q * (-1) ^ k) / |q| with hs
  have hs1 (k : ℕ) : |s k| = 1 := by
    simp only [hs, abs_div, abs_neg, abs_mul, abs_pow, abs_one, one_pow, mul_one, abs_abs, div_self hq'.ne']
  have hsq (k : ℕ) : s k * q = -(|q| * (-1) ^ k) := by
    have : s k * q = -(q * q) * (-1) ^ k / |q| := by simp only [hs]; ring
    rw [this, ← abs_mul_abs_self q]
    field_simp
  have hsin_s (k : ℕ) (x : ℝ) : Real.sin (s k * x) = s k * Real.sin x := by
    rcases (abs_eq zero_le_one).1 (hs1 k) with e | e <;> simp [e]
  have hs0 (k : ℕ) : s k ≠ 0 := fun e ↦ by simpa [e] using hs1 k
  set f : ℕ → ℝ → ℝ → ℝ := fun k r θ ↦ s k * N.arcArg R₀ r θ with hf
  set a : ℕ → ℝ := fun k ↦ max 0 ((k * π - π / 3) / d) with ha
  set b : ℕ → ℝ := fun k ↦ min π ((k * π + π / 3) / d) with hb
  have hwin (k : ℕ) (θ : ℝ) : θ ∈ Icc (a k) (b k) ↔ θ ∈ Icc 0 π ∧ |d * θ - k * π| ≤ π / 3 := mem_window hd
  have hfest : ∀ (k : ℕ) r, R₁ ≤ r → ∀ θ ∈ Icc 0 π,
      |f k r θ - |q| * r ^ d * Real.sin (d * θ - k * π)| ≤ |q| * r ^ d / 4 := fun k r hr θ hθ ↦ by
    have e : f k r θ - |q| * r ^ d * Real.sin (d * θ - k * π)
        = s k * (N.arcArg R₀ r θ + q * r ^ d * Real.sin (d * θ)) := by
      rw [Real.sin_sub_nat_mul_pi]
      simp only [hf]
      linear_combination (-(r ^ d * Real.sin (d * θ))) * hsq k
    rw [e, abs_mul, hs1, one_mul]
    exact h24 r hr θ hθ
  have hab (k : ℕ) (hk : k ≤ d) : a k ≤ b k := by
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    have h1 : (k * π - π / 3) / d ≤ π := by
      rw [div_le_iff₀ hd0]
      linarith only [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le, Real.pi_pos]
    have h2 : (k * π - π / 3) / d ≤ (k * π + π / 3) / d := by
      gcongr; linarith only [Real.pi_pos]
    exact max_le (le_min Real.pi_pos.le (by positivity)) (le_min h1 h2)
  have hfd (k : ℕ) (r : ℝ) (hr : R₀ ≤ r) (θ : ℝ) : HasDerivAt (f k r) (s k * (N.zlog (polar r θ)).re) θ :=
    (NetData.hasDerivAt_arcArg hout hR₀0 hr θ).const_mul (s k)
  have hmono : ∀ (k : ℕ) r, R₂ < r → StrictMonoOn (f k r) (Icc (a k) (b k)) := fun k r hr ↦ by
    have hr₀ := hR₀r r hr
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun θ _ ↦ (hfd k r hr₀ θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
    have hθ' := ((hwin k θ).1 (interior_subset hθ)).2
    rw [(hfd k r hr₀ θ).deriv]
    set e := (N.zlog (polar r θ)).re + d * q * r ^ d * Real.cos (d * θ) with he
    have hP : 0 < |q| * r ^ d := mul_pos hq' (pow_pos (one_pos.trans_le (hR₀1.trans hr₀)) _)
    have h1 : |s k * e| ≤ C₀ * r ^ (d - 1) := by rw [abs_mul, hs1, one_mul]; exact h23 r hr₀ θ
    have h2 : C₀ * r ^ (d - 1) < |q| * r ^ d / 2 := by
      have h4 : 0 ≤ C₀ * r ^ (d - 1) := mul_nonneg hC₀ (pow_nonneg (hR₀0.trans hr₀) _)
      have h5 := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith only [Real.pi_gt_three]) h4
      linarith only [h5, herr r (hR₁r r hr), hP]
    have hcos := half_le_cos hθ'
    rw [Real.cos_sub_nat_mul_pi] at hcos
    have e' : s k * (N.zlog (polar r θ)).re = s k * e + d * (|q| * r ^ d * ((-1) ^ k * Real.cos (d * θ))) := by
      rw [he]
      linear_combination (-(d * r ^ d * Real.cos (d * θ))) * hsq k
    have h5 : |q| * r ^ d * (1 / 2) ≤ d * (|q| * r ^ d * ((-1) ^ k * Real.cos (d * θ))) :=
      (mul_le_mul_of_nonneg_left hcos hP.le).trans
        (le_mul_of_one_le_left (mul_nonneg hP.le (le_trans (by norm_num) hcos)) hd')
    rw [e']
    linarith only [(abs_le.1 h1).1, h2, h5]
  have hangle (k : ℕ) (hk : k ≤ d) : IsAngle (Ioi R₂) (a k) (b k) (f k) :=
    { nonneg := le_max_left _ _
      le := hab k hk
      le_pi := min_le_left _ _
      cont_angle := fun r hr θ _ ↦ (hfd k r (hR₀r r hr) θ).continuousAt.continuousWithinAt
      cont_radius := fun θ _ ↦ (continuous_const.mul ((NetData.continuous_arcArg hout hR₀0).comp
        (continuous_id.prodMk continuous_const))).continuousOn
      mono := hmono k }
  -- The values at the two sides of a window.
  have harc0 (r : ℝ) : N.arcArg R₀ r 0 = 0 := intervalIntegral.integral_same
  have hlow : ∀ (k : ℕ), k ≤ d → k ≠ 0 → ∀ r, R₂ < r → f k r (a k) ≤ -(Bd + 2 * π) := fun k hk hk0 r hr ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
    have e : a k = (k * π - π / 3) / d :=
      max_eq_right (div_nonneg (by linarith only [le_mul_of_one_le_left Real.pi_pos.le hk1, Real.pi_pos]) hd0.le)
    have ex : d * a k - k * π = -(π / 3) := by rw [e]; field_simp; ring
    have h := (abs_le.1 (hfest k r (hR₁r r hr) (a k) ((hwin k _).1 (left_mem_Icc.2 (hab k hk))).1)).2
    rw [ex, Real.sin_neg, mul_neg] at h
    have h1 : 0 ≤ |q| * r ^ d := mul_nonneg (abs_nonneg _) (pow_nonneg (hR₀0.trans (hR₀r r hr)) _)
    linarith only [h, hbig r hr, mul_le_mul_of_nonneg_left half_le_sin_pi_div_three h1]
  have hhigh : ∀ (k : ℕ), k < d → ∀ r, R₂ < r → Bd + 2 * π ≤ f k r (b k) := fun k hk r hr ↦ by
    have hk1 : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
    have e : b k = (k * π + π / 3) / d := by
      refine min_eq_right ((div_le_iff₀ hd0).2 ?_)
      linarith only [mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le, Real.pi_pos]
    have ex : d * b k - k * π = π / 3 := by rw [e]; field_simp; ring
    have h := (abs_le.1 (hfest k r (hR₁r r hr) (b k) ((hwin k _).1 (right_mem_Icc.2 (hab k hk.le))).1)).1
    rw [ex] at h
    have h1 : 0 ≤ |q| * r ^ d := mul_nonneg (abs_nonneg _) (pow_nonneg (hR₀0.trans (hR₀r r hr)) _)
    linarith only [h, hbig r hr, mul_le_mul_of_nonneg_left half_le_sin_pi_div_three h1]
  have ha0 : a 0 = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by simp [Real.pi_pos.le, div_nonneg]) (Nat.cast_nonneg _))
  have hbd : b d = π :=
    min_eq_left ((le_div_iff₀ hd0).2 (by linarith only [mul_comm π (d : ℝ), Real.pi_pos]))
  have hπ := NetData.arcArg_pi (N := N) hout hR₀0
  -- Admissible pairs: the interval `(mπ, (m+1)π)` is covered on every circle.
  set T : ℝ := s d * N.arcArg R₀ R₁ π with hT
  have hfT (r : ℝ) : f d r π = T := by simp only [hf, hT, hπ.1 r R₁]
  set Adm : ℕ → ℤ → Prop := fun k m ↦ (k = 0 → 0 ≤ m) ∧ (k = d → (m + 1) * π ≤ T) ∧
    -(Bd + 2 * π) < m * π ∧ (m + 1) * π < Bd + 2 * π with hAdm
  have hstep (m : ℤ) : (m : ℝ) * π < (m + 1) * π := by
    rw [add_one_mul]; exact lt_add_of_pos_right _ Real.pi_pos
  have hreach : ∀ k ≤ d, ∀ m : ℤ, Adm k m → Reaches (Ioi R₂) (a k) (b k) (f k) (m * π) ∧
      Reaches (Ioi R₂) (a k) (b k) (f k) ((m + 1) * π) := by
    rintro k hk m ⟨h0, hdm, h1, h2⟩
    have hlo : ∀ r ∈ Ioi R₂, f k r (a k) ≤ m * π := fun r hr ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · have : (0 : ℝ) ≤ m := by exact_mod_cast h0 rfl
        simp only [hf, ha0, harc0, mul_zero]
        exact mul_nonneg this Real.pi_pos.le
      · exact (hlow k hk hk0 r hr).trans h1.le
    have hhi : ∀ r ∈ Ioi R₂, (m + 1) * π ≤ f k r (b k) := fun r hr ↦ by
      rcases hk.eq_or_lt with e | hkd
      · rw [e, hbd, hfT]; exact hdm e
      · exact h2.le.trans (hhigh k hkd r hr)
    exact ⟨fun r hr ↦ ⟨hlo r hr, (hstep m).le.trans (hhi r hr)⟩,
      fun r hr ↦ ⟨(hlo r hr).trans (hstep m).le, hhi r hr⟩⟩
  set ι : Type := {p : Fin (d + 1) × ℤ // Adm p.1 p.2} with hι
  have hfin : Finite ι := by
    set n : ℤ := ⌈(Bd + 2 * π) / π⌉ with hn
    have hsub : {p : Fin (d + 1) × ℤ | Adm p.1 p.2} ⊆ univ ×ˢ Icc (-n) n := by
      rintro ⟨k, m⟩ ⟨-, -, h1, h2⟩
      have hn' : Bd + 2 * π ≤ n * π := (div_le_iff₀ Real.pi_pos).1 (Int.le_ceil _)
      have h3 : ((-n : ℤ) : ℝ) < m :=
        lt_of_mul_lt_mul_right (by push_cast; linarith only [hn', h1]) Real.pi_pos.le
      have h4 : (m : ℝ) < n := lt_of_mul_lt_mul_right (by linarith only [hn', h2, hstep m]) Real.pi_pos.le
      exact ⟨mem_univ _, (Int.cast_lt.1 h3).le, (Int.cast_lt.1 h4).le⟩
    exact ((finite_univ.prod (finite_Icc _ _)).subset hsub).to_subtype
  have hk (σ : ι) : (σ.1.1 : ℕ) ≤ d := Nat.le_of_lt_succ σ.1.1.2
  set lo : ι → ℝ → ℝ := fun σ ↦ wall (f σ.1.1) (a σ.1.1) (b σ.1.1) (σ.1.2 * π) with hlo
  set hi : ι → ℝ → ℝ := fun σ ↦ wall (f σ.1.1) (a σ.1.1) (b σ.1.1) ((σ.1.2 + 1) * π) with hhi
  have hok (σ : ι) : TubeOK (Ioi R₂) (lo σ) (hi σ) :=
    (hangle _ (hk σ)).tubeOK_wall (hreach _ (hk σ) _ σ.2).1 (hreach _ (hk σ) _ σ.2).2 (hstep _)
  have hmem (σ : ι) (z : ℂ) : z ∈ tube (Ioi R₂) (lo σ) (hi σ) ↔ ‖z‖ ∈ Ioi R₂ ∧
      z.arg ∈ Icc (a σ.1.1) (b σ.1.1) ∧ f σ.1.1 ‖z‖ z.arg ∈ Ioo (σ.1.2 * π) ((σ.1.2 + 1) * π) :=
    (hangle _ (hk σ)).mem_tube_wall (hreach _ (hk σ) _ σ.2).1 (hreach _ (hk σ) _ σ.2).2
  have him : ∀ z : ℂ, R₀ ≤ ‖z‖ → ((N.Φ z).im ≠ 0 ↔ Real.sin (N.arcArg R₀ ‖z‖ z.arg) ≠ 0) := fun z hz ↦ by
    obtain ⟨c, hc, h⟩ := NetData.exists_im_Φ_polar hout hR₀0 hz z.arg
    rw [polar_norm_arg] at h
    rw [h, mul_ne_zero_iff]
    exact and_iff_right hc
  have htend (σ : ι) : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (tube (Ioi R₂) (lo σ) (hi σ)),
      (0 < q * (-1) ^ (σ.1.1 : ℕ) → |q| / 4 * ‖z‖ ≤ (aeval z N.Q).re) ∧
      (¬0 < q * (-1) ^ (σ.1.1 : ℕ) → (aeval z N.Q).re ≤ -(|q| / 4) * ‖z‖) := by
    rw [eventually_inf_principal]
    filter_upwards [N.eventually_re_aeval_Q hd] with z h hz
    exact h _ ((hwin _ _).1 ((hmem σ z).1 hz).2.1).2
  refine ⟨{
    R₀ := R₀
    R₂ := R₂
    R₀_pos := one_pos.trans_le hR₀1
    R₀_le := hR₀₁.trans hR₁₂
    bound := fun z hz ↦ lt_of_not_ge fun hge ↦ hz.elim (hout z hge).1 (hout z hge).2
    ι := ι
    finite := hfin
    lo := lo
    hi := hi
    index := fun σ ↦ σ.1.1
    ok := hok
    disjoint := fun σ τ hστ ↦ disjoint_left.2 fun z hzσ hzτ ↦ hστ ?_
    free := fun σ z hz ↦ ⟨im_pos_of_mem_tube (hok σ) hz, ?_⟩
    cover := fun Ω hΩ hmeet z hz hzR ↦ ?_
    index_le := hk
    tendsto_zero := fun σ hσ ↦ N.tendsto_Φ_zero inf_le_left (c := |q| / 4) (div_pos hq' four_pos)
      ((htend σ).mono fun z h ↦ h.1 (hσ.resolve_left hd.ne'))
    tendsto_top := fun σ hσ ↦ N.tendsto_norm_Φ_atTop inf_le_left (c := |q| / 4) (div_pos hq' four_pos)
      ((htend σ).mono fun z h ↦ h.2 fun hpos ↦ hσ (.inr hpos))
    index_mono := fun σ τ hle ↦ ?_ }⟩
  · obtain ⟨-, hθσ, hfσ⟩ := (hmem σ z).1 hzσ
    obtain ⟨-, hθτ, hfτ⟩ := (hmem τ z).1 hzτ
    have h1 := abs_le.1 ((hwin _ _).1 hθσ).2
    have h2 := abs_le.1 ((hwin _ _).1 hθτ).2
    have hkk : (σ.1.1 : ℕ) = τ.1.1 := by
      have key : ∀ i j : ℕ, (i : ℝ) * π < (j + 1) * π → i ≤ j := fun i j h ↦ by
        have : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h Real.pi_pos.le
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      exact le_antisymm (key _ _ (by linarith only [h1.1, h2.2, Real.pi_pos]))
        (key _ _ (by linarith only [h1.2, h2.1, Real.pi_pos]))
    rw [← hkk] at hfτ
    have key : ∀ i j : ℤ, (i : ℝ) * π < (j + 1) * π → i ≤ j := fun i j h ↦ by
      have : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h Real.pi_pos.le
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have hmm : σ.1.2 = τ.1.2 := le_antisymm (key _ _ (hfσ.1.trans hfτ.2)) (key _ _ (hfτ.1.trans hfσ.2))
    exact Subtype.ext (Prod.ext (Fin.ext hkk) hmm)
  · have hzR : R₂ < ‖z‖ := hz.1
    have h := sin_ne_zero_of_mem_Ioo ((hmem σ z).1 hz).2.2
    simp only [hf, hsin_s] at h
    exact (him z (hR₀r _ hzR)).2 (right_ne_zero_of_mul h)
  · have hzf := hΩ.subset hz
    have harg0 : 0 < z.arg := (arg_nonneg_iff.2 hzf.1.le).lt_of_ne' fun e ↦ hzf.1.ne' (arg_eq_zero_iff.1 e).2
    have hargπ : z.arg < π := arg_lt_pi_iff.2 (.inr hzf.1.ne')
    have hθ : z.arg ∈ Icc 0 π := ⟨harg0.le, hargπ.le⟩
    have hsinψ := (him z (hR₀r _ hzR)).1 hzf.2
    -- Step 1.
    have hstep1 : |N.arcArg R₀ ‖z‖ z.arg| < Bd + π := by
      obtain ⟨w, hw, hwR⟩ := hmeet
      exact hΩ.abs_arcArg_lt hout hR₀0 hR₀₁ hBd ⟨w, hw, hwR.trans hR₀₁⟩ hz (hR₁₂.trans_lt hzR)
    -- Step 2: so `z` lies in a window.
    obtain ⟨k, hkd, hkθ⟩ : ∃ k ≤ d, |d * z.arg - k * π| ≤ π / 3 := by
      refine (exists_window_or_half_le_abs_sin d hθ).resolve_right fun h1 ↦ ?_
      have h2 := h24 ‖z‖ (hR₁r _ hzR) _ hθ
      have hP : 0 ≤ |q| * ‖z‖ ^ d := mul_nonneg hq'.le (pow_nonneg (norm_nonneg _) _)
      have h3 : |q| * ‖z‖ ^ d * (1 / 2) ≤ |q * ‖z‖ ^ d * Real.sin (d * z.arg)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z) d)]
        exact mul_le_mul_of_nonneg_left h1 hP
      have h4 := abs_sub_abs_le_abs_add (q * ‖z‖ ^ d * Real.sin (d * z.arg)) (N.arcArg R₀ ‖z‖ z.arg)
      rw [add_comm (q * ‖z‖ ^ d * Real.sin (d * z.arg))] at h4
      linarith only [h2, h3, h4, hstep1, hbig _ hzR, Real.pi_pos]
    -- Step 3: the end is the one of the interval containing the value at `z`.
    have hθk : z.arg ∈ Icc (a k) (b k) := (hwin k _).2 ⟨hθ, hkθ⟩
    have hfz : |f k ‖z‖ z.arg| < Bd + π := by simpa only [hf, abs_mul, hs1, one_mul] using hstep1
    obtain ⟨m, hm⟩ := exists_int_mem_Ioo_of_sin_ne_zero (x := f k ‖z‖ z.arg)
      (by simp only [hf, hsin_s]; exact mul_ne_zero (hs0 k) hsinψ)
    have hadm : Adm k m := by
      have h1 := abs_lt.1 hfz
      refine ⟨fun e ↦ ?_, fun e ↦ ?_, by linarith only [hm.2, h1.1, add_one_mul (m : ℝ) π],
        by linarith only [hm.1, h1.2, add_one_mul (m : ℝ) π]⟩
      · have h0 : f k ‖z‖ 0 = 0 := by simp only [hf, harc0, mul_zero]
        have hlt : f k ‖z‖ 0 < f k ‖z‖ z.arg :=
          hmono k _ hzR ((hwin k _).2 ⟨⟨le_rfl, Real.pi_pos.le⟩, by simp [e, Real.pi_pos.le, div_nonneg]⟩)
            hθk harg0
        rw [h0] at hlt
        have : (0 : ℝ) < m + 1 := pos_of_mul_pos_left (hlt.trans hm.2) Real.pi_pos.le
        have : 0 < m + 1 := by exact_mod_cast this
        lia
      · have hlt : f k ‖z‖ z.arg < f k ‖z‖ π :=
          hmono k _ hzR hθk (by rw [e, ← hbd]; exact right_mem_Icc.2 (hab d le_rfl)) hargπ
        have hfπ : f k ‖z‖ π = T := e ▸ hfT _
        rw [hfπ] at hlt
        have hTsin : Real.sin T = 0 := by rw [hT, hsin_s, hπ.2, mul_zero]
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hTsin
        have : (m : ℝ) < n := lt_of_mul_lt_mul_right (hn ▸ hm.1.trans hlt) Real.pi_pos.le
        have : m + 1 ≤ n := by exact_mod_cast this
        rw [← hn]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) Real.pi_pos.le
    exact ⟨⟨(⟨k, Nat.lt_succ_of_le hkd⟩, m), hadm⟩, (hmem _ z).2 ⟨hzR, hθk, hm⟩⟩
  · by_contra hcon
    rw [not_le] at hcon
    have hr : R₂ + 1 ∈ Ioi R₂ := lt_add_one R₂
    have h1 := ((hangle _ (hk σ)).wall_spec (hreach _ (hk σ) _ σ.2).2 hr).1
    have h2 := ((hangle _ (hk τ)).wall_spec (hreach _ (hk τ) _ τ.2).1 hr).1
    have h3 := abs_le.1 ((hwin _ _).1 h1).2
    have h4 := abs_le.1 ((hwin _ _).1 h2).2
    have hkk : ((τ.1.1 : ℕ) : ℝ) + 1 ≤ (σ.1.1 : ℕ) := by exact_mod_cast hcon
    have h5 := mul_le_mul_of_nonneg_left (hle _ hr) hd0.le
    have h6 := mul_le_mul_of_nonneg_right hkk Real.pi_pos.le
    simp only [hlo, hhi] at h5
    linarith only [h3.1, h4.2, h5, h6, add_one_mul ((τ.1.1 : ℕ) : ℝ) π, Real.pi_pos]

end Hayman274.Net
