module

public import Zalcman.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Zalcman's problem: the large range `|z| ≥ 6`, `0 ≤ Im z ≤ Re z`

From `LaplaceRep`, each of the four Laplace integrals is its value at `v = 0` times
`L = ∫_0^∞ e^{-zv} v^{-1/2} dv = (π/z)^{1/2}`, up to a remainder of relative size `1/(4|z|)` (for `J₀`)
or `3/(4|z|)` (for `J₁`). The remainders come from Lipschitz bounds on `(v ± 2i)^{-1/2}` and
`(v ± i)(v ± 2i)^{-1/2}` and from `∫_0^∞ e^{-xv} v^{1/2} dv = Γ(3/2) x^{-3/2}`.
With `J₀ = (i/π) W`, `J₁ = (i/π) i V` this gives `π² (1 - D) = |W|² + Re(i z V conj W)`, which
`bracket_lt` bounds below `π²`.
-/

open Complex MeasureTheory Set

namespace Zalcman.Large

local notation "π" => Real.pi

/-! ### Real Gamma integrals -/

theorem integral_half (x : ℝ) (hx : 0 < x) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-(x * v)) = (1 / x) ^ (1 / 2 : ℝ) * √π := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hx
  rw [Real.Gamma_one_half_eq] at this
  convert this using 4; norm_num

theorem integral_three_half (x : ℝ) (hx : 0 < x) :
    ∫ v in Ioi (0 : ℝ), v ^ (1 / 2 : ℝ) * Real.exp (-(x * v)) =
      (1 / x) ^ (3 / 2 : ℝ) * (√π / 2) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hx
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG] at this
  convert this using 4; norm_num

theorem integrableOn_half (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-(x * v))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_half x hx]
  positivity

theorem integrableOn_three_half (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun v : ℝ ↦ v ^ (1 / 2 : ℝ) * Real.exp (-(x * v))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_three_half x hx]
  positivity

/-! ### The leading integral -/

/-- `∫_0^∞ e^{-zv} v^{-1/2} dv = (π/z)^{1/2}`, by `v = u²` and the complex Gaussian integral. -/
theorem integral_lead (z : ℂ) (hz : 0 < z.re) :
    ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) = (π / z) ^ (1 / 2 : ℂ) := by
  rw [← integral_comp_rpow_Ioi (fun v : ℝ ↦ exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)))
    (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      (exp (-z * ((x ^ (2 : ℝ) : ℝ) : ℂ)) * ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) =
      2 * exp (-z * (x : ℂ) ^ 2) := by
    intro x hx
    have hx : 0 < x := hx
    have h2 : x ^ (2 : ℝ) = x ^ 2 := by rw [← Real.rpow_natCast]; norm_num
    have hc : ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), ← Real.rpow_mul hx.le]
      norm_num [Real.rpow_neg_one]
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [hc, h2, Complex.real_smul]
    norm_num
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_gaussian_complex_Ioi hz]
  ring

theorem norm_lead (z : ℂ) : ‖(π / z) ^ (1 / 2 : ℂ)‖ = √(π / ‖z‖) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.sqrt_eq_rpow]

theorem norm_lead_integrand (z : ℂ) {v : ℝ} (hv : 0 < v) :
    ‖exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ))‖ = v ^ (-(1 / 2 : ℝ)) * Real.exp (-(z.re * v)) := by
  rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hv]
  simp [mul_comm]

theorem continuousOn_lead_integrand (z : ℂ) :
    ContinuousOn (fun v : ℝ ↦ exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ))) (Ioi 0) := by
  refine ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul ?_
  intro v hv
  exact (continuousAt_ofReal_cpow_const v _ (Or.inr (ne_of_gt hv))).continuousWithinAt

theorem integrableOn_lead (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ ↦ exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_half z.re hz)
    ((continuousOn_lead_integrand z).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv ↦ ?_)
  rw [norm_lead_integrand z hv]

/-- A Laplace integral `∫_0^∞ e^{-zv} v^{-1/2} F(v) dv` with `F` Lipschitz at `0` is `F(0)` times the
leading integral, up to `C Γ(3/2) x^{-3/2}`. -/
theorem remainder {z : ℂ} (hz : 0 < z.re) {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ v : ℝ, 0 ≤ v → ‖F v - F 0‖ ≤ C * v) :
    ‖(∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * F v) -
        F 0 * (π / z) ^ (1 / 2 : ℂ)‖ ≤ C * ((1 / z.re) ^ (3 / 2 : ℝ) * (√π / 2)) := by
  have hbound : ∀ v ∈ Ioi (0 : ℝ), ‖exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * (F v - F 0)‖ ≤
      C * (v ^ (1 / 2 : ℝ) * Real.exp (-(z.re * v))) := by
    intro v hv
    have hv : 0 < v := hv
    rw [norm_mul, norm_lead_integrand z hv]
    have hv12 : v ^ (-(1 / 2 : ℝ)) * v = v ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hv.ne']; norm_num
    calc _ ≤ v ^ (-(1 / 2 : ℝ)) * Real.exp (-(z.re * v)) * (C * v) := by
          gcongr; exact hC v hv.le
      _ = C * (v ^ (-(1 / 2 : ℝ)) * v * Real.exp (-(z.re * v))) := by ring
      _ = _ := by rw [hv12]
  have hgi := (integrableOn_three_half z.re hz).const_mul C
  have hae : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * (F v - F 0)‖ ≤
        C * (v ^ (1 / 2 : ℝ) * Real.exp (-(z.re * v))) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound)
  have hint2 : IntegrableOn (fun v : ℝ ↦ exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * (F v - F 0))
      (Ioi 0) :=
    Integrable.mono' hgi (((continuousOn_lead_integrand z).mul
      (hF.sub continuous_const).continuousOn).aestronglyMeasurable measurableSet_Ioi) hae
  have hsplit : (fun v : ℝ ↦ exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * F v) = fun v : ℝ ↦
      F 0 * (exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ))) +
        exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * (F v - F 0) := by
    funext v; ring
  rw [hsplit, integral_add ((integrableOn_lead z hz).const_mul (F 0)) hint2, integral_const_mul,
    integral_lead z hz, add_sub_cancel_left]
  calc _ ≤ ∫ v in Ioi (0 : ℝ), C * (v ^ (1 / 2 : ℝ) * Real.exp (-(z.re * v))) :=
        norm_integral_le_of_norm_le hgi hae
    _ = _ := by rw [integral_const_mul, integral_three_half z.re hz]

/-! ### Lipschitz bounds for the factors -/

/-- `g_c(v) = (v + 2c)^{-1/2}`, the factor of the `J₀` integrands (`c = ±i`). -/
noncomputable def gf (c : ℂ) (v : ℝ) : ℂ := ((v : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ))

/-- `h_c(v) = (v + c)(v + 2c)^{-1/2}`, the factor of the `J₁` integrands (`c = ±i`). -/
noncomputable def hf (c : ℂ) (v : ℝ) : ℂ := ((v : ℂ) + c) * gf c v

/-- Facts about `u = v + 2c` for `c = ±i`: it lies in the slit plane, `|u| ≥ 2`, and
`|v + 3c| ≤ (3/2)|u|`. -/
theorem u_facts {c : ℂ} (hc : c = I ∨ c = -I) (v : ℝ) :
    (v : ℂ) + 2 * c ∈ slitPlane ∧ 2 ≤ ‖(v : ℂ) + 2 * c‖ ∧
      ‖(v : ℂ) + 3 * c‖ ≤ 3 / 2 * ‖(v : ℂ) + 2 * c‖ := by
  have hsq : ∀ k : ℝ, ‖(v : ℂ) + k * c‖ ^ 2 = v ^ 2 + k ^ 2 := by
    intro k
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hc with rfl | rfl <;> simp <;> ring
  have him : ((v : ℂ) + 2 * c).im = 2 ∨ ((v : ℂ) + 2 * c).im = -2 := by
    rcases hc with rfl | rfl <;> simp
  refine ⟨mem_slitPlane_iff.2 (Or.inr (by rcases him with h | h <;> rw [h] <;> norm_num)), ?_, ?_⟩
  · have h2 := hsq 2
    push_cast at h2
    nlinarith [norm_nonneg ((v : ℂ) + 2 * c)]
  · have h2 := hsq 2
    have h3 := hsq 3
    push_cast at h2 h3
    have h0 := norm_nonneg ((v : ℂ) + 2 * c)
    have h0' := norm_nonneg ((v : ℂ) + 3 * c)
    nlinarith

theorem norm_cpow_neg_three_half {u : ℂ} (hu : 2 ≤ ‖u‖) :
    ‖u ^ (-(1 / 2 : ℂ) - 1)‖ * ‖u‖ ≤ 2 ^ (-(1 / 2 : ℝ)) ∧
      ‖u ^ (-(1 / 2 : ℂ) - 1)‖ ≤ 2 ^ (-(1 / 2 : ℝ)) / 2 := by
  have hpos : 0 < ‖u‖ := by linarith
  rw [show (-(1 / 2 : ℂ) - 1) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have h1 : ‖u‖ ^ (-(3 / 2) : ℝ) * ‖u‖ = ‖u‖ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  have h2 : ‖u‖ ^ (-(1 / 2) : ℝ) ≤ 2 ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by norm_num)
  refine ⟨by rw [h1]; exact h2, ?_⟩
  have h3 : ‖u‖ ^ (-(3 / 2) : ℝ) = ‖u‖ ^ (-(1 / 2) : ℝ) / ‖u‖ := by
    rw [← h1]; field_simp
  rw [h3, div_le_div_iff₀ hpos (by norm_num)]
  have := Real.rpow_nonneg hpos.le (-(1 / 2) : ℝ)
  nlinarith

theorem hasDerivAt_gf {c : ℂ} (hc : c = I ∨ c = -I) (v : ℝ) :
    HasDerivAt (gf c) (-(1 / 2 : ℂ) * ((v : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1)) v := by
  have h := (((hasDerivAt_id (v : ℂ)).add_const (2 * c)).cpow_const
    (c := -(1 / 2 : ℂ)) (u_facts hc v).1).comp_ofReal
  rw [show gf c = fun y : ℝ ↦ ((y : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ)) from rfl]
  simpa using h

theorem hasDerivAt_hf {c : ℂ} (hc : c = I ∨ c = -I) (v : ℝ) :
    HasDerivAt (hf c) (((v : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1) * (((v : ℂ) + 3 * c) / 2)) v := by
  have hl : HasDerivAt (fun w : ℝ ↦ (w : ℂ) + c) 1 v := by
    simpa using ((hasDerivAt_id (v : ℂ)).add_const c).comp_ofReal
  convert hl.mul (hasDerivAt_gf hc v) using 1
  · rfl
  have hu : (v : ℂ) + 2 * c ≠ 0 := slitPlane_ne_zero (u_facts hc v).1
  have hsplit : ((v : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ)) =
      ((v : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1) * ((v : ℂ) + 2 * c) := by
    conv_lhs => rw [show -(1 / 2 : ℂ) = (-(1 / 2 : ℂ) - 1) + 1 by ring]
    rw [cpow_add _ _ hu, cpow_one]
  rw [gf, hsplit]
  ring

theorem lip_g {c : ℂ} (hc : c = I ∨ c = -I) (v : ℝ) (hv : 0 ≤ v) :
    ‖gf c v - gf c 0‖ ≤ 2 ^ (-(1 / 2 : ℝ)) / 4 * v := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := gf c) (a := 0) (b := v)
    (C := 2 ^ (-(1 / 2 : ℝ)) / 4) (fun w _ ↦ (hasDerivAt_gf hc w).hasDerivWithinAt)
    (fun w _ ↦ ?_) v ⟨hv, le_rfl⟩
  · simpa using this
  rw [norm_mul]
  have := (norm_cpow_neg_three_half (u_facts hc w).2.1).2
  have h12 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
  rw [h12]
  linarith

theorem lip_h {c : ℂ} (hc : c = I ∨ c = -I) (v : ℝ) (hv : 0 ≤ v) :
    ‖hf c v - hf c 0‖ ≤ 3 * 2 ^ (-(1 / 2 : ℝ)) / 4 * v := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := hf c) (a := 0) (b := v)
    (C := 3 * 2 ^ (-(1 / 2 : ℝ)) / 4) (fun w _ ↦ (hasDerivAt_hf hc w).hasDerivWithinAt)
    (fun w _ ↦ ?_) v ⟨hv, le_rfl⟩
  · simpa using this
  obtain ⟨-, hu2, hu3⟩ := u_facts hc w
  have hn := (norm_cpow_neg_three_half hu2).1
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  have h0 := norm_nonneg (((w : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1))
  calc _ ≤ ‖((w : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1)‖ * (3 / 2 * ‖(w : ℂ) + 2 * c‖ / 2) := by
        gcongr
    _ = 3 / 4 * (‖((w : ℂ) + 2 * c) ^ (-(1 / 2 : ℂ) - 1)‖ * ‖(w : ℂ) + 2 * c‖) := by ring
    _ ≤ _ := by linarith

theorem continuous_gf {c : ℂ} (hc : c = I ∨ c = -I) : Continuous (gf c) :=
  continuous_iff_continuousAt.2 fun v ↦ (hasDerivAt_gf hc v).continuousAt

theorem continuous_hf {c : ℂ} (hc : c = I ∨ c = -I) : Continuous (hf c) :=
  continuous_iff_continuousAt.2 fun v ↦ (hasDerivAt_hf hc v).continuousAt

theorem norm_gf_zero {c : ℂ} (hc : c = I ∨ c = -I) : ‖gf c 0‖ = 2 ^ (-(1 / 2 : ℝ)) := by
  rw [gf, show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  rcases hc with rfl | rfl <;> simp

/-! ### Elementary real bounds -/

theorem exp_mul_sub_le (y b : ℝ) : Real.exp (2 * y) * (b - y) ≤ Real.exp (2 * b - 1) / 2 := by
  have h := Real.add_one_le_exp (2 * b - 1 - 2 * y)
  have he : Real.exp (2 * b - 1) = Real.exp (2 * y) * Real.exp (2 * b - 1 - 2 * y) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [Real.exp_pos (2 * y)]

theorem exp_neg_mul_add_le {y b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) :
    Real.exp (-2 * y) * (b + y) ≤ b + 1 / 2 := by
  have h1 := Real.add_one_le_exp (2 * y)
  have h2 : Real.exp (-2 * y) * Real.exp (2 * y) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-2 * y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [Real.exp_pos (-2 * y), Real.exp_pos (2 * y)]

theorem exp_13_4 : Real.exp (13 / 4) < 30 := by
  have h := Real.exp_one_lt_d9
  have h4 : Real.exp (13 / 4) ^ 4 = Real.exp 1 ^ 13 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h13 : Real.exp 1 ^ 13 < 2.7182818286 ^ 13 := by gcongr
  have : Real.exp (13 / 4) ^ 4 < 30 ^ 4 := by rw [h4]; linarith [show (2.7182818286 : ℝ) ^ 13 < 30 ^ 4 by norm_num]
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) this

/-! ### The final inequality -/

/-- With `|α|² = e^{2y} π/(2t)`, `|β|² = e^{-2y} π/(2t)`, and `P, Q, P', Q'` within `e, e, 3e, 3e`
of `1`, `e = 1/(4t)`, `t ≥ 6`: `|W|² + Re(i z V conj W) < π²` for `W = αP - βQ`, `V = αP' + βQ'`. -/
theorem bracket_lt (z α β P Q P' Q' : ℂ) (hy : 0 ≤ z.im) (ht : 6 ≤ ‖z‖)
    (hα : ‖α‖ ^ 2 = Real.exp (2 * z.im) * (π / (2 * ‖z‖)))
    (hβ : ‖β‖ ^ 2 = Real.exp (-2 * z.im) * (π / (2 * ‖z‖)))
    (hαβ : ‖α‖ * ‖β‖ = π / (2 * ‖z‖))
    (hP : ‖P - 1‖ ≤ 1 / (4 * ‖z‖)) (hQ : ‖Q - 1‖ ≤ 1 / (4 * ‖z‖))
    (hP' : ‖P' - 1‖ ≤ 3 * (1 / (4 * ‖z‖))) (hQ' : ‖Q' - 1‖ ≤ 3 * (1 / (4 * ‖z‖))) :
    ‖α * P - β * Q‖ ^ 2 + (I * z * (α * P' + β * Q') * (starRingEnd ℂ) (α * P - β * Q)).re < π ^ 2 := by
  set t := ‖z‖ with ht_def
  have tpos : 0 < t := by linarith
  set e := 1 / (4 * t) with he_def
  have hte : t * e = 1 / 4 := by rw [he_def]; field_simp
  have he0 : 0 ≤ e := by positivity
  have he24 : e ≤ 1 / 24 := by
    rw [he_def, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set y := z.im with hy_def
  have nrm : ∀ A : ℂ, ∀ r : ℝ, ‖A - 1‖ ≤ r → ‖A‖ ≤ 1 + r := fun A r h ↦ by
    have := norm_add_le (A - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    linarith
  have nP := nrm P _ hP
  have nQ := nrm Q _ hQ
  have nP' := nrm P' _ hP'
  have nQ' := nrm Q' _ hQ'
  set η := 3 * e * (1 + e) + e with hη_def
  -- `|A conj B - 1| ≤ η` when `A` is within `3e` and `B` within `e` of `1`
  have hη : ∀ A B : ℂ, ‖A - 1‖ ≤ 3 * e → ‖B - 1‖ ≤ e →
      ‖A * (starRingEnd ℂ) B - 1‖ ≤ η := by
    intro A B hA hB
    have hB' := nrm B _ hB
    have hid : A * (starRingEnd ℂ) B - 1 = (A - 1) * (starRingEnd ℂ) B + (starRingEnd ℂ) (B - 1) := by
      simp only [map_sub, map_one]; ring
    rw [hid]
    calc _ ≤ ‖(A - 1) * (starRingEnd ℂ) B‖ + ‖(starRingEnd ℂ) (B - 1)‖ := norm_add_le _ _
      _ = ‖A - 1‖ * ‖B‖ + ‖B - 1‖ := by simp only [norm_mul, Complex.norm_conj]
      _ ≤ 3 * e * (1 + e) + e := by
          gcongr
  have hIz : (I * z).re = -y := by simp [hy_def]
  have nIz : ∀ w : ℂ, ‖I * z * w‖ = t * ‖w‖ := fun w ↦ by simp [ht_def]
  -- the `e^{2y}` and `e^{-2y}` coefficients
  have T1 : ((starRingEnd ℂ) P * (P + I * z * P')).re ≤ (1 + e) ^ 2 - y + t * η := by
    have hid : (starRingEnd ℂ) P * (P + I * z * P') =
        ((‖P‖ ^ 2 : ℝ) : ℂ) + I * z + I * z * (P' * (starRingEnd ℂ) P - 1) := by
      push_cast; rw [← Complex.conj_mul']; ring
    rw [hid, add_re, add_re, ofReal_re, hIz]
    have h1 := re_le_norm (I * z * (P' * (starRingEnd ℂ) P - 1))
    rw [nIz] at h1
    have h2 := hη P' P hP' hP
    have h3 : ‖P‖ ^ 2 ≤ (1 + e) ^ 2 := by gcongr
    nlinarith
  have T2 : ((starRingEnd ℂ) Q * (Q - I * z * Q')).re ≤ (1 + e) ^ 2 + y + t * η := by
    have hid : (starRingEnd ℂ) Q * (Q - I * z * Q') =
        ((‖Q‖ ^ 2 : ℝ) : ℂ) - I * z - I * z * (Q' * (starRingEnd ℂ) Q - 1) := by
      push_cast; rw [← Complex.conj_mul']; ring
    rw [hid, sub_re, sub_re, ofReal_re, hIz]
    have h1 := abs_le.1 (abs_re_le_norm (I * z * (Q' * (starRingEnd ℂ) Q - 1)))
    rw [nIz] at h1
    have h2 := hη Q' Q hQ' hQ
    have h3 : ‖Q‖ ^ 2 ≤ (1 + e) ^ 2 := by gcongr
    nlinarith
  -- the cross terms
  set X := (starRingEnd ℂ) α * β * ((starRingEnd ℂ) P * (-Q + I * z * Q')) -
    (starRingEnd ℂ) β * α * ((starRingEnd ℂ) Q * (P + I * z * P')) with hX
  have T3 : X.re ≤ π / (2 * t) * (2 * (1 + e) * (1 + e + t * (1 + 3 * e))) := by
    refine (re_le_norm X).trans ?_
    have hb1 : ‖-Q + I * z * Q'‖ ≤ (1 + e) + t * (1 + 3 * e) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, nIz]; gcongr
    have hb2 : ‖P + I * z * P'‖ ≤ (1 + e) + t * (1 + 3 * e) := by
      refine (norm_add_le _ _).trans ?_
      rw [nIz]; gcongr
    have hpos : 0 ≤ (1 + e) + t * (1 + 3 * e) := by positivity
    calc ‖X‖ ≤ ‖α‖ * ‖β‖ * (‖P‖ * ‖-Q + I * z * Q'‖) + ‖α‖ * ‖β‖ * (‖Q‖ * ‖P + I * z * P'‖) := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul, Complex.norm_conj]; ring
      _ ≤ ‖α‖ * ‖β‖ * ((1 + e) * ((1 + e) + t * (1 + 3 * e))) +
          ‖α‖ * ‖β‖ * ((1 + e) * ((1 + e) + t * (1 + 3 * e))) := by
          gcongr
      _ = _ := by rw [hαβ]; ring
  -- assemble
  have hsum : ‖α * P - β * Q‖ ^ 2 + (I * z * (α * P' + β * Q') * (starRingEnd ℂ) (α * P - β * Q)).re =
      ‖α‖ ^ 2 * ((starRingEnd ℂ) P * (P + I * z * P')).re +
        ‖β‖ ^ 2 * ((starRingEnd ℂ) Q * (Q - I * z * Q')).re + X.re := by
    have hc : ((‖α * P - β * Q‖ ^ 2 : ℝ) : ℂ) + I * z * (α * P' + β * Q') * (starRingEnd ℂ) (α * P - β * Q) =
        ((‖α‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) P * (P + I * z * P')) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) Q * (Q - I * z * Q')) + X := by
      push_cast
      rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul', hX]
      simp only [map_sub, map_mul]
      ring
    have := congrArg Complex.re hc
    simpa only [add_re, ofReal_re, re_ofReal_mul] using this
  rw [hsum, hα, hβ]
  set b := (1 + e) ^ 2 + t * η with hb
  have hb0 : 0 ≤ b := by positivity
  have hE1 : Real.exp (2 * y) * (π / (2 * t)) * ((starRingEnd ℂ) P * (P + I * z * P')).re ≤
      π / (2 * t) * (Real.exp (2 * b - 1) / 2) := by
    have := exp_mul_sub_le y b
    have hk : 0 ≤ Real.exp (2 * y) * (π / (2 * t)) := by positivity
    calc _ ≤ Real.exp (2 * y) * (π / (2 * t)) * (b - y) := by
          gcongr; linarith
      _ = π / (2 * t) * (Real.exp (2 * y) * (b - y)) := by ring
      _ ≤ _ := by gcongr
  have hE2 : Real.exp (-2 * y) * (π / (2 * t)) * ((starRingEnd ℂ) Q * (Q - I * z * Q')).re ≤
      π / (2 * t) * (b + 1 / 2) := by
    have := exp_neg_mul_add_le hy hb0
    have hk : 0 ≤ Real.exp (-2 * y) * (π / (2 * t)) := by positivity
    calc _ ≤ Real.exp (-2 * y) * (π / (2 * t)) * (b + y) := by
          gcongr; linarith
      _ = π / (2 * t) * (Real.exp (-2 * y) * (b + y)) := by ring
      _ ≤ _ := by gcongr
  -- numbers: `b ≤ 2.12`, so `e^{2b-1} < e^{13/4} < 30`
  have hbval : b = (1 + e) ^ 2 + 3 / 4 * (1 + e) + 1 / 4 := by
    rw [hb, hη_def]; linear_combination (3 * (1 + e) + 1) * hte
  have hexp : Real.exp (2 * b - 1) < 30 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) exp_13_4
    rw [hbval]; nlinarith
  have hcross : 2 * (1 + e) * (1 + e + t * (1 + 3 * e)) = 2 * t + 1 / 2 + 2 * (1 + e) * (1 + e + 3 / 4) := by
    linear_combination (8 + 6 * e) * hte
  have hpi := Real.pi_gt_d2
  have hK : Real.exp (2 * b - 1) / 2 + (b + 1 / 2) + 2 * (1 + e) * (1 + e + t * (1 + 3 * e)) < 2 * π * t := by
    have h1 : (1 + e) ^ 2 ≤ (25 / 24) ^ 2 := by gcongr; linarith
    have h3 : (1 + e) * (1 + e + 3 / 4) ≤ 25 / 24 * (25 / 24 + 3 / 4) := by
      gcongr <;> linarith
    have h2 : 2 * 3.14 * t ≤ 2 * π * t := by gcongr
    linarith only [hcross, hbval, h1, h2, h3, hexp, he24, he0, ht]
  calc _ ≤ π / (2 * t) * (Real.exp (2 * b - 1) / 2) + π / (2 * t) * (b + 1 / 2) +
        π / (2 * t) * (2 * (1 + e) * (1 + e + t * (1 + 3 * e))) := by linarith
    _ = π / (2 * t) * (Real.exp (2 * b - 1) / 2 + (b + 1 / 2) + 2 * (1 + e) * (1 + e + t * (1 + 3 * e))) := by ring
    _ < π / (2 * t) * (2 * π * t) := by gcongr
    _ = π ^ 2 := by field_simp

/-! ### From `x = Re z` to `|z|` -/

/-- `Γ(3/2) x^{-3/2} ≤ |z|^{-1/2} √π / |z|` when `|z|² ≤ 2x²` (here `x ≥ |z|/√2`). -/
theorem rpow_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (h : t ^ 2 ≤ 2 * x ^ 2) :
    (1 / x) ^ (3 / 2 : ℝ) * (√π / 2) ≤ √(π / t) * (1 / t) := by
  have ha : (1 / x) ^ (3 / 2 : ℝ) = √(1 / x) ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul (by positivity),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hb : √(π / t) * (1 / t) = √π * √(1 / t) ^ 3 := by
    rw [div_eq_mul_one_div π t, Real.sqrt_mul Real.pi_pos.le]
    nth_rewrite 2 [← Real.sq_sqrt (show 0 ≤ 1 / t by positivity)]
    ring
  rw [ha, hb]
  set a := √(1 / x) with ha_def
  set b := √(1 / t) with hb_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 / x := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 / t := Real.sq_sqrt (by positivity)
  have h4 : a ^ 4 ≤ 2 * b ^ 4 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ha2, hb2,
      div_pow, div_pow, one_pow, show 2 * (1 / t ^ 2) = 2 / t ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have key : a ^ 3 ≤ 2 * b ^ 3 := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 * b ^ 3) ^ 4 < (a ^ 3) ^ 4 := by gcongr
    have h2 : (a ^ 4) ^ 3 ≤ (2 * b ^ 4) ^ 3 := by gcongr
    have h3 : 0 ≤ b ^ 12 := by positivity
    nlinarith
  have := Real.sqrt_nonneg π
  nlinarith

/-- A remainder bound from `remainder`, turned into a relative error `k/(4|z|)`. -/
theorem rel_err {z : ℂ} (hx : 0 < z.re) (h2x : ‖z‖ ^ 2 ≤ 2 * z.re ^ 2) {X N : ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hN : ‖N‖ = 2 ^ (-(1 / 2 : ℝ)))
    (h : ‖X - N * (π / z) ^ (1 / 2 : ℂ)‖ ≤
      k * 2 ^ (-(1 / 2 : ℝ)) / 4 * ((1 / z.re) ^ (3 / 2 : ℝ) * (√π / 2))) :
    ‖X / (N * (π / z) ^ (1 / 2 : ℂ)) - 1‖ ≤ k * (1 / (4 * ‖z‖)) := by
  have ht : 0 < ‖z‖ := by
    have : z ≠ 0 := fun h0 ↦ by simp [h0] at hx
    exact norm_pos_iff.2 this
  have hNL : ‖N * (π / z) ^ (1 / 2 : ℂ)‖ = 2 ^ (-(1 / 2 : ℝ)) * √(π / ‖z‖) := by
    rw [norm_mul, hN, norm_lead]
  have hpos : 0 < ‖N * (π / z) ^ (1 / 2 : ℂ)‖ := by
    rw [hNL]; have := Real.pi_pos; positivity
  have hne : N * (π / z) ^ (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.1 hpos
  rw [show X / (N * (π / z) ^ (1 / 2 : ℂ)) - 1 =
    (X - N * (π / z) ^ (1 / 2 : ℂ)) / (N * (π / z) ^ (1 / 2 : ℂ)) by rw [sub_div, div_self hne],
    norm_div, div_le_iff₀ hpos, hNL]
  refine h.trans ?_
  have hrb := rpow_bound hx ht h2x
  have hs : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc _ ≤ k * 2 ^ (-(1 / 2 : ℝ)) / 4 * (√(π / ‖z‖) * (1 / ‖z‖)) := by gcongr
    _ = _ := by field_simp

end Zalcman.Large

namespace Zalcman

open Large

local notation "π" => Real.pi

/-- `D z > 0` for `|z| ≥ 6`, `0 ≤ Im z ≤ Re z`. -/
theorem D_pos_large (hrep : LaplaceRep) (z : ℂ) (hy : 0 ≤ z.im) (hyx : z.im ≤ z.re) (h : 6 ≤ ‖z‖) :
    0 < D z := by
  have tpos : 0 < ‖z‖ := by linarith
  have hnorm2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : 0 < z.re := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2x : ‖z‖ ^ 2 ≤ 2 * z.re ^ 2 := by nlinarith
  obtain ⟨h0, h1⟩ := hrep z hx
  have hcI : I = I ∨ I = -I := Or.inl rfl
  have hcI' : -I = I ∨ -I = -I := Or.inr rfl
  -- the four integrals in the form of `remainder`
  have eIm : (∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) =
      ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * gf (-I) v := by
    congr 1; funext v; rw [gf, show (v : ℂ) + 2 * -I = (v : ℂ) - 2 * I by ring]
  have eKp : (∫ v in Ioi (0 : ℝ), exp (-z * v) * ((v : ℂ) + I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) =
      ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * hf I v := by
    congr 1; funext v; rw [hf, gf]; ring
  have eKm : (∫ v in Ioi (0 : ℝ), exp (-z * v) * ((v : ℂ) - I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) =
      ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * hf (-I) v := by
    congr 1; funext v; rw [hf, gf, show (v : ℂ) + 2 * -I = (v : ℂ) - 2 * I by ring]; ring
  rw [eIm] at h0
  rw [eKp, eKm] at h1
  change J0 z = I / (π : ℂ) * (exp (-I * z) * (∫ v in Ioi (0 : ℝ),
    exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * gf I v) - exp (I * z) * _) at h0
  set Ip := ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * gf I v
  set Im := ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * gf (-I) v
  set Kp := ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * hf I v
  set Km := ∫ v in Ioi (0 : ℝ), exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * hf (-I) v
  set L := (π / z) ^ (1 / 2 : ℂ) with hL_def
  -- values at `v = 0`
  have hh : ∀ c : ℂ, hf c 0 = c * gf c 0 := fun c ↦ by simp [hf]
  have nh : ∀ c : ℂ, (c = I ∨ c = -I) → ‖hf c 0‖ = 2 ^ (-(1 / 2 : ℝ)) := fun c hc ↦ by
    rw [hh, norm_mul, norm_gf_zero hc]; rcases hc with rfl | rfl <;> simp
  -- relative errors
  have hP := rel_err hx h2x zero_le_one (norm_gf_zero hcI)
    (X := Ip) (by rw [one_mul]; exact remainder hx (continuous_gf hcI) (lip_g hcI))
  have hQ := rel_err hx h2x zero_le_one (norm_gf_zero hcI')
    (X := Im) (by rw [one_mul]; exact remainder hx (continuous_gf hcI') (lip_g hcI'))
  have hP' := rel_err hx h2x (by norm_num : (0 : ℝ) ≤ 3) (nh I hcI)
    (X := Kp) (remainder hx (continuous_hf hcI) (lip_h hcI))
  have hQ' := rel_err hx h2x (by norm_num : (0 : ℝ) ≤ 3) (nh (-I) hcI')
    (X := Km) (remainder hx (continuous_hf hcI') (lip_h hcI'))
  rw [one_mul] at hP hQ
  -- normalise: `J₀ = (i/π) (αP - βQ)`, `J₁ = (i/π) i (αP' + βQ')`
  have hs2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
  have hspos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hLn : ‖L‖ = √(π / ‖z‖) := norm_lead z
  have hL2 : ‖L‖ ^ 2 = π / ‖z‖ := by rw [hLn, Real.sq_sqrt (by positivity)]
  have hLpos : 0 < ‖L‖ := by rw [hLn]; have := Real.pi_pos; positivity
  have ne : ∀ N : ℂ, ‖N‖ = 2 ^ (-(1 / 2 : ℝ)) → N * L ≠ 0 := fun N hN ↦ by
    rw [← norm_pos_iff, norm_mul, hN]; positivity
  have nA := ne _ (norm_gf_zero hcI)
  have nB := ne _ (norm_gf_zero hcI')
  have nA' := ne _ (nh I hcI)
  have nB' := ne _ (nh (-I) hcI')
  set α := exp (-I * z) * (gf I 0 * L) with hα_def
  set β := exp (I * z) * (gf (-I) 0 * L) with hβ_def
  set P := Ip / (gf I 0 * L) with hPd
  set Q := Im / (gf (-I) 0 * L) with hQd
  set P' := Kp / (hf I 0 * L) with hP'd
  set Q' := Km / (hf (-I) 0 * L) with hQ'd
  have eP : exp (-I * z) * Ip = α * P := by
    rw [hα_def, hPd]; field_simp; rw [mul_assoc, mul_div_cancel_right₀ _ nA]
  have eQ : exp (I * z) * Im = β * Q := by
    rw [hβ_def, hQd]; field_simp; rw [mul_assoc, mul_div_cancel_right₀ _ nB]
  have eP' : exp (-I * z) * Kp = I * (α * P') := by
    rw [hα_def, hP'd, hh]; field_simp; rw [mul_assoc, mul_div_cancel_right₀ _ nA]
  have eQ' : exp (I * z) * Km = -I * (β * Q') := by
    rw [hβ_def, hQ'd, hh]; field_simp; rw [mul_assoc, mul_div_cancel_right₀ _ nB]
  set W := α * P - β * Q with hW
  set V := α * P' + β * Q' with hV
  have hJ0 : J0 z = I / (π : ℂ) * W := by rw [h0, eP, eQ]
  have hJ1 : J1 z = I / (π : ℂ) * (I * V) := by rw [h1, eP', eQ']; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hnJ0 : ‖J0 z‖ ^ 2 = ‖W‖ ^ 2 / π ^ 2 := by
    rw [hJ0, norm_mul, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring
  have hcross : z * J1 z * (starRingEnd ℂ) (J0 z) = I * z * V * (starRingEnd ℂ) W / ((π ^ 2 : ℝ) : ℂ) := by
    rw [hJ0, hJ1]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination (-I * z * V * (starRingEnd ℂ) W / (π : ℂ) ^ 2) * I_mul_I
  -- the norms of `α` and `β`
  have hey : ‖exp (-I * z)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hey' : ‖exp (I * z)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have hnα : ‖α‖ = Real.exp z.im * (2 ^ (-(1 / 2 : ℝ)) * ‖L‖) := by
    rw [hα_def, norm_mul, norm_mul, hey, norm_gf_zero hcI]
  have hnβ : ‖β‖ = Real.exp (-z.im) * (2 ^ (-(1 / 2 : ℝ)) * ‖L‖) := by
    rw [hβ_def, norm_mul, norm_mul, hey', norm_gf_zero hcI']
  have hexp2 : ∀ u : ℝ, Real.exp u ^ 2 = Real.exp (2 * u) := fun u ↦ by
    rw [← Real.exp_nat_mul]; norm_num
  have hα2 : ‖α‖ ^ 2 = Real.exp (2 * z.im) * (π / (2 * ‖z‖)) := by
    rw [hnα, mul_pow, mul_pow, hexp2, hs2, hL2]; field_simp
  have hβ2 : ‖β‖ ^ 2 = Real.exp (-2 * z.im) * (π / (2 * ‖z‖)) := by
    rw [hnβ, mul_pow, mul_pow, hexp2, hs2, hL2]; field_simp
  have hαβ : ‖α‖ * ‖β‖ = π / (2 * ‖z‖) := by
    rw [hnα, hnβ]
    have : Real.exp z.im * Real.exp (-z.im) = 1 := by rw [← Real.exp_add]; simp
    calc _ = Real.exp z.im * Real.exp (-z.im) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * ‖L‖ ^ 2 := by ring
      _ = _ := by rw [this, hs2, hL2]; field_simp
  have hb := bracket_lt z α β P Q P' Q' hy h hα2 hβ2 hαβ hP hQ hP' hQ'
  rw [D, hnJ0, hcross, Complex.div_ofReal_re]
  have hπ2 : 0 < π ^ 2 := by positivity
  rw [sub_sub, ← add_div, sub_pos, div_lt_one hπ2]
  exact hb

end Zalcman
