module

public import Zalcman.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Laplace representation of `J₀` and `J₁`

For `Re z > 0`, `J₀` and `J₁` are Laplace integrals along the rays `u = ±1 + iv`, `v > 0`
(`laplaceRep'`). The proof:

1. Bessel's integral from the power series, integrating `e^{iz sin φ} = Σ (iz sin φ)^m / m!`
   termwise against the moments `∫_{-π/2}^{π/2} sin^m` (`integral_exp_sin`,
   `integral_sin_mul_exp_sin`).
2. `u = sin φ` turns it into `∫_{-1}^{1} (a + b u) e^{izu} (1 - u²)^{-1/2} du`
   (`integral_kern_segment`).
3. Cauchy's theorem on the rectangles `[-1, 1] × [V⁻¹, V]`, then `V → ∞`: dominated convergence
   on the bottom edge, an `e^{-xV}` bound on the top edge (`integral_kern_contour`).
4. On the rays, `1 - u² = v (v ± 2i)`, and the principal power splits off the factor `v > 0`
   (`kern_left`, `kern_right`).

`LaplaceRep` in `Defs.lean` cannot be proved as written: `exp (-I * z) * ∫ v in s, F v - G`
parses as `exp (-I * z) * ∫ v in s, (F v - G)`, so the second integral lands inside the first.
`LaplaceRep'` is the same statement with each integral parenthesized.
-/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace Zalcman.Laplace

local notation "π" => Real.pi

/-! ### Moments of `sin` on `[-π/2, π/2]` -/

theorem integral_sin_pow_add_two' (n : ℕ) :
    ∫ φ in -(π / 2)..π / 2, Real.sin φ ^ (n + 2) =
      (n + 1) / (n + 2) * ∫ φ in -(π / 2)..π / 2, Real.sin φ ^ n := by
  rw [integral_sin_pow]; simp [Real.cos_neg, Real.cos_pi_div_two]

theorem integral_sin_pow_even' (k : ℕ) :
    ∫ φ in -(π / 2)..π / 2, Real.sin φ ^ (2 * k) =
      π * (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_sin_pow_add_two', ih,
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * k),
      Nat.factorial_succ k]
    push_cast
    field_simp
    ring

theorem integral_sin_pow_odd' (k : ℕ) :
    ∫ φ in -(π / 2)..π / 2, Real.sin φ ^ (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [integral_sin, Real.cos_neg, Real.cos_pi_div_two]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, integral_sin_pow_add_two', ih, mul_zero]

/-! ### Bessel's integral -/

/-- Termwise integration of `sinⁿ φ · e^{iz sin φ}` over `[-π/2, π/2]`. -/
theorem hasSum_moment (z : ℂ) (n : ℕ) :
    HasSum (fun m : ℕ ↦ (I * z) ^ m / m.factorial *
        ((∫ φ in -(π / 2)..π / 2, Real.sin φ ^ (m + n) : ℝ) : ℂ))
      (∫ φ in -(π / 2)..π / 2, (Real.sin φ : ℂ) ^ n * Complex.exp (I * z * Real.sin φ)) := by
  have hF : ∀ m : ℕ, (∫ φ in -(π / 2)..π / 2,
      (I * z) ^ m / m.factorial * ((Real.sin φ ^ (m + n) : ℝ) : ℂ)) =
      (I * z) ^ m / m.factorial * ((∫ φ in -(π / 2)..π / 2, Real.sin φ ^ (m + n) : ℝ) : ℂ) :=
    fun m ↦ by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  simp_rw [← hF]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ ↦ ‖z‖ ^ m / m.factorial) (fun m ↦ (by fun_prop :
      Continuous fun φ : ℝ ↦ (I * z) ^ m / m.factorial * ((Real.sin φ ^ (m + n) : ℝ) : ℂ)).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun φ _ ↦ ?_) (ae_of_all _ fun φ _ ↦ Real.summable_pow_div_factorial ‖z‖)
    intervalIntegrable_const (ae_of_all _ fun φ _ ↦ ?_)
  · rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
      Complex.norm_real, norm_pow, Real.norm_eq_abs]
    have : |Real.sin φ| ^ (m + n) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    calc _ ≤ ‖z‖ ^ m / m.factorial * 1 := by gcongr
      _ = _ := mul_one _
  · have := (NormedSpace.expSeries_div_hasSum_exp (I * z * Real.sin φ)).mul_left
      ((Real.sin φ : ℂ) ^ n)
    rw [← Complex.exp_eq_exp_ℂ] at this
    convert this using 1
    funext m
    push_cast
    ring

/-- Bessel's integral for `J₀`: `π J₀(z) = ∫_{-π/2}^{π/2} e^{iz sin φ} dφ`. -/
theorem integral_exp_sin (z : ℂ) :
    ∫ φ in -(π / 2)..π / 2, Complex.exp (I * z * Real.sin φ) = π * J0 z := by
  have h := hasSum_moment z 0
  simp only [pow_zero, one_mul, add_zero] at h
  refine h.unique ?_
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by simpa using h
  refine (hg.hasSum_iff fun m hm ↦ ?_).1 ?_
  · obtain ⟨k, rfl⟩ : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | h
      · exact absurd ⟨k, by ring⟩ hm
      · exact h
    rw [integral_sin_pow_odd']; simp
  · have := ((CAS.Analysis.SpecialFunctions.Bessel.hasSum_besselJ_nat 0 z).mul_left (π : ℂ))
    simp only [Nat.cast_zero] at this
    convert this using 1
    funext k
    simp only [Function.comp, integral_sin_pow_even']
    have h1 : (I * z) ^ (2 * k) = (-1) ^ k * z ^ (2 * k) := by rw [mul_pow, pow_mul, I_sq]
    have h2 : (z / 2) ^ (2 * k + 0) = z ^ (2 * k) / 4 ^ k := by
      rw [add_zero, div_pow, pow_mul, pow_mul (2 : ℂ)]; norm_num
    have hf : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [h1, h2, zero_add]
    push_cast
    field_simp

/-- Bessel's integral for `J₁`: `π i J₁(z) = ∫_{-π/2}^{π/2} sin φ e^{iz sin φ} dφ`. -/
theorem integral_sin_mul_exp_sin (z : ℂ) :
    ∫ φ in -(π / 2)..π / 2, (Real.sin φ : ℂ) * Complex.exp (I * z * Real.sin φ) =
      π * I * J1 z := by
  have h := hasSum_moment z 1
  simp only [pow_one] at h
  refine h.unique ?_
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by simpa using h
  refine (hg.hasSum_iff fun m hm ↦ ?_).1 ?_
  · obtain ⟨k, rfl⟩ : Even m := by
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
      · exact h
      · exact absurd ⟨k, rfl⟩ hm
    rw [show k + k + 1 = 2 * k + 1 by ring, integral_sin_pow_odd']; simp
  · have := ((CAS.Analysis.SpecialFunctions.Bessel.hasSum_besselJ_nat 1 z).mul_left
      ((π : ℂ) * I))
    simp only [Nat.cast_one] at this
    convert this using 1
    funext k
    simp only [Function.comp, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, integral_sin_pow_even']
    have h1 : (I * z) ^ (2 * k + 1) = (-1) ^ k * I * z ^ (2 * k + 1) := by
      rw [mul_pow, pow_succ I, pow_mul, I_sq]
    have h2 : (z / 2) ^ (2 * k + 1) = z ^ (2 * k + 1) / (2 * 4 ^ k) := by
      rw [div_pow, pow_succ (2 : ℂ), pow_mul]; norm_num; ring
    have hf : ((2 * k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [h1, h2, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ (2 * k + 1),
      show 1 + k = k + 1 by ring, Nat.factorial_succ k]
    push_cast
    field_simp
    ring

/-! ### The kernel `(a + b u) e^{izu} (1 - u²)^{-1/2}` -/

/-- The integrand whose path is moved; `a + b u` is `1` for `J₀` and `-iu` for `J₁`. -/
noncomputable def kern (a b z u : ℂ) : ℂ :=
  (a + b * u) * Complex.exp (I * z * u) * (1 - u ^ 2) ^ (-(1 / 2 : ℂ))

/-- `(c²)^{-1/2} = c⁻¹` for `c ≥ 0`. -/
theorem cpow_neg_half_sq {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) = ((c⁻¹ : ℝ) : ℂ) := by
  rw [show ((c : ℂ)) ^ 2 = ((c ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (sq_nonneg c)]
  congr 1
  rw [Real.rpow_neg (sq_nonneg c), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]

/-- The principal power splits off a positive real factor. -/
theorem ofReal_mul_cpow {v : ℝ} (hv : 0 < v) (w r : ℂ) :
    ((v : ℂ) * w) ^ r = (v : ℂ) ^ r * w ^ r :=
  mul_cpow (by rw [arg_ofReal_of_nonneg hv.le, zero_add]; exact arg_mem_Ioc w) r

/-- `u = sin φ` turns the segment integral into Bessel's integral. -/
theorem integral_kern_segment (a b z : ℂ) :
    ∫ s in (-1 : ℝ)..1, kern a b z s =
      ∫ φ in -(π / 2)..π / 2, (a + b * Real.sin φ) * Complex.exp (I * z * Real.sin φ) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt) Real.injOn_sin (fun s : ℝ ↦ kern a b z s)
  rw [Real.bijOn_sin.image_eq] at h
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, h,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  have hc := Real.cos_pos_of_mem_Ioo hφ
  have hcs : ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 : ℂ) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hq : 1 - (Real.sin φ : ℂ) ^ 2 = (Real.cos φ : ℂ) ^ 2 := by linear_combination -hcs
  have hc' : (Real.cos φ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [kern, abs_of_pos hc, Complex.real_smul, hq, cpow_neg_half_sq hc.le, Complex.ofReal_inv]
  field_simp

/-! ### Analyticity and bounds of the kernel -/

theorem slit_of_re_im {u : ℂ} (h1 : u.re ≠ 0) (h2 : u.im ≠ 0) : 1 - u ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right
  have : (1 - u ^ 2).im = -(2 * u.re * u.im) := by simp [sq]; ring
  rw [this, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2

/-- `1 - u²` avoids `(-∞, 0]` in the open upper half-plane. -/
theorem slit_of_im_pos {u : ℂ} (hu : 0 < u.im) : 1 - u ^ 2 ∈ slitPlane := by
  by_cases h : u.re = 0
  · rw [mem_slitPlane_iff]; left
    have : (1 - u ^ 2).re = 1 - u.re ^ 2 + u.im ^ 2 := by simp [sq]; ring
    rw [this, h]; positivity
  · exact slit_of_re_im h hu.ne'

theorem slit_of_real {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 1 - (s : ℂ) ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have : (1 - (s : ℂ) ^ 2).re = 1 - s ^ 2 := by simp [sq]
  rw [this]; nlinarith [hs.1, hs.2]

theorem differentiableAt_kern (a b z : ℂ) {u : ℂ} (hu : 1 - u ^ 2 ∈ slitPlane) :
    DifferentiableAt ℂ (kern a b z) u :=
  ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ (a + b * u) * Complex.exp (I * z * u)) u).mul
    ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u ^ 2) u).cpow_const hu))

theorem norm_kern (a b z u : ℂ) :
    ‖kern a b z u‖ = ‖a + b * u‖ * Real.exp (-(z * u).im) * ‖1 - u ^ 2‖ ^ (-(1 / 2) : ℝ) := by
  rw [kern, norm_mul, norm_mul, Complex.norm_exp,
    show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    mul_assoc I, I_mul_re]

theorem norm_one_sub_sq (u : ℂ) : ‖1 - u ^ 2‖ = ‖1 - u‖ * ‖1 + u‖ := by
  rw [← norm_mul]; ring_nf

theorem rpow_neg_half_sq {c : ℝ} (hc : 0 ≤ c) : (c ^ 2) ^ (-(1 / 2) : ℝ) = c⁻¹ := by
  rw [Real.rpow_neg (sq_nonneg c), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]

/-- On the rays `c + iv`, `c = ±1`: `|kern| ≤ C (v^{-1/2} + v^{1/2}) e^{-xv}`. -/
theorem norm_kern_ray_le (a b z : ℂ) {c : ℝ} (hc : c ^ 2 = 1) {v : ℝ} (hv : 0 < v) :
    ‖kern a b z (c + v * I)‖ ≤ (‖a‖ + ‖b‖) * Real.exp |z.im| *
      ((v ^ (-(1 / 2) : ℝ) + v ^ (1 / 2 : ℝ)) * Real.exp (-z.re * v)) := by
  have hc1 : |c| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).1 (by rw [sq_abs]; exact hc)
  rw [norm_kern]
  have h1 : ‖a + b * (c + v * I)‖ ≤ (‖a‖ + ‖b‖) * (1 + v) := by
    have : ‖(c : ℂ) + v * I‖ ≤ 1 + v := by
      calc _ ≤ ‖(c : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
        _ = 1 + v := by simp [hc1, abs_of_pos hv]
    calc _ ≤ ‖a‖ + ‖b‖ * ‖(c : ℂ) + v * I‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ * (1 + v) := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : Real.exp (-(z * (c + v * I)).im) ≤ Real.exp |z.im| * Real.exp (-z.re * v) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : (z * (c + v * I)).im = z.im * c + z.re * v := by simp; ring
    rw [this]
    have := neg_abs_le (z.im * c); rw [abs_mul, hc1, mul_one] at this; linarith
  have h3 : ‖1 - ((c : ℂ) + v * I) ^ 2‖ ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_le_rpow_of_nonpos hv _ (by norm_num)
    have he : 1 - ((c : ℂ) + v * I) ^ 2 = (v : ℂ) * (v - 2 * c * I) := by
      have hc' : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
      linear_combination (-1 : ℂ) * hc' - (v : ℂ) ^ 2 * I_sq
    have him : 1 ≤ ‖(v : ℂ) - 2 * c * I‖ := by
      calc (1 : ℝ) ≤ |((v : ℂ) - 2 * c * I).im| := by simp [abs_mul, hc1]
        _ ≤ _ := abs_im_le_norm _
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    nlinarith
  have hv' : v * v ^ (-(1 / 2) : ℝ) = v ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  calc _ ≤ (‖a‖ + ‖b‖) * (1 + v) * (Real.exp |z.im| * Real.exp (-z.re * v)) *
        v ^ (-(1 / 2) : ℝ) := by gcongr
    _ = _ := by rw [← hv']; ring

theorem integrableOn_kern_ray (a b z : ℂ) (hz : 0 < z.re) {c : ℝ} (hc : c ^ 2 = 1) :
    IntegrableOn (fun v : ℝ ↦ kern a b z (c + v * I)) (Ioi 0) := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have i1 : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2) : ℝ) * Real.exp (-z.re * v)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (by norm_num) one_pos hz
    simpa only [Real.rpow_one] using this
  have i2 : IntegrableOn (fun v : ℝ ↦ v ^ (1 / 2 : ℝ) * Real.exp (-z.re * v)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 1) (by norm_num) one_pos hz
    simpa only [Real.rpow_one] using this
  have hg : IntegrableOn (fun v : ℝ ↦ (‖a‖ + ‖b‖) * Real.exp |z.im| *
      ((v ^ (-(1 / 2) : ℝ) + v ^ (1 / 2 : ℝ)) * Real.exp (-z.re * v))) (Ioi 0) := by
    have h3 := (i1.add i2).const_mul ((‖a‖ + ‖b‖) * Real.exp |z.im|)
    refine IntegrableOn.congr_fun (μ := volume) (s := Ioi (0 : ℝ)) h3 (fun v _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  refine hg.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv ↦
    norm_kern_ray_le a b z hc hv))
  refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioi
  have hd := differentiableAt_kern a b z (u := c + v * I)
    (slit_of_re_im (by simpa using hc0) (by simpa using (ne_of_gt hv)))
  exact (hd.continuousAt.comp (f := fun v : ℝ ↦ (c : ℂ) + v * I)
    (by fun_prop)).continuousWithinAt

/-- On the top edge `s + iV`, `V ≥ 1`: `|kern| ≤ 2 C e^{-xV}`. -/
theorem norm_kern_top_le (a b z : ℂ) {V : ℝ} (hV : 1 ≤ V) {s : ℝ} (hs : |s| ≤ 1) :
    ‖kern a b z (s + V * I)‖ ≤ 2 * (‖a‖ + ‖b‖) * Real.exp |z.im| * Real.exp (-z.re * V) := by
  have hV0 : 0 < V := by linarith
  rw [norm_kern]
  have h1 : ‖a + b * (s + V * I)‖ ≤ (‖a‖ + ‖b‖) * (2 * V) := by
    have : ‖(s : ℂ) + V * I‖ ≤ 2 * V := by
      calc _ ≤ ‖(s : ℂ)‖ + ‖(V : ℂ) * I‖ := norm_add_le _ _
        _ = |s| + V := by simp [abs_of_pos hV0]
        _ ≤ _ := by linarith
    calc _ ≤ ‖a‖ + ‖b‖ * ‖(s : ℂ) + V * I‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ * (2 * V) := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : Real.exp (-(z * (s + V * I)).im) ≤ Real.exp |z.im| * Real.exp (-z.re * V) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : (z * (s + V * I)).im = z.im * s + z.re * V := by simp; ring
    rw [this]
    have := neg_abs_le (z.im * s); rw [abs_mul] at this
    nlinarith [abs_nonneg z.im]
  have h3 : ‖1 - ((s : ℂ) + V * I) ^ 2‖ ^ (-(1 / 2) : ℝ) ≤ V⁻¹ := by
    rw [← rpow_neg_half_sq hV0.le]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    rw [norm_one_sub_sq, sq]
    have e1 : V ≤ ‖1 - ((s : ℂ) + V * I)‖ := by
      calc V = |(1 - ((s : ℂ) + V * I)).im| := by simp [abs_of_pos hV0]
        _ ≤ _ := abs_im_le_norm _
    have e2 : V ≤ ‖1 + ((s : ℂ) + V * I)‖ := by
      calc V = |(1 + ((s : ℂ) + V * I)).im| := by simp [abs_of_pos hV0]
        _ ≤ _ := abs_im_le_norm _
    exact mul_le_mul e1 e2 hV0.le (norm_nonneg _)
  calc _ ≤ (‖a‖ + ‖b‖) * (2 * V) * (Real.exp |z.im| * Real.exp (-z.re * V)) * V⁻¹ := by gcongr
    _ = _ := by field_simp

/-- On the segment `s + iδ`, `0 < δ ≤ 1`, `|s| < 1`: `|kern| ≤ C (1 - s²)^{-1/2}`. -/
theorem norm_kern_bottom_le (a b z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ‖kern a b z (s + δ * I)‖ ≤
      (‖a‖ + 2 * ‖b‖) * Real.exp (2 * ‖z‖) * (1 - s ^ 2) ^ (-(1 / 2) : ℝ) := by
  rw [norm_kern]
  have hu : ‖(s : ℂ) + δ * I‖ ≤ 2 := by
    calc _ ≤ ‖(s : ℂ)‖ + ‖(δ : ℂ) * I‖ := norm_add_le _ _
      _ = |s| + δ := by simp [abs_of_pos hδ]
      _ ≤ 2 := by have := abs_lt.2 ⟨hs.1, hs.2⟩; linarith
  have h1 : ‖a + b * (s + δ * I)‖ ≤ ‖a‖ + 2 * ‖b‖ := by
    calc _ ≤ ‖a‖ + ‖b‖ * ‖(s : ℂ) + δ * I‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ _ := by nlinarith [norm_nonneg b]
  have h2 : Real.exp (-(z * (s + δ * I)).im) ≤ Real.exp (2 * ‖z‖) := by
    apply Real.exp_le_exp.2
    calc _ ≤ |(z * (s + δ * I)).im| := neg_le_abs _
      _ ≤ ‖z * (s + δ * I)‖ := abs_im_le_norm _
      _ ≤ _ := by rw [norm_mul]; nlinarith [norm_nonneg z]
  have h3 : ‖1 - ((s : ℂ) + δ * I) ^ 2‖ ^ (-(1 / 2) : ℝ) ≤ (1 - s ^ 2) ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_le_rpow_of_nonpos (by nlinarith [hs.1, hs.2]) _ (by norm_num)
    rw [norm_one_sub_sq]
    have e1 : 1 - s ≤ ‖1 - ((s : ℂ) + δ * I)‖ := by
      calc 1 - s ≤ |(1 - ((s : ℂ) + δ * I)).re| := by
            rw [show (1 - ((s : ℂ) + δ * I)).re = 1 - s by simp]; exact le_abs_self _
        _ ≤ _ := abs_re_le_norm _
    have e2 : 1 + s ≤ ‖1 + ((s : ℂ) + δ * I)‖ := by
      calc 1 + s ≤ |(1 + ((s : ℂ) + δ * I)).re| := by
            rw [show (1 + ((s : ℂ) + δ * I)).re = 1 + s by simp]; exact le_abs_self _
        _ ≤ _ := abs_re_le_norm _
    nlinarith [mul_le_mul e1 e2 (by linarith [hs.1]) (norm_nonneg _), hs.1, hs.2]
  calc _ ≤ (‖a‖ + 2 * ‖b‖) * Real.exp (2 * ‖z‖) * (1 - s ^ 2) ^ (-(1 / 2) : ℝ) := by gcongr
    _ = _ := rfl

/-- `(1 - s²)^{-1/2}` is integrable on `[-1, 1]` (via `s = sin φ`). -/
theorem integrableOn_arcsine_density :
    IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (-(1 / 2) : ℝ)) (Icc (-1) 1) := by
  rw [← Real.bijOn_sin.image_eq, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Icc (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt) Real.injOn_sin,
    integrableOn_Icc_iff_integrableOn_Ioo]
  refine (integrableOn_const (μ := volume) (s := Ioo (-(π / 2)) (π / 2)) (C := (1 : ℝ))
    measure_Ioo_lt_top.ne).congr_fun
    (fun φ hφ ↦ ?_) measurableSet_Ioo
  have hc := Real.cos_pos_of_mem_Ioo hφ
  rw [← Real.cos_sq', rpow_neg_half_sq hc.le, abs_of_pos hc, smul_eq_mul, mul_inv_cancel₀ hc.ne']

/-- For `δ = V⁻¹ → 0`, the segment integrals at height `δ` tend to the one on `[-1, 1]`. -/
theorem tendsto_bottom (a b z : ℂ) :
    Tendsto (fun V : ℝ ↦ ∫ s in (-1 : ℝ)..1, kern a b z (s + (V⁻¹ : ℝ) * I)) atTop
      (𝓝 (∫ s in (-1 : ℝ)..1, kern a b z s)) := by
  have hne : ∀ᵐ s : ℝ, s ≠ 1 := by
    rw [ae_iff]; simp
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ (‖a‖ + 2 * ‖b‖) * Real.exp (2 * ‖z‖) * (1 - s ^ 2) ^ (-(1 / 2) : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with V hV
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
    have hd := differentiableAt_kern a b z (u := s + (V⁻¹ : ℝ) * I)
      (slit_of_im_pos (by simpa using hV))
    exact hd.continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) + (V⁻¹ : ℝ) * I) (by fun_prop)
  · filter_upwards [eventually_ge_atTop 1] with V hV
    filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le (by norm_num)] at hs
    exact norm_kern_bottom_le a b z (by positivity) (inv_le_one_of_one_le₀ hV)
      ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
  · refine IntegrableOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact integrableOn_arcsine_density.const_mul _
  · filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le (by norm_num)] at hs
    have hd := differentiableAt_kern a b z (slit_of_real ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩)
    have ht : Tendsto (fun V : ℝ ↦ (s : ℂ) + (V⁻¹ : ℝ) * I) atTop (𝓝 (s : ℂ)) := by
      have := ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const I
      simpa using this.const_add (s : ℂ)
    exact hd.continuousAt.tendsto.comp ht

/-- The top edge vanishes as `V → ∞`. -/
theorem tendsto_top (a b z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun V : ℝ ↦ ∫ s in (-1 : ℝ)..1, kern a b z (s + V * I)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun V : ℝ ↦ 2 * (‖a‖ + ‖b‖) * Real.exp |z.im| * Real.exp (-z.re * V) *
      |(1 : ℝ) - -1|) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hz))
    simpa [Function.comp_def, neg_mul] using
      (this.const_mul (2 * (‖a‖ + ‖b‖) * Real.exp |z.im|)).mul_const |(1 : ℝ) - -1|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with V hV
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [uIoc_of_le (by norm_num)] at hs
  exact norm_kern_top_le a b z hV (abs_le.2 ⟨hs.1.le, hs.2⟩)

/-- For `g` integrable on `(0, ∞)`, `∫_{V⁻¹}^{V} g → ∫_0^∞ g`. -/
theorem tendsto_integral_inv_self {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun V : ℝ ↦ ∫ v in V⁻¹..V, g v) atTop (𝓝 (∫ v in Ioi (0 : ℝ), g v)) := by
  have heq : ∀ᶠ V : ℝ in atTop,
      ∫ v in Ioi (0 : ℝ), (Ioc V⁻¹ V).indicator g v = ∫ v in V⁻¹..V, g v := by
    filter_upwards [eventually_ge_atTop 1] with V hV
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (fun v (hv : v ∈ Ioc V⁻¹ V) ↦
        show v ∈ Ioi 0 from lt_trans (inv_pos.2 (by linarith)) hv.1),
      intervalIntegral.integral_of_le ((inv_le_one_of_one_le₀ hV).trans hV)]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖g v‖)
    (Eventually.of_forall fun V ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun V ↦ ae_of_all _ fun v ↦ norm_indicator_le_norm_self _ _)
    hg.norm ?_)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max v v⁻¹)] with V hV
  have hv0 : (0 : ℝ) < v := hv
  rw [indicator_of_mem]
  refine ⟨?_, (le_max_left _ _).trans hV.le⟩
  have : v⁻¹ < V := (le_max_right _ _).trans_lt hV
  exact (inv_lt_comm₀ hv0 (by linarith [le_max_left v v⁻¹])).1 this

/-- Moving the path from `[-1, 1]` to the rays `±1 + iv`, `v > 0`. -/
theorem integral_kern_contour (a b z : ℂ) (hz : 0 < z.re) :
    ∫ s in (-1 : ℝ)..1, kern a b z s =
      I * (∫ v in Ioi (0 : ℝ), kern a b z (-1 + v * I)) -
        I * ∫ v in Ioi (0 : ℝ), kern a b z (1 + v * I) := by
  have hL : IntegrableOn (fun v : ℝ ↦ kern a b z (-1 + v * I)) (Ioi 0) := by
    simpa using integrableOn_kern_ray a b z hz (c := -1) (by norm_num)
  have hR : IntegrableOn (fun v : ℝ ↦ kern a b z (1 + v * I)) (Ioi 0) := by
    simpa using integrableOn_kern_ray a b z hz (c := 1) (by norm_num)
  -- Cauchy's theorem on `[-1, 1] × [V⁻¹, V]`.
  have hrect : ∀ᶠ V : ℝ in atTop,
      (∫ s in (-1 : ℝ)..1, kern a b z (s + (V⁻¹ : ℝ) * I)) -
        (∫ s in (-1 : ℝ)..1, kern a b z (s + V * I)) +
        I * (∫ v in V⁻¹..V, kern a b z (1 + v * I)) -
        I * (∫ v in V⁻¹..V, kern a b z (-1 + v * I)) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with V hV
    have hV0 : 0 < V := by linarith
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kern a b z)
      (-1 + (V⁻¹ : ℝ) * I) (1 + V * I) ?_
    · have e1 : (-1 + ((V⁻¹ : ℝ) : ℂ) * I).re = -1 := by simp
      have e2 : (-1 + ((V⁻¹ : ℝ) : ℂ) * I).im = V⁻¹ := by simp
      have e3 : (1 + (V : ℂ) * I).re = 1 := by simp
      have e4 : (1 + (V : ℂ) * I).im = V := by simp
      rw [e1, e2, e3, e4] at h
      simpa only [ofReal_neg, ofReal_one, smul_eq_mul] using h
    · intro u hu
      rw [mem_reProdIm] at hu
      have hlo : min ((-1 + ((V⁻¹ : ℝ) : ℂ) * I).im) ((1 + (V : ℂ) * I).im) ≤ u.im := hu.2.1
      have hpos : 0 < min ((-1 + ((V⁻¹ : ℝ) : ℂ) * I).im) ((1 + (V : ℂ) * I).im) := by
        simp only [add_im, neg_im, one_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
        simp [hV0]
      exact (differentiableAt_kern a b z (slit_of_im_pos (hpos.trans_le hlo))).differentiableWithinAt
  have hlim := (((tendsto_bottom a b z).sub (tendsto_top a b z hz)).add
    ((tendsto_integral_inv_self hR).const_mul I)).sub ((tendsto_integral_inv_self hL).const_mul I)
  have h0 := tendsto_nhds_unique (hlim.congr' hrect) tendsto_const_nhds
  linear_combination h0

theorem kern_left (a b z : ℂ) {v : ℝ} (hv : 0 < v) :
    kern a b z (-1 + v * I) = Complex.exp (-I * z) *
      (Complex.exp (-z * v) * (a + b * (-1 + v * I)) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) := by
  have he : Complex.exp (I * z * (-1 + v * I)) = Complex.exp (-I * z) * Complex.exp (-z * v) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (z * v) * I_sq
  have hq : 1 - (-1 + (v : ℂ) * I) ^ 2 = (v : ℂ) * ((v : ℂ) + 2 * I) := by
    linear_combination (-(v : ℂ) ^ 2) * I_sq
  rw [kern, he, hq, ofReal_mul_cpow hv]; ring

theorem kern_right (a b z : ℂ) {v : ℝ} (hv : 0 < v) :
    kern a b z (1 + v * I) = Complex.exp (I * z) *
      (Complex.exp (-z * v) * (a + b * (1 + v * I)) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) := by
  have he : Complex.exp (I * z * (1 + v * I)) = Complex.exp (I * z) * Complex.exp (-z * v) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (z * v) * I_sq
  have hq : 1 - (1 + (v : ℂ) * I) ^ 2 = (v : ℂ) * ((v : ℂ) - 2 * I) := by
    linear_combination (-(v : ℂ) ^ 2) * I_sq
  rw [kern, he, hq, ofReal_mul_cpow hv]; ring

/-- `LaplaceRep` with each integral parenthesized. `Defs.lean` writes
`exp (-I * z) * ∫ v in s, F v - exp (I * z) * ∫ v in s, G v`, which Lean parses as
`exp (-I * z) * ∫ v in s, (F v - exp (I * z) * ∫ v in s, G v)`; this is the intended statement. -/
def LaplaceRep' : Prop :=
  ∀ z : ℂ, 0 < z.re →
    J0 z = I / (π : ℂ) *
      ((Complex.exp (-I * z) * ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) -
        Complex.exp (I * z) * ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-z * v) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) ∧
    J1 z = I / (π : ℂ) *
      ((Complex.exp (-I * z) * ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-z * v) * ((v : ℂ) + I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) -
        Complex.exp (I * z) * ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-z * v) * ((v : ℂ) - I) * (v : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ)))

theorem laplaceRep' : LaplaceRep' := by
  intro z hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- Bessel's integral in the `u` variable, with the path moved to the rays.
  have key : ∀ a b : ℂ,
      ∫ φ in -(π / 2)..π / 2, (a + b * Real.sin φ) * Complex.exp (I * z * Real.sin φ) =
        I * (Complex.exp (-I * z) * ∫ v in Ioi (0 : ℝ), Complex.exp (-z * v) *
          (a + b * (-1 + v * I)) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) + 2 * I) ^ (-(1 / 2 : ℂ))) -
        I * (Complex.exp (I * z) * ∫ v in Ioi (0 : ℝ), Complex.exp (-z * v) *
          (a + b * (1 + v * I)) * (v : ℂ) ^ (-(1 / 2 : ℂ)) * ((v : ℂ) - 2 * I) ^ (-(1 / 2 : ℂ))) := by
    intro a b
    rw [← integral_kern_segment, integral_kern_contour a b z hz,
      setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ kern_left a b z hv),
      setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ kern_right a b z hv),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  constructor
  · have h := key 1 0
    simp only [zero_mul, add_zero, mul_one, one_mul, integral_exp_sin] at h
    rw [div_mul_eq_mul_div, eq_div_iff hπ]
    linear_combination h
  · have h := key 0 (-I)
    have hl : ∀ v : ℝ, (0 : ℂ) + -I * (-1 + v * I) = v + I := fun v ↦ by
      linear_combination (-(v : ℂ)) * I_sq
    have hr : ∀ v : ℝ, (0 : ℂ) + -I * (1 + v * I) = v - I := fun v ↦ by
      linear_combination (-(v : ℂ)) * I_sq
    have hs : ∫ φ in -(π / 2)..π / 2, (0 + -I * Real.sin φ) * Complex.exp (I * z * Real.sin φ) =
        π * J1 z := by
      have hφ : ∀ φ : ℝ, (0 + -I * (Real.sin φ : ℂ)) * Complex.exp (I * z * Real.sin φ) =
          -I * ((Real.sin φ : ℂ) * Complex.exp (I * z * Real.sin φ)) := fun φ ↦ by ring
      simp_rw [hφ]
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_exp_sin]
      linear_combination (-(π : ℂ) * J1 z) * I_sq
    simp only [hl, hr, hs] at h
    rw [div_mul_eq_mul_div, eq_div_iff hπ]
    linear_combination h

end Zalcman.Laplace

/-- The Laplace representation of `Defs.lean`. -/
theorem Zalcman.laplaceRep : Zalcman.LaplaceRep := Zalcman.Laplace.laplaceRep'
