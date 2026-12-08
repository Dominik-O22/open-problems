module

public import Zalcman.Middle.Checker

@[expose] public section

/-!
# Soundness of the box checker

`boxCheck_sound`: when `boxCheck N M x0 y0 h` holds, `D z > 0` on the box `|Re z - x0| ≤ h`,
`|Im z - y0| ≤ h`. `cover_sound` lifts it to a quadtree of boxes.

On a box with centre `z0` and `w = z - z0`, `|w| ≤ ρ = 3h/2`:

* `J_n z` is the `N`-term partial sum `S_n z` up to twice the `N`-th term (`besselJ_tail_bound`).
* `S_n (z0 + w) = ∑_j c_j w^j` with `c_j = ∑_k p_k C(m_k, j) z0^(m_k - j)`, `m_k = 2k + n`. The part
  of order `> M` is at most `∑_k |p_k| ((r + ρ)^m_k - ∑_{j ≤ M} C(m_k, j) r^(m_k - j) ρ^j)` for
  `|z0| ≤ r` (`taylor_mono`), the orders `2..M` at most `∑ |c_j| ρ^j`.
* So `J_0 z = a + b w + e`, `J_1 z = c + d w + f` with exact rational `a, b, c, d` and `‖e‖, ‖f‖`
  bounded (`err_bound`); `pert2` bounds `D` below by its value at `z0`, minus the exact linear
  term `Re(w G)`, minus quadratic remainders.
-/

open Complex CAS.Analysis.SpecialFunctions.Bessel Finset

namespace Zalcman.Middle

theorem qpow_eq (q : ℚ) (n : ℕ) : qpow q n = q ^ n := by
  induction n with
  | zero => simp [qpow]
  | succ n ih => rw [qpow, ih, pow_succ]

theorem chooseQ_eq (m j : ℕ) : chooseQ m j = (m.choose j : ℚ) := by
  unfold chooseQ
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

namespace CQ

/-- The complex number with these rational parts. -/
noncomputable def toC (a : CQ) : ℂ := ⟨a.re, a.im⟩

@[simp] theorem toC_re (a : CQ) : (toC a).re = a.re := rfl
@[simp] theorem toC_im (a : CQ) : (toC a).im = a.im := rfl

theorem toC_add (a b : CQ) : toC (a.add b) = toC a + toC b := by
  apply Complex.ext <;> simp [add]

theorem toC_mul (a b : CQ) : toC (a.mul b) = toC a * toC b := by
  apply Complex.ext <;> simp [mul]

theorem toC_conj (a : CQ) : toC a.conj = (starRingEnd ℂ) (toC a) := by
  apply Complex.ext <;> simp [conj]

theorem toC_smul (q : ℚ) (a : CQ) : toC (smul q a) = (q : ℂ) * toC a := by
  apply Complex.ext <;> simp [smul]

theorem toC_pow (z : CQ) (n : ℕ) : toC (z.pow n) = toC z ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [pow]
  | succ n ih => rw [pow, toC_mul, ih, pow_succ]

theorem toC_zero : toC ⟨0, 0⟩ = 0 := by apply Complex.ext <;> simp

theorem norm_toC_le (a : CQ) : ‖toC a‖ ≤ (a.ub : ℝ) := by
  have h : toC a = (a.re : ℝ) + (a.im : ℝ) * I := by apply Complex.ext <;> simp
  rw [h, Complex.norm_add_mul_I, Real.sqrt_le_iff]
  unfold ub
  push_cast
  have h1 := abs_nonneg (a.re : ℝ)
  have h2 := abs_nonneg (a.im : ℝ)
  rw [← sq_abs (a.re : ℝ), ← sq_abs (a.im : ℝ)]
  rcases le_total |(a.re : ℝ)| |(a.im : ℝ)| with hl | hl
  · rw [max_eq_right hl, min_eq_left hl]; constructor <;> nlinarith
  · rw [max_eq_left hl, min_eq_right hl]; constructor <;> nlinarith

end CQ

open CQ

/-- `(x + y)^m` as a binomial sum over any range that contains `0..m`. -/
theorem add_pow_range {R : Type*} [CommSemiring R] (x y : R) (m L : ℕ) (hL : m < L) :
    (x + y) ^ m = ∑ j ∈ range L, (m.choose j : R) * x ^ (m - j) * y ^ j := by
  rw [add_comm, add_pow, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ L))]
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Taylor remainder of a monomial after order `J - 1`, bounded by the same remainder of the
majorant `(r + ρ)^m`. -/
theorem taylor_mono (z0 w : ℂ) (r ρ : ℝ) (hz : ‖z0‖ ≤ r) (hw : ‖w‖ ≤ ρ) (m J : ℕ) :
    ‖(z0 + w) ^ m - ∑ j ∈ range J, (m.choose j : ℂ) * z0 ^ (m - j) * w ^ j‖ ≤
      (r + ρ) ^ m - ∑ j ∈ range J, (m.choose j : ℝ) * r ^ (m - j) * ρ ^ j := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hw
  rw [add_pow_range z0 w m (m + J + 1) (by omega), add_pow_range r ρ m (m + J + 1) (by omega),
    ← Finset.sum_range_add_sum_Ico _ (show J ≤ m + J + 1 by omega),
    ← Finset.sum_range_add_sum_Ico _ (show J ≤ m + J + 1 by omega), add_sub_cancel_left,
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  gcongr

/-- A term of the series of `J_n` is `p_k z^(2k+n)` with the rational coefficient `coef n k`. -/
theorem besselTerm_eq (n k : ℕ) (z : ℂ) :
    besselTerm n z k = (coef n k : ℂ) * z ^ (2 * k + n) := by
  unfold besselTerm coef
  rw [qpow_eq, qpow_eq]
  push_cast
  rw [div_pow]
  field_simp

theorem tcoef_eq (n : ℕ) (z0 : CQ) (j K : ℕ) :
    toC (tcoef n z0 j K) =
      ∑ k ∈ range K, (coef n k : ℂ) * ((2 * k + n).choose j : ℂ) * toC z0 ^ (2 * k + n - j) := by
  induction K with
  | zero => simp [tcoef, toC_zero]
  | succ K ih =>
    rw [tcoef, toC_add, toC_smul, toC_pow, ih, Finset.sum_range_succ, chooseQ_eq]
    push_cast
    ring

theorem tpoly_eq (m : ℕ) (r ρ : ℚ) (J : ℕ) :
    (tpoly m r ρ J : ℝ) = ∑ j ∈ range J, (m.choose j : ℝ) * (r : ℝ) ^ (m - j) * (ρ : ℝ) ^ j := by
  induction J with
  | zero => simp [tpoly]
  | succ J ih =>
    rw [tpoly, Rat.cast_add, ih, Finset.sum_range_succ, chooseQ_eq, qpow_eq, qpow_eq]
    push_cast
    ring

/-- The partial sum of `J_n` at `z0 + w` minus its Taylor polynomial of order `M` at `z0`. -/
theorem partial_taylor (n M : ℕ) (z0 : CQ) (w : ℂ) (r ρ : ℚ) (hz : ‖toC z0‖ ≤ (r : ℝ))
    (hw : ‖w‖ ≤ (ρ : ℝ)) (K : ℕ) :
    ‖∑ k ∈ range K, besselTerm n (toC z0 + w) k -
        ∑ j ∈ range (M + 1), toC (tcoef n z0 j K) * w ^ j‖ ≤ (maj n M r ρ K : ℝ) := by
  induction K with
  | zero => simp [tcoef, toC_zero, maj]
  | succ K ih =>
    have hsplit : ∑ j ∈ range (M + 1), toC (tcoef n z0 j (K + 1)) * w ^ j =
        ∑ j ∈ range (M + 1), toC (tcoef n z0 j K) * w ^ j + (coef n K : ℂ) *
          ∑ j ∈ range (M + 1), ((2 * K + n).choose j : ℂ) * toC z0 ^ (2 * K + n - j) * w ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tcoef, toC_add, toC_smul, toC_pow, chooseQ_eq]
      push_cast
      ring
    rw [Finset.sum_range_succ, hsplit, besselTerm_eq]
    have ht := taylor_mono (toC z0) w r ρ hz hw (2 * K + n) (M + 1)
    have heq : ∑ k ∈ range K, besselTerm n (toC z0 + w) k + (coef n K : ℂ) * (toC z0 + w) ^ (2 * K + n) -
        (∑ j ∈ range (M + 1), toC (tcoef n z0 j K) * w ^ j + (coef n K : ℂ) *
          ∑ j ∈ range (M + 1), ((2 * K + n).choose j : ℂ) * toC z0 ^ (2 * K + n - j) * w ^ j) =
        (∑ k ∈ range K, besselTerm n (toC z0 + w) k -
          ∑ j ∈ range (M + 1), toC (tcoef n z0 j K) * w ^ j) + (coef n K : ℂ) * ((toC z0 + w) ^ (2 * K + n) -
          ∑ j ∈ range (M + 1), ((2 * K + n).choose j : ℂ) * toC z0 ^ (2 * K + n - j) * w ^ j) := by
      ring
    rw [heq, maj, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, tpoly_eq, qpow_eq, Rat.cast_pow,
      Rat.cast_add, Rat.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

/-- The orders `2 ≤ j < J` of the Taylor polynomial. -/
theorem mid_bound (n K : ℕ) (z0 : CQ) (w : ℂ) (ρ : ℚ) (hw : ‖w‖ ≤ (ρ : ℝ)) (J : ℕ) :
    ‖∑ j ∈ range J, (if 2 ≤ j then toC (tcoef n z0 j K) * w ^ j else 0)‖ ≤
      (midTerms n z0 K ρ J : ℝ) := by
  induction J with
  | zero => simp [midTerms]
  | succ J ih =>
    rw [Finset.sum_range_succ, midTerms, Rat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    split_ifs
    · rw [norm_mul, norm_pow, Rat.cast_mul, qpow_eq, Rat.cast_pow]
      exact mul_le_mul (norm_toC_le _) (pow_le_pow_left₀ (norm_nonneg _) hw _)
        (by positivity) ((norm_nonneg _).trans (norm_toC_le _))
    · simp

theorem sum_split (f : ℕ → ℂ) (J : ℕ) (hJ : 2 ≤ J) :
    ∑ j ∈ range J, f j = f 0 + f 1 + ∑ j ∈ range J, (if 2 ≤ j then f j else 0) := by
  induction J, hJ using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]
  | succ J hJ ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [show 2 ≤ J by omega, ite_true]
    ring

/-- The tail of the series of `J_n` on `‖z‖ ≤ R`. -/
theorem tail_bound (n N : ℕ) (z : ℂ) (R : ℚ) (hz : ‖z‖ ≤ (R : ℝ))
    (hN : 2 * (R / 2) ^ 2 ≤ ((N : ℚ) + 1) * (n + N + 1)) :
    ‖besselJ n z - ∑ k ∈ range N, besselTerm n z k‖ ≤
      ((2 * (qpow (R / 2) (2 * N + n) / ((N.factorial : ℚ) * ((n + N).factorial : ℚ))) : ℚ) : ℝ) := by
  have hz2 : ‖z / 2‖ ≤ (R : ℝ) / 2 := by
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hcond : 2 * ‖z / 2‖ ^ 2 ≤ ((N : ℝ) + 1) * (n + N + 1) := by
    have h := (Rat.cast_le (K := ℝ)).2 hN
    push_cast at h
    have := pow_le_pow_left₀ (norm_nonneg _) hz2 2
    linarith
  refine (besselJ_tail_bound n N z hcond).trans ?_
  rw [qpow_eq]
  push_cast
  unfold besselTerm
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, show n + N = N + n by ring]
  gcongr

/-- `J_n (z0 + w) = c_0 + c_1 w + e` with `‖e‖ ≤ errB`. -/
theorem err_bound (n N M : ℕ) (hM : 1 ≤ M) (z0 : CQ) (w : ℂ) (r ρ : ℚ)
    (hz : ‖toC z0‖ ≤ (r : ℝ)) (hw : ‖w‖ ≤ (ρ : ℝ))
    (hN : 2 * ((r + ρ) / 2) ^ 2 ≤ ((N : ℚ) + 1) * (n + N + 1)) :
    ‖besselJ n (toC z0 + w) - toC (tcoef n z0 0 N) - toC (tcoef n z0 1 N) * w‖ ≤
      (errB n N M z0 r ρ : ℝ) := by
  have hzw : ‖toC z0 + w‖ ≤ ((r + ρ : ℚ) : ℝ) := by
    push_cast; exact (norm_add_le _ _).trans (add_le_add hz hw)
  have ht := tail_bound n N (toC z0 + w) (r + ρ) hzw hN
  have hp := partial_taylor n M z0 w r ρ hz hw N
  have hm := mid_bound n N z0 w ρ hw (M + 1)
  have hs := sum_split (fun j ↦ toC (tcoef n z0 j N) * w ^ j) (M + 1) (by omega)
  simp only [pow_zero, mul_one, pow_one] at hs
  have heq : besselJ n (toC z0 + w) - toC (tcoef n z0 0 N) - toC (tcoef n z0 1 N) * w =
      (besselJ n (toC z0 + w) - ∑ k ∈ range N, besselTerm n (toC z0 + w) k) +
      (∑ k ∈ range N, besselTerm n (toC z0 + w) k -
        ∑ j ∈ range (M + 1), toC (tcoef n z0 j N) * w ^ j) +
      ∑ j ∈ range (M + 1), (if 2 ≤ j then toC (tcoef n z0 j N) * w ^ j else 0) := by
    rw [hs]; ring
  rw [heq, errB, Rat.cast_add, Rat.cast_add]
  refine (norm_add₃_le).trans ?_
  linarith

/-- The perturbation bound: `D` at `z0 + w`, with `J_0 = a + b w + e`, `J_1 = c + d w + f`, is at
least its value at `z0` minus the linear term `Re(w G)` minus quadratic remainders. -/
theorem pert2 (a b c d z0 w e f : ℂ) (na nb nc nd r ρ ε0 ε1 : ℝ)
    (ha : ‖a‖ ≤ na) (hb : ‖b‖ ≤ nb) (hc : ‖c‖ ≤ nc) (hd : ‖d‖ ≤ nd) (hz : ‖z0‖ ≤ r)
    (hw : ‖w‖ ≤ ρ) (he : ‖e‖ ≤ ε0) (hf : ‖f‖ ≤ ε1) :
    1 - ‖a‖ ^ 2 - (z0 * c * (starRingEnd ℂ) a).re -
        (w * (2 * b * (starRingEnd ℂ) a + c * (starRingEnd ℂ) a + z0 * d * (starRingEnd ℂ) a +
          (starRingEnd ℂ) (z0 * c) * b)).re -
        (2 * na * ε0 + (nb * ρ + ε0) * (nb * ρ + ε0) + r * nc * ε0 + r * ε1 * na +
          r * (nd * ρ + ε1) * (nb * ρ + ε0) + ρ * nc * (nb * ρ + ε0) + ρ * (nd * ρ + ε1) * na +
          ρ * (nd * ρ + ε1) * (nb * ρ + ε0)) ≤
      1 - ‖a + b * w + e‖ ^ 2 - ((z0 + w) * (c + d * w + f) * (starRingEnd ℂ) (a + b * w + e)).re := by
  set E := b * w + e with hE
  set F := d * w + f with hF
  have hEn : ‖E‖ ≤ nb * ρ + ε0 := by
    rw [hE]; refine (norm_add_le _ _).trans (add_le_add ?_ he)
    rw [norm_mul]; exact mul_le_mul hb hw (norm_nonneg _) ((norm_nonneg _).trans hb)
  have hFn : ‖F‖ ≤ nd * ρ + ε1 := by
    rw [hF]; refine (norm_add_le _ _).trans (add_le_add ?_ hf)
    rw [norm_mul]; exact mul_le_mul hd hw (norm_nonneg _) ((norm_nonneg _).trans hd)
  set X := 2 * e * (starRingEnd ℂ) a + z0 * c * (starRingEnd ℂ) e + z0 * f * (starRingEnd ℂ) a +
    z0 * F * (starRingEnd ℂ) E + w * c * (starRingEnd ℂ) E + w * F * (starRingEnd ℂ) a +
    w * F * (starRingEnd ℂ) E with hX
  have hid : 1 - ‖a + b * w + e‖ ^ 2 -
      ((z0 + w) * (c + d * w + f) * (starRingEnd ℂ) (a + b * w + e)).re =
      1 - ‖a‖ ^ 2 - (z0 * c * (starRingEnd ℂ) a).re -
        (w * (2 * b * (starRingEnd ℂ) a + c * (starRingEnd ℂ) a + z0 * d * (starRingEnd ℂ) a +
          (starRingEnd ℂ) (z0 * c) * b)).re - ‖E‖ ^ 2 - X.re := by
    rw [hX, hE, hF]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, map_add, map_mul]
    ring
  have h0a : 0 ≤ ‖a‖ := norm_nonneg _
  have h0c : 0 ≤ ‖c‖ := norm_nonneg _
  have h0e : 0 ≤ ‖e‖ := norm_nonneg _
  have h0f : 0 ≤ ‖f‖ := norm_nonneg _
  have h0z : 0 ≤ ‖z0‖ := norm_nonneg _
  have h0w : 0 ≤ ‖w‖ := norm_nonneg _
  have h0E : 0 ≤ ‖E‖ := norm_nonneg _
  have h0F : 0 ≤ ‖F‖ := norm_nonneg _
  have hXn0 : ‖X‖ ≤ 2 * ‖e‖ * ‖a‖ + ‖z0‖ * ‖c‖ * ‖e‖ + ‖z0‖ * ‖f‖ * ‖a‖ + ‖z0‖ * ‖F‖ * ‖E‖ +
      ‖w‖ * ‖c‖ * ‖E‖ + ‖w‖ * ‖F‖ * ‖a‖ + ‖w‖ * ‖F‖ * ‖E‖ := by
    rw [hX]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by simp)))
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by simp)))
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by simp)))
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by simp)))
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by simp)))
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by simp)) (le_of_eq (by simp)))
  have p3 : ∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z → x * y * z ≤ X * Y * Z :=
    fun x y z X Y Z hx hy hz hX hY hZ ↦
      mul_le_mul (mul_le_mul hX hY hy (hx.trans hX)) hZ hz (mul_nonneg (hx.trans hX) (hy.trans hY))
  have t1 := p3 _ _ _ _ _ _ zero_le_two h0e h0a le_rfl he ha
  have t2 := p3 _ _ _ _ _ _ h0z h0c h0e hz hc he
  have t3 := p3 _ _ _ _ _ _ h0z h0f h0a hz hf ha
  have t4 := p3 _ _ _ _ _ _ h0z h0F h0E hz hFn hEn
  have t5 := p3 _ _ _ _ _ _ h0w h0c h0E hw hc hEn
  have t6 := p3 _ _ _ _ _ _ h0w h0F h0a hw hFn ha
  have t7 := p3 _ _ _ _ _ _ h0w h0F h0E hw hFn hEn
  have hXn : ‖X‖ ≤ 2 * na * ε0 + r * nc * ε0 + r * ε1 * na + r * (nd * ρ + ε1) * (nb * ρ + ε0) +
      ρ * nc * (nb * ρ + ε0) + ρ * (nd * ρ + ε1) * na + ρ * (nd * ρ + ε1) * (nb * ρ + ε0) := by
    nlinarith
  have hXre := Complex.re_le_norm X
  have hXre' : -‖X‖ ≤ X.re := by
    have := Complex.abs_re_le_norm X
    linarith [neg_abs_le X.re]
  have hE2 : ‖E‖ ^ 2 ≤ (nb * ρ + ε0) * (nb * ρ + ε0) := by
    rw [sq]; exact mul_le_mul hEn hEn h0E (h0E.trans hEn)
  rw [hid]
  linarith

/-- The linear term on a square box. -/
theorem re_mul_le (w G : ℂ) (h : ℝ) (hx : |w.re| ≤ h) (hy : |w.im| ≤ h) :
    (w * G).re ≤ (|G.re| + |G.im|) * h := by
  rw [Complex.mul_re]
  have h1 : w.re * G.re ≤ |G.re| * h := by
    calc w.re * G.re ≤ |w.re * G.re| := le_abs_self _
      _ = |w.re| * |G.re| := abs_mul _ _
      _ ≤ h * |G.re| := by gcongr
      _ = |G.re| * h := mul_comm _ _
  have h2 : -(w.im * G.im) ≤ |G.im| * h := by
    calc -(w.im * G.im) ≤ |w.im * G.im| := neg_le_abs _
      _ = |w.im| * |G.im| := abs_mul _ _
      _ ≤ h * |G.im| := by gcongr
      _ = |G.im| * h := mul_comm _ _
  linarith

/-- Soundness of `boxCheck`: `D > 0` on the box. -/
theorem boxCheck_sound (N M : ℕ) (x0 y0 h : ℚ) (hc : boxCheck N M x0 y0 h = true) (z : ℂ)
    (hx : |z.re - x0| ≤ h) (hy : |z.im - y0| ≤ h) : 0 < D z := by
  simp only [boxCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hM, hh⟩, hN⟩, hpos⟩ := hc
  obtain ⟨z0, hz0⟩ : ∃ q : CQ, q = ⟨x0, y0⟩ := ⟨_, rfl⟩
  set w : ℂ := z - toC z0 with hwdef
  have hwre : w.re = z.re - x0 := by simp [hwdef, hz0]
  have hwim : w.im = z.im - y0 := by simp [hwdef, hz0]
  have hzw : toC z0 + w = z := by rw [hwdef]; ring
  have hz := norm_toC_le z0
  have hhR : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hw : ‖w‖ ≤ ((3 * h / 2 : ℚ) : ℝ) := by
    have h1 := abs_le.1 (hwre ▸ hx)
    have h2 := abs_le.1 (hwim ▸ hy)
    have hsq : ‖w‖ ^ 2 ≤ ((3 * h / 2 : ℚ) : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by push_cast; positivity) two_ne_zero).1 hsq
  rw [← hz0] at hN
  have hN0 : 2 * ((z0.ub + 3 * h / 2) / 2) ^ 2 ≤ ((N : ℚ) + 1) * (((0 : ℕ) : ℚ) + N + 1) := by
    simpa using hN
  have hN1 : 2 * ((z0.ub + 3 * h / 2) / 2) ^ 2 ≤ ((N : ℚ) + 1) * (((1 : ℕ) : ℚ) + N + 1) := by
    push_cast; nlinarith
  have e0 := err_bound 0 N M hM z0 w _ _ hz hw hN0
  have e1 := err_bound 1 N M hM z0 w _ _ hz hw hN1
  rw [hzw, Nat.cast_zero] at e0
  rw [hzw, Nat.cast_one] at e1
  set a := tcoef 0 z0 0 N with ha
  set b := tcoef 0 z0 1 N with hb
  set c := tcoef 1 z0 0 N with hc
  set d := tcoef 1 z0 1 N with hd
  have key := pert2 (toC a) (toC b) (toC c) (toC d) (toC z0) w
    (besselJ 0 z - toC a - toC b * w) (besselJ 1 z - toC c - toC d * w) a.ub b.ub c.ub d.ub z0.ub
    ((3 * h / 2 : ℚ) : ℝ) (errB 0 N M z0 z0.ub (3 * h / 2)) (errB 1 N M z0 z0.ub (3 * h / 2))
    (norm_toC_le a) (norm_toC_le b) (norm_toC_le c) (norm_toC_le d) hz hw e0 e1
  have hA : toC a + toC b * w + (besselJ 0 z - toC a - toC b * w) = besselJ 0 z := by ring
  have hB : toC c + toC d * w + (besselJ 1 z - toC c - toC d * w) = besselJ 1 z := by ring
  rw [hA, hB, hzw] at key
  set G : CQ := (((CQ.smul 2 b).mul a.conj).add (c.mul a.conj)).add
    (((z0.mul d).mul a.conj).add ((z0.mul c).conj.mul b)) with hG
  have hGC : toC G = 2 * toC b * (starRingEnd ℂ) (toC a) + toC c * (starRingEnd ℂ) (toC a) +
      toC z0 * toC d * (starRingEnd ℂ) (toC a) + (starRingEnd ℂ) (toC z0 * toC c) * toC b := by
    rw [hG]
    simp only [toC_add, toC_mul, toC_conj, toC_smul]
    push_cast
    ring
  have hlin := re_mul_le w (toC G) h (by rw [hwre]; exact hx) (by rw [hwim]; exact hy)
  rw [hGC] at hlin
  have hF0 : (1 - ‖toC a‖ ^ 2 - (toC z0 * toC c * (starRingEnd ℂ) (toC a)).re : ℝ) =
      ((1 - (a.re * a.re + a.im * a.im) - ((z0.mul c).mul a.conj).re : ℚ) : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← toC_conj, ← toC_mul, ← toC_mul, toC_re]
    push_cast
    simp
  have hL : (lowerB N M x0 y0 h : ℝ) =
      ((1 - (a.re * a.re + a.im * a.im) - ((z0.mul c).mul a.conj).re : ℚ) : ℝ) -
        (|((G.re : ℚ) : ℝ)| + |((G.im : ℚ) : ℝ)|) * h -
        ((2 * a.ub * errB 0 N M z0 z0.ub (3 * h / 2) +
          (b.ub * (3 * h / 2) + errB 0 N M z0 z0.ub (3 * h / 2)) *
            (b.ub * (3 * h / 2) + errB 0 N M z0 z0.ub (3 * h / 2)) +
          z0.ub * c.ub * errB 0 N M z0 z0.ub (3 * h / 2) +
          z0.ub * errB 1 N M z0 z0.ub (3 * h / 2) * a.ub +
          z0.ub * (d.ub * (3 * h / 2) + errB 1 N M z0 z0.ub (3 * h / 2)) *
            (b.ub * (3 * h / 2) + errB 0 N M z0 z0.ub (3 * h / 2)) +
          3 * h / 2 * c.ub * (b.ub * (3 * h / 2) + errB 0 N M z0 z0.ub (3 * h / 2)) +
          3 * h / 2 * (d.ub * (3 * h / 2) + errB 1 N M z0 z0.ub (3 * h / 2)) * a.ub +
          3 * h / 2 * (d.ub * (3 * h / 2) + errB 1 N M z0 z0.ub (3 * h / 2)) *
            (b.ub * (3 * h / 2) + errB 0 N M z0 z0.ub (3 * h / 2)) : ℚ) : ℝ) := by
    rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_add, ← Rat.cast_mul, ← Rat.cast_sub, ← Rat.cast_sub]
    congr 1
    simp only [lowerB, ← hz0, ← ha, ← hb, ← hc, ← hd, ← hG]
  have hposR : (0 : ℝ) < lowerB N M x0 y0 h := by exact_mod_cast hpos
  rw [hL, ← hF0] at hposR
  have hGre : (toC G).re = ((G.re : ℚ) : ℝ) := toC_re G
  have hGim : (toC G).im = ((G.im : ℚ) : ℝ) := toC_im G
  rw [hGC] at hGre hGim
  rw [hGre, hGim] at hlin
  unfold D J0 J1
  push_cast at key hposR
  linarith

/-- The property that `D_pos_middle` asserts at `z`. -/
def Good (z : ℂ) : Prop := ‖z‖ ≤ 7 / 10 ∨ z.re ≤ z.im ∨ 6 ≤ ‖z‖ ∨ 0 < D z

/-- `Good` on the part of the box `|Re z - x0| ≤ h`, `|Im z - y0| ≤ h` in the closed first quadrant. -/
def GoodBox (x0 y0 h : ℚ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → |z.re - x0| ≤ h → |z.im - y0| ≤ h → Good z

theorem leafOK_sound (N M : ℕ) (x0 y0 h : ℚ) (hc : leafOK N M x0 y0 h = true) :
    GoodBox x0 y0 h := by
  intro z h0x h0y hx hy
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  simp only [leafOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · left
    have h1' := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at h1'
    have : ‖z‖ ^ 2 ≤ (7 / 10) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
  · right; left
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h2'
    linarith
  · right; right; left
    obtain ⟨⟨h3a, h3b⟩, h3c⟩ := h3
    have h3a' := (Rat.cast_le (K := ℝ)).2 h3a
    have h3b' := (Rat.cast_le (K := ℝ)).2 h3b
    have h3c' := (Rat.cast_le (K := ℝ)).2 h3c
    push_cast at h3a' h3b' h3c'
    have : (6 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 this
  · right; right; right
    exact boxCheck_sound N M x0 y0 h h4 z hx hy

/-- A box is good if its four quarters are. -/
theorem goodBox_split (x0 y0 h x1 x2 y1 y2 h2 : ℚ) (hh : h = 2 * h2) (hx1 : x1 = x0 - h2)
    (hx2 : x2 = x0 + h2) (hy1 : y1 = y0 - h2) (hy2 : y2 = y0 + h2) (g1 : GoodBox x1 y1 h2)
    (g2 : GoodBox x1 y2 h2) (g3 : GoodBox x2 y1 h2) (g4 : GoodBox x2 y2 h2) : GoodBox x0 y0 h := by
  intro z h0x h0y hx hy
  subst hh hx1 hx2 hy1 hy2
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  push_cast at hx1 hx2 hy1 hy2 g1 g2 g3 g4 ⊢
  rcases le_total z.re x0 with ha | ha <;> rcases le_total z.im y0 with hb | hb
  · exact g1 z h0x h0y (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  · exact g2 z h0x h0y (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  · exact g3 z h0x h0y (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  · exact g4 z h0x h0y (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)

/-- Soundness of `cover`. -/
theorem cover_sound (N M : ℕ) (t : QT) (x0 y0 h : ℚ) (hc : cover N M t x0 y0 h = true) :
    GoodBox x0 y0 h := by
  induction t generalizing x0 y0 h with
  | leaf => exact leafOK_sound N M x0 y0 h hc
  | node a b c d iha ihb ihc ihd =>
    simp only [cover, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hc
    exact goodBox_split x0 y0 h _ _ _ _ (h / 2) (by ring) rfl rfl rfl rfl
      (iha _ _ _ ha) (ihb _ _ _ hb) (ihc _ _ _ hc) (ihd _ _ _ hd)

end Zalcman.Middle
