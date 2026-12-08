module

public import Zalcman.Basic

@[expose] public section

/-!
# Zalcman's problem: the series of `D`

With `w = z²` and `J₀ z = ∑ a k w^k`, the Cauchy product of the series of `J₀ z`, `conj (J₀ z)` and
`z J₁ z` gives

  `D z = 1 + ∑_N (N - 1) Re P_N`,  `P_N = ∑_{j+k=N} a_j a_k w^j w̄^k`  (`hasSum_D`).

The identity `∑_j C(N,j)² A^j B^(N-j) = ∑_l C(N,l) C(N-l,l) (A+B)^(N-2l) (AB)^l` (`sum_choose_sq_eq`)
turns `Re P_N` into `N!⁻² ∑_l C(N,l) C(N-l,l) (-u/2)^(N-2l) (r/4)^(2l)` with `u = Re z²`, `r = |z|²`
(`re_P`). When `u ≤ 0` every term is `≥ 0`, which gives `D_pos_upper`. For small `|z|` the term
`N = 2` (at least `r²/32`) beats the rest, which gives `D_pos_small`.
-/

open Complex Real ComplexConjugate Finset

namespace Zalcman

/-- `P z N = ∑_{j+k=N} a_j a_k w^j w̄^k` with `w = z²`: the `N`-th Cauchy coefficient of
`J₀ z · conj (J₀ z)`. -/
noncomputable def P (z : ℂ) (N : ℕ) : ℂ :=
  ∑ jk ∈ antidiagonal N, ((a jk.1 : ℂ) * (z ^ 2) ^ jk.1) * ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)

/-- The `(j, k)` and `(k, j)` terms of `P` are conjugate, so their real parts agree. -/
private lemma re_term_swap (z : ℂ) (j k : ℕ) :
    (((a k : ℂ) * (z ^ 2) ^ k) * ((a j : ℂ) * (conj z ^ 2) ^ j)).re =
      (((a j : ℂ) * (z ^ 2) ^ j) * ((a k : ℂ) * (conj z ^ 2) ^ k)).re := by
  rw [← Complex.conj_re]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- The Cauchy coefficient of `z J₁ z · conj (J₀ z)` has real part `-N Re P_N`. -/
private lemma re_R (z : ℂ) (N : ℕ) :
    (∑ jk ∈ antidiagonal N, (-(2 * (jk.1 : ℂ) * a jk.1) * (z ^ 2) ^ jk.1) *
        ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)).re = -(N : ℝ) * (P z N).re := by
  set G : ℕ × ℕ → ℝ := fun jk ↦
    (((a jk.1 : ℂ) * (z ^ 2) ^ jk.1) * ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)).re with hG
  have hterm (jk : ℕ × ℕ) : ((-(2 * (jk.1 : ℂ) * a jk.1) * (z ^ 2) ^ jk.1) *
      ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)).re = -2 * (jk.1 : ℝ) * G jk := by
    rw [hG, show (-(2 * (jk.1 : ℂ) * a jk.1) * (z ^ 2) ^ jk.1) * ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)
      = ((-2 * jk.1 : ℝ) : ℂ) * (((a jk.1 : ℂ) * (z ^ 2) ^ jk.1) *
        ((a jk.2 : ℂ) * (conj z ^ 2) ^ jk.2)) by push_cast; ring, Complex.re_ofReal_mul]
  have hswap : ∑ jk ∈ antidiagonal N, (jk.1 : ℝ) * G jk = ∑ jk ∈ antidiagonal N, (jk.2 : ℝ) * G jk := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun jk _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, hG, re_term_swap]
  have hN : ∑ jk ∈ antidiagonal N, ((jk.1 : ℝ) + jk.2) * G jk = N * ∑ jk ∈ antidiagonal N, G jk := by
    rw [mul_sum]
    refine sum_congr rfl fun jk hjk ↦ ?_
    rw [mem_antidiagonal] at hjk
    rw [← hjk]
    push_cast
    ring
  have hP : (P z N).re = ∑ jk ∈ antidiagonal N, G jk := by simp [P, hG, Complex.re_sum]
  rw [Complex.re_sum]
  simp only [hterm, hP]
  simp only [add_mul, sum_add_distrib] at hN
  rw [show ∑ jk ∈ antidiagonal N, -2 * (jk.1 : ℝ) * G jk =
    -2 * ∑ jk ∈ antidiagonal N, (jk.1 : ℝ) * G jk by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
  linarith

/-- `D z - 1 = ∑_N (N - 1) Re P_N`. -/
theorem hasSum_D (z : ℂ) : HasSum (fun N : ℕ ↦ ((N : ℝ) - 1) * (P z N).re) (D z - 1) := by
  set f : ℕ → ℂ := fun j ↦ (a j : ℂ) * (z ^ 2) ^ j
  set g : ℕ → ℂ := fun k ↦ (a k : ℂ) * (conj z ^ 2) ^ k
  set h : ℕ → ℂ := fun j ↦ -(2 * (j : ℂ) * a j) * (z ^ 2) ^ j
  have hnorm (w : ℂ) : Summable fun j ↦ ‖(a j : ℂ) * w ^ j‖ := by
    simpa [norm_mul, norm_pow, Complex.norm_real] using summable_abs_a ‖w‖ (norm_nonneg w)
  have hf : Summable fun j ↦ ‖f j‖ := hnorm _
  have hg : Summable fun j ↦ ‖g j‖ := hnorm _
  have hh : Summable fun j ↦ ‖h j‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ((hnorm (2 * z ^ 2)).mul_left 2)
    have hj : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self).le
    simp only [h, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Complex.norm_ofNat]
    calc 2 * j * ‖a j‖ * (‖z‖ ^ 2) ^ j ≤ 2 * 2 ^ j * ‖a j‖ * (‖z‖ ^ 2) ^ j := by gcongr
      _ = 2 * (‖a j‖ * (2 * ‖z‖ ^ 2) ^ j) := by rw [mul_pow]; ring
  have hJ0 : HasSum f (J0 z) := hasSum_J0 z
  have hcJ0 : HasSum g (conj (J0 z)) := by rw [← J0_conj]; exact hasSum_J0 _
  have hzJ1 : HasSum h (z * J1 z) := hasSum_zJ1 z
  have hP : HasSum (P z) (J0 z * conj (J0 z)) := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
    rw [hJ0.tsum_eq, hcJ0.tsum_eq] at this
    rw [this]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum
  have hR : HasSum (fun N ↦ ∑ jk ∈ antidiagonal N, h jk.1 * g jk.2) (z * J1 z * conj (J0 z)) := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hh hg
    rw [hzJ1.tsum_eq, hcJ0.tsum_eq] at this
    rw [this]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hh hg).of_norm.hasSum
  have h1 := (Complex.hasSum_re hP).neg.add (Complex.hasSum_re hR).neg
  convert h1 using 1
  · funext N
    simp only [h, g, re_R]
    ring
  · rw [D, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring

open Polynomial in
/-- The polynomial identity `∑_j C(N,j)² A^j B^(N-j) = ∑_l C(N,l) C(N-l,l) (A+B)^(N-2l) (AB)^l`.
Both sides are the coefficient of `X^N` in `((1 + A X)(1 + B X))^N = (1 + X ((A+B) + AB X))^N`. -/
theorem sum_choose_sq_eq (A B : ℂ) (N : ℕ) :
    ∑ j ∈ range (N + 1), ((N.choose j : ℂ) ^ 2 * A ^ j * B ^ (N - j)) =
      ∑ l ∈ range (N + 1), ((N.choose l * (N - l).choose l : ℕ) : ℂ) * (A + B) ^ (N - 2 * l) *
        (A * B) ^ l := by
  have hbin (p s : ℂ) (m t : ℕ) :
      ((C p * X + C s) ^ m).coeff t = s ^ (m - t) * (m.choose t : ℂ) * p ^ t := by
    have : (C p * X + C s) ^ m = ((X + C s) ^ m).comp (C p * X) := by simp [pow_comp]
    rw [this, comp_C_mul_X_coeff, coeff_X_add_C_pow]
  have hpoly : (C A * X + C 1) ^ N * (C B * X + C 1) ^ N =
      (X * (C (A * B) * X + C (A + B)) + C 1) ^ N := by
    rw [← mul_pow]
    congr 1
    simp only [map_mul, map_add, map_one]
    ring
  have hc := congrArg (fun q : ℂ[X] ↦ q.coeff N) hpoly
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hbin] at hc
  rw [add_pow, finsetSum_coeff] at hc
  have hterm (m : ℕ) : (X * (C (A * B) * X + C (A + B))) ^ m * C 1 ^ (N - m) * (N.choose m : ℂ[X]) =
      X ^ m * ((C (A * B) * X + C (A + B)) ^ m * C (N.choose m : ℂ)) := by
    simp only [mul_pow, map_one, one_pow, mul_one, map_natCast]
    ring
  simp only [hterm, coeff_X_pow_mul', coeff_mul_C, hbin] at hc
  calc ∑ j ∈ range (N + 1), (N.choose j : ℂ) ^ 2 * A ^ j * B ^ (N - j)
      = ∑ x ∈ range N.succ, 1 ^ (N - x) * (N.choose x : ℂ) * A ^ x *
          (1 ^ (N - (N - x)) * (N.choose (N - x) : ℂ) * B ^ (N - x)) := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [Nat.choose_symm (Nat.lt_succ_iff.1 (mem_range.1 hj))]
        ring
    _ = _ := hc
    _ = ∑ l ∈ range (N + 1), _ := (sum_range_reflect _ (N + 1)).symm
    _ = _ := by
        refine sum_congr rfl fun l hl ↦ ?_
        have hl : l ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hl)
        rw [show N + 1 - 1 - l = N - l by omega]
        simp only [Nat.sub_le, ↓reduceIte]
        rw [show N - (N - l) = l by omega,
          show N - l - l = N - 2 * l by omega, Nat.choose_symm hl]
        push_cast
        ring

/-- `P_N = (-1/4)^N / N!² ∑_j C(N,j)² w^j w̄^(N-j)`. -/
theorem P_eq (z : ℂ) (N : ℕ) :
    P z N = (((-1 / 4 : ℝ) ^ N / (N.factorial : ℝ) ^ 2 : ℝ) : ℂ) *
      ∑ j ∈ range (N + 1), ((N.choose j : ℂ) ^ 2 * (z ^ 2) ^ j * (conj z ^ 2) ^ (N - j)) := by
  rw [P, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have key : a j * a (N - j) = (-1 / 4) ^ N / (N.factorial : ℝ) ^ 2 * (N.choose j : ℝ) ^ 2 := by
    have h1 : (N.factorial : ℝ) = N.choose j * j.factorial * (N - j).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
    have h2 : (-1 / 4 : ℝ) ^ N = (-1 / 4) ^ j * (-1 / 4) ^ (N - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    have h3 : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    rw [h1, h2, a, a]
    field_simp
  have keyC : (a j : ℂ) * a (N - j) =
      (((-1 / 4 : ℝ) ^ N / (N.factorial : ℝ) ^ 2 : ℝ) : ℂ) * (N.choose j : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, key]
    push_cast
    ring
  linear_combination ((z ^ 2) ^ j * (conj z ^ 2) ^ (N - j)) * keyC

/-- `Re P_N = N!⁻² ∑_l C(N,l) C(N-l,l) (-u/2)^(N-2l) (r/4)^(2l)`, `u = Re z²`, `r = |z|²`. -/
theorem re_P (z : ℂ) (N : ℕ) :
    (P z N).re = ((N.factorial : ℝ) ^ 2)⁻¹ * ∑ l ∈ range (N + 1),
      ((N.choose l * (N - l).choose l : ℕ) : ℝ) * (-(z ^ 2).re / 2) ^ (N - 2 * l) *
        (‖z‖ ^ 2 / 4) ^ (2 * l) := by
  set u := (z ^ 2).re
  set r := ‖z‖ ^ 2
  have hsum : z ^ 2 + conj z ^ 2 = ((2 * u : ℝ) : ℂ) := by
    rw [← map_pow, Complex.add_conj]
  have hprod : z ^ 2 * conj z ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by
    rw [← map_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  rw [P_eq, sum_choose_sq_eq, hsum, hprod]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases hl : 2 * l ≤ N
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left, show -u / 2 = (-1 / 4) * (2 * u) by ring, mul_pow,
      pow_mul (r / 4), show (r / 4) ^ 2 = (-1 / 4) ^ 2 * r ^ 2 by ring, mul_pow, pow_add, pow_mul]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : N - l < l)]
    simp

theorem P_zero (z : ℂ) : P z 0 = 1 := by
  simp [P, a]

/-- The term `N = 2` is at least `|z|⁴ / 32`. -/
theorem re_P_two_ge (z : ℂ) : ‖z‖ ^ 4 / 32 ≤ (P z 2).re := by
  rw [re_P]
  simp [sum_range_succ, Nat.factorial]
  nlinarith [sq_nonneg (z ^ 2).re]

/-- `‖P_N‖ ≤ |z|^(2N) / N!²`. -/
theorem norm_P_le (z : ℂ) (N : ℕ) : ‖P z N‖ ≤ (‖z‖ ^ 2) ^ N / (N.factorial : ℝ) ^ 2 := by
  have hsq : (∑ j ∈ range (N + 1), (N.choose j) ^ 2 : ℕ) ≤ 4 ^ N := by
    calc _ ≤ ∑ j ∈ range (N + 1), N.choose j * 2 ^ N := sum_le_sum fun j _ ↦ by
            rw [sq]; exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow N j)
      _ = 4 ^ N := by rw [← sum_mul, Nat.sum_range_choose, ← mul_pow]; norm_num
  have hsqR : (∑ j ∈ range (N + 1), (N.choose j : ℝ) ^ 2) ≤ 4 ^ N := by exact_mod_cast hsq
  have hc : ‖(((-1 / 4 : ℝ) ^ N / (N.factorial : ℝ) ^ 2 : ℝ) : ℂ)‖ = (4 ^ N)⁻¹ / (N.factorial : ℝ) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_pow, Nat.abs_cast]
    norm_num
    simp only [one_div, inv_pow]
  rw [P_eq, norm_mul, hc]
  calc _ ≤ (4 ^ N)⁻¹ / (N.factorial : ℝ) ^ 2 *
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) ^ 2 * (‖z‖ ^ 2) ^ N := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j hj ↦ ?_))
        have hj : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
        simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_conj]
        rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, show 2 * j + 2 * (N - j) = 2 * N by
          omega]
    _ ≤ (4 ^ N)⁻¹ / (N.factorial : ℝ) ^ 2 * (4 ^ N * (‖z‖ ^ 2) ^ N) := by
        rw [← sum_mul]; gcongr
    _ = _ := by field_simp

/-- `D z = ∑_N (N + 1) Re P_(N+2)`. -/
theorem hasSum_D_two (z : ℂ) :
    HasSum (fun N : ℕ ↦ ((N : ℝ) + 1) * (P z (N + 2)).re) (D z) := by
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_D z)
  convert h using 1
  · funext N
    push_cast
    ring
  · simp [sum_range_succ, P_zero]

/-- `D z = Re P_2 + ∑_N (N + 2) Re P_(N+3)`. -/
theorem hasSum_D_sub (z : ℂ) :
    HasSum (fun N : ℕ ↦ ((N : ℝ) + 2) * (P z (N + 3)).re) (D z - (P z 2).re) := by
  have h := (hasSum_nat_add_iff' 3).2 (hasSum_D z)
  convert h using 1
  · funext N
    push_cast
    ring
  · simp [sum_range_succ, P_zero]
    norm_num
    ring

/-- `18 (N + 2) 10^N ≤ (N + 3)!²`, the factorial decay used for the tail. -/
private lemma fact_bound (N : ℕ) : 18 * (N + 2) * 10 ^ N ≤ ((N + 3).factorial) ^ 2 := by
  induction N with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.factorial_succ]
    have h : 10 * (n + 3) ≤ (n + 3 + 1) ^ 2 * (n + 2) := by nlinarith
    calc 18 * (n + 1 + 2) * 10 ^ (n + 1) = 18 * 10 ^ n * (10 * (n + 3)) := by ring
      _ ≤ 18 * 10 ^ n * ((n + 3 + 1) ^ 2 * (n + 2)) := Nat.mul_le_mul_left _ h
      _ = (n + 3 + 1) ^ 2 * (18 * (n + 2) * 10 ^ n) := by ring
      _ ≤ (n + 3 + 1) ^ 2 * ((n + 3).factorial) ^ 2 := Nat.mul_le_mul_left _ ih
      _ = ((n + 3 + 1) * (n + 3).factorial) ^ 2 := by ring

theorem D_pos_upper (z : ℂ) (h0 : z ≠ 0) (h : |z.re| ≤ |z.im|) : 0 < D z := by
  have hu : 0 ≤ -(z ^ 2).re / 2 := by
    have : z.re ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.re, ← sq_abs z.im]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [sq, Complex.mul_re]
    nlinarith
  have hnn (N : ℕ) : 0 ≤ ((N : ℝ) + 1) * (P z (N + 2)).re := by
    rw [re_P]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun l _ ↦ ?_))
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)) (by positivity)
  have h2 := le_hasSum (hasSum_D_two z) 0 fun N _ ↦ hnn N
  have h3 := re_P_two_ge z
  have h4 : 0 < ‖z‖ := norm_pos_iff.2 h0
  simp only [Nat.cast_zero, zero_add, one_mul] at h2
  have : 0 < ‖z‖ ^ 4 / 32 := by positivity
  linarith

theorem D_pos_small (z : ℂ) (h0 : z ≠ 0) (h : ‖z‖ ≤ 7 / 10) : 0 < D z := by
  obtain ⟨r, hr_def⟩ : ∃ r, ‖z‖ ^ 2 = r := ⟨_, rfl⟩
  have hz : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hr0 : 0 < r := by rw [← hr_def]; positivity
  have hr : r ≤ 1 / 2 := by rw [← hr_def]; nlinarith
  have hterm (N : ℕ) : |((N : ℝ) + 2) * (P z (N + 3)).re| ≤ r ^ 2 / 36 * (1 / 20) ^ N := by
    have hF : (18 * (N + 2) * 10 ^ N : ℝ) ≤ (((N + 3).factorial : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast fact_bound N
    have hFpos : (0 : ℝ) < (((N + 3).factorial : ℕ) : ℝ) ^ 2 := by positivity
    have hrN : r ^ (N + 3) ≤ r ^ 2 * (1 / 2) ^ (N + 1) := by
      rw [show N + 3 = 2 + (N + 1) by omega, pow_add]
      gcongr
    rw [abs_mul, abs_of_pos (by positivity)]
    calc ((N : ℝ) + 2) * |(P z (N + 3)).re| ≤ (N + 2) * ‖P z (N + 3)‖ := by
          gcongr; exact Complex.abs_re_le_norm _
      _ ≤ (N + 2) * (r ^ (N + 3) / (((N + 3).factorial : ℕ) : ℝ) ^ 2) := by
          gcongr; exact hr_def ▸ norm_P_le z (N + 3)
      _ ≤ r ^ 2 / 36 * (1 / 20) ^ N := by
          rw [mul_div_assoc', div_le_iff₀ hFpos]
          calc ((N : ℝ) + 2) * r ^ (N + 3) ≤ (N + 2) * (r ^ 2 * (1 / 2) ^ (N + 1)) := by gcongr
            _ = r ^ 2 / 36 * (1 / 20) ^ N * (18 * (N + 2) * 10 ^ N) := by
                rw [pow_succ (1 / 2 : ℝ) N, show (1 / 2 : ℝ) ^ N = (1 / 20) ^ N * 10 ^ N by
                  rw [← mul_pow]; norm_num]
                ring
            _ ≤ r ^ 2 / 36 * (1 / 20) ^ N * (((N + 3).factorial : ℕ) : ℝ) ^ 2 := by gcongr
  have hg : HasSum (fun N : ℕ ↦ r ^ 2 / 36 * (1 / 20) ^ N) (r ^ 2 / 36 * (1 - 1 / 20)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := hasSum_le (fun N ↦ (neg_le_abs _).trans (hterm N)) (hasSum_D_sub z).neg hg
  have h2 := re_P_two_ge z
  rw [show ‖z‖ ^ 4 = r ^ 2 by rw [← hr_def]; ring] at h2
  have : 0 < r ^ 2 := by positivity
  norm_num at hle
  linarith

end Zalcman
