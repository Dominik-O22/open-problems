module

public import Zalcman.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# Zalcman's problem: Bessel basics

`J₀` and `z J₁` as power series in `w = z²`, the symmetries `J₀(-z) = J₀ z`, `J₁(-z) = -J₁ z`,
`conj (J_n z) = J_n (conj z)`, the invariance of `D` under `z ↦ -z` and `z ↦ conj z`, and
`J₀' = -J₁`.
-/

open Complex Real CAS.Analysis.SpecialFunctions.Bessel

namespace Zalcman

/-- The coefficients of `J₀` as a series in `w = z²`: `a k = (-1/4)^k / k!²`. -/
noncomputable def a (k : ℕ) : ℝ := (-1 / 4) ^ k / (k.factorial : ℝ) ^ 2

/-- `(z/2)^(2k+n) = (z²)^k (z/2)^n / 4^k`, the shape of the Bessel series terms. -/
private lemma half_pow (z : ℂ) (k n : ℕ) :
    (z / 2) ^ (2 * k + n) = (z ^ 2) ^ k * (z / 2) ^ n / 4 ^ k := by
  rw [pow_add, pow_mul, div_pow z 2 2, div_pow]
  norm_num
  ring

/-- `J₀ z = ∑ a k (z²)^k`. -/
theorem hasSum_J0 (z : ℂ) : HasSum (fun k ↦ (a k : ℂ) * (z ^ 2) ^ k) (J0 z) := by
  have h := hasSum_besselJ_nat 0 z
  simp only [Nat.cast_zero, zero_add, add_zero] at h
  convert h using 1
  funext k
  simp only [a]
  push_cast
  rw [pow_mul, div_pow (-1 : ℂ) 4 k, show (z / 2) ^ 2 = z ^ 2 / 4 by ring, div_pow]
  field_simp

/-- The terms of `J₁` against those of `J₀`: `-2 (k+1) a (k+1) z^(2k+1)` is the `k`-th term of `J₁`. -/
private lemma besselTerm_one (z : ℂ) (k : ℕ) :
    besselTerm 1 z k = -(2 * ((k + 1 : ℕ) : ℂ) * (a (k + 1) : ℂ)) * z ^ (2 * k + 1) := by
  simp only [besselTerm, a, half_pow, pow_one]
  rw [Nat.factorial_succ, add_comm 1 k, Nat.factorial_succ]
  push_cast
  rw [div_pow (-1 : ℂ) 4 (k + 1), pow_succ (-1 : ℂ) k, pow_succ (4 : ℂ) k, pow_succ z (2 * k),
    pow_mul]
  field_simp
  ring

/-- `z J₁ z = ∑ -2k a k (z²)^k`. -/
theorem hasSum_zJ1 (z : ℂ) :
    HasSum (fun k : ℕ ↦ -(2 * (k : ℂ) * a k) * (z ^ 2) ^ k) (z * J1 z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, neg_zero,
    sub_zero]
  have h := (hasSum_besselJ_nat 1 z).mul_left z
  simp only [Nat.cast_one] at h
  convert h using 1
  funext k
  have := besselTerm_one z k
  simp only [besselTerm] at this
  rw [this, pow_succ z (2 * k), pow_mul]
  push_cast
  ring

/-- The series of `J_n` has real coefficients, so `J_n` commutes with conjugation. -/
theorem besselJ_nat_conj (n : ℕ) (z : ℂ) :
    besselJ n ((starRingEnd ℂ) z) = (starRingEnd ℂ) (besselJ n z) := by
  refine (hasSum_besselJ_nat n _).unique ?_
  convert (Complex.hasSum_conj'.2 (hasSum_besselJ_nat n z)) using 1
  funext k
  simp [map_div₀, map_pow, show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]

theorem J0_conj (z : ℂ) : J0 ((starRingEnd ℂ) z) = (starRingEnd ℂ) (J0 z) := by
  simpa using besselJ_nat_conj 0 z

theorem J1_conj (z : ℂ) : J1 ((starRingEnd ℂ) z) = (starRingEnd ℂ) (J1 z) := by
  simpa using besselJ_nat_conj 1 z

theorem J0_neg (z : ℂ) : J0 (-z) = J0 z := by
  simpa using besselJ_int_neg 0 z

theorem J1_neg (z : ℂ) : J1 (-z) = -J1 z := by
  simpa using besselJ_int_neg 1 z

theorem D_neg (z : ℂ) : D (-z) = D z := by
  simp only [D, J0_neg, J1_neg]
  ring_nf

theorem D_conj (z : ℂ) : D ((starRingEnd ℂ) z) = D z := by
  simp only [D, J0_conj, J1_conj, Complex.norm_conj, ← map_mul, Complex.conj_re]

theorem abs_a (k : ℕ) : |a k| = (1 / 4) ^ k / (k.factorial : ℝ) ^ 2 := by
  rw [a, abs_div, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by positivity)]

/-- `|a k| x^k ≤ (x/4)^k / k!`, which makes every series in `a` absolutely convergent. -/
theorem abs_a_mul_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |a k| * x ^ k ≤ (x / 4) ^ k / (k.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  calc |a k| * x ^ k = (x / 4) ^ k / (k.factorial : ℝ) ^ 2 := by rw [abs_a, div_pow, div_pow]; ring
    _ ≤ (x / 4) ^ k / (k.factorial : ℝ) := by gcongr; nlinarith

theorem summable_abs_a (x : ℝ) (hx : 0 ≤ x) : Summable fun k ↦ |a k| * x ^ k :=
  .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ abs_a_mul_le k hx)
    (Real.summable_pow_div_factorial (x / 4))

/-- `J₀' = -J₁`, by differentiating the series of `J₀` term by term. -/
theorem hasDerivAt_J0 (z : ℂ) : HasDerivAt J0 (-J1 z) z := by
  set F : ℕ → ℂ → ℂ := fun k w ↦ (a k : ℂ) * w ^ (2 * k) with hF
  have hJ : J0 = fun w ↦ ∑' k, F k w := funext fun w ↦ by
    simp only [F, pow_mul]
    exact (hasSum_J0 w).tsum_eq.symm
  set R := ‖z‖ + 1
  have hs := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 R) (F := F) (z := z)
    (summable_abs_a (R ^ 2) (by positivity))
    (fun k ↦ (by fun_prop : Differentiable ℂ (F k)).differentiableOn) Metric.isOpen_ball
    (fun k w hw ↦ by
      rw [mem_ball_zero_iff] at hw
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
      gcongr)
    (by simp [R])
  rw [← hJ] at hs
  have hd : HasDerivAt J0 (deriv J0 z) z := by
    have := (analyticAt_besselJ_int 0 z).differentiableAt
    simp only [Int.cast_zero] at this
    exact this.hasDerivAt
  convert hd using 1
  refine (?_ : HasSum (fun k ↦ deriv (F k) z) (-J1 z)).unique hs
  have hder (k : ℕ) : deriv (F k) z = (a k : ℂ) * (((2 * k : ℕ) : ℂ) * z ^ (2 * k - 1)) :=
    ((hasDerivAt_pow (2 * k) z).const_mul (a k : ℂ)).deriv
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, hder, mul_zero, Nat.cast_zero, zero_mul,
    sub_zero]
  have h := (hasSum_besselJ_nat 1 z).neg
  simp only [Nat.cast_one] at h
  convert h using 1
  funext k
  have := besselTerm_one z k
  simp only [besselTerm] at this
  rw [this, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  push_cast
  ring

end Zalcman
