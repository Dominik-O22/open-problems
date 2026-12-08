module

public import Hayman274.NetCount
public import Hayman274.NetPerturb

@[expose] public section

/-!
# Hayman-Lingham 2.74 (net proof, sections 0 and 5)

* `order_sub_le`: **Theorem 1**, `ord_0 (e^Q p - T) ≤ deg T + deg Q + δ`.
* `order_sub_le_of_class`: **Corollary 2**.
* `sum_pow_lt_of_finite`, `sum_pow_lt`: **Theorem 3**, the conjecture `W` for any number of non-real pairs.
* `Hayman274.no_gap`: **Theorem 4**, the problem.
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped ComplexConjugate PowerSeries

/-- The order of a nonzero polynomial at `0` is at most its degree. -/
lemma le_natDegree_of_analyticOrderAt {p : ℂ[X]} {M : ℕ} (h : analyticOrderAt (fun z ↦ p.eval z) 0 = M) :
    M ≤ p.natDegree := by
  have h' := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_eval p 0)).1 h
  refine le_natDegree_of_ne_zero fun h0 ↦ h'.2 ?_
  have := congrArg (PowerSeries.coeff M) (taylorSeries_eval p)
  rw [coeff_taylorSeries, Polynomial.coeff_coe, h0, div_eq_zero_iff] at this
  exact this.resolve_right (Nat.cast_ne_zero.2 M.factorial_ne_zero)

/-- **Theorem 1**: `e^Q p` and a polynomial `T ≠ e^Q p` agree to order at most `deg T + deg Q + δ`. -/
theorem order_sub_le (P Q T : ℝ[X]) (hP0 : P.eval 0 = 1) (hPs : P.Splits) (hQ0 : Q.eval 0 = 0)
    (hT0 : T.eval 0 = 1) {M : ℕ} (hM : analyticOrderAt (fun z : ℂ ↦ expPoly P Q z - aeval z T) 0 = M) :
    M ≤ T.natDegree + Q.natDegree + delta Q := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact Nat.zero_le _
  have hP : P ≠ 0 := fun e ↦ by simp [e] at hP0
  have hT : T ≠ 0 := fun e ↦ by simp [e] at hT0
  -- Cancel the common factor `g`, normalised by `g 0 = 1`.
  set g₀ := GCDMonoid.gcd T P with hg₀
  have hg₀0 : g₀ ≠ 0 := fun e ↦ hP ((gcd_eq_zero_iff _ _).1 e).2
  have hc : g₀.eval 0 ≠ 0 := fun e ↦ by
    obtain ⟨r, hr⟩ := gcd_dvd_right T P
    rw [hr, eval_mul, ← hg₀, e, zero_mul] at hP0
    exact zero_ne_one hP0
  set g := C (g₀.eval 0)⁻¹ * g₀ with hg
  have hg0 : g.eval 0 = 1 := by rw [hg, eval_mul, eval_C, inv_mul_cancel₀ hc]
  have hgg : Associated g₀ g := (associated_unit_mul_left g₀ _ (isUnit_C.2 (inv_ne_zero hc).isUnit)).symm
  obtain ⟨A, hA⟩ : g ∣ T := hgg.dvd_iff_dvd_left.1 (gcd_dvd_left T P)
  obtain ⟨B, hB⟩ : g ∣ P := hgg.dvd_iff_dvd_left.1 (gcd_dvd_right T P)
  have hA0 : A.eval 0 = 1 := by rwa [hA, eval_mul, hg0, one_mul] at hT0
  have hB0 : B.eval 0 = 1 := by rwa [hB, eval_mul, hg0, one_mul] at hP0
  have hAne : A ≠ 0 := fun e ↦ by simp [e] at hA0
  have hBne : B ≠ 0 := fun e ↦ by simp [e] at hB0
  have hgne : g ≠ 0 := fun e ↦ by simp [e] at hg0
  have hcop : IsCoprime A B := by
    have h := isCoprime_div_gcd_div_gcd (p := T) (q := P) hP
    -- `T / g₀` and `A` differ by a unit, as do `P / g₀` and `B`.
    have hdiv (R S : ℝ[X]) (hR : R = g * S) : R / g₀ = C (g₀.eval 0)⁻¹ * S := by
      have e : R = g₀ * (C (g₀.eval 0)⁻¹ * S) := by rw [hR, hg, mul_comm (C _) g₀, mul_assoc]
      exact (congrArg (· / g₀) e).trans (mul_div_cancel_left₀ _ hg₀0)
    rw [← hg₀, hdiv T A hA, hdiv P B hB] at h
    have hu : IsUnit (C (g₀.eval 0)⁻¹) := isUnit_C.2 (inv_ne_zero hc).isUnit
    exact (isCoprime_mul_unit_left_left hu _ _).1 ((isCoprime_mul_unit_left_right hu _ _).1 h)
  have hBs : B.Splits := hPs.of_dvd hP ⟨g, by rw [hB, mul_comm]⟩
  have hAdeg : A.natDegree ≤ T.natDegree := natDegree_le_of_dvd ⟨g, by rw [hA, mul_comm]⟩ hT
  have hcast (p : ℝ[X]) (z : ℂ) : aeval z p = (p.map ofRealHom).eval z := aeval_eq_eval_map p z
  have hdiff (p : ℝ[X]) : AnalyticAt ℂ (fun z : ℂ ↦ aeval z p) 0 := by
    simp only [hcast]; exact analyticAt_eval _ 0
  have h0 (p : ℝ[X]) : aeval (0 : ℂ) p = ((p.eval 0 : ℝ) : ℂ) := by
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, Complex.coe_algebraMap]
  -- `e^Q p - T = g (B e^Q - A)` and `g 0 ≠ 0`.
  set F : ℂ → ℂ := fun z ↦ aeval z B * exp (aeval z Q) - aeval z A with hF
  have hFan : AnalyticAt ℂ F 0 := ((hdiff B).mul (hdiff Q).cexp).sub (hdiff A)
  have hFM : analyticOrderAt F 0 = M := by
    have h : (fun z : ℂ ↦ expPoly P Q z - aeval z T) = (fun z ↦ aeval z g) * F := by
      funext z
      simp only [expPoly, hF, Pi.mul_apply]
      have hTg : aeval z T = aeval z g * aeval z A := by rw [← map_mul, ← hA]
      have hPg : aeval z P = aeval z g * aeval z B := by rw [← map_mul, ← hB]
      rw [hTg, hPg]
      ring
    have hg' : analyticOrderAt (fun z : ℂ ↦ aeval z g) 0 = 0 :=
      (hdiff g).analyticOrderAt_eq_zero.2 (by rw [h0, hg0]; exact one_ne_zero)
    rwa [h, analyticOrderAt_mul (hdiff g) hFan, hg', zero_add] at hM
  by_cases hcase : Q.natDegree = 0 ∧ B.natDegree ≤ A.natDegree
  · -- `f` is a polynomial of degree at most `deg T`.
    have hQ : Q = 0 := by
      rw [eq_C_of_natDegree_eq_zero hcase.1, coeff_zero_eq_eval_zero, hQ0, map_zero]
    have hFp : F = fun z ↦ ((B - A).map ofRealHom).eval z := by
      funext z
      simp only [hF, hQ, map_zero, exp_zero, mul_one, ← hcast, map_sub]
    rw [hFp] at hFM
    have h1 := le_natDegree_of_analyticOrderAt hFM
    rw [natDegree_map] at h1
    have h2 := (natDegree_sub_le B A).trans (max_le hcase.2 le_rfl)
    omega
  -- Otherwise this is the net theorem.
  have horder : analyticOrderAt (fun z : ℂ ↦ aeval z A * exp (-aeval z Q) / aeval z B - 1) 0 = M := by
    have hB' : aeval (0 : ℂ) B ≠ 0 := by rw [h0, hB0]; exact one_ne_zero
    set u : ℂ → ℂ := fun z ↦ -(exp (-aeval z Q) / aeval z B) with hu
    have huan : AnalyticAt ℂ u 0 := (((hdiff Q).neg.cexp).div (hdiff B) hB').neg
    have hu0 : analyticOrderAt u 0 = 0 :=
      huan.analyticOrderAt_eq_zero.2 (neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) hB'))
    have h : (fun z : ℂ ↦ aeval z A * exp (-aeval z Q) / aeval z B - 1) =ᶠ[𝓝 0] u * F := by
      filter_upwards [(Polynomial.continuous_aeval B).continuousAt.eventually_ne hB'] with z hz
      simp only [hu, hF, Pi.mul_apply, exp_neg]
      field_simp
      ring
    rw [analyticOrderAt_congr h, analyticOrderAt_mul huan hFan, hu0, zero_add, hFM]
  set N : NetData := ⟨A, B, Q, M, hcop, hBs, hA0, hB0, hQ0, hMpos, horder⟩
  have := M_le N (by
    by_contra h
    push Not at h
    exact hcase h)
  exact this.trans (by change A.natDegree + Q.natDegree + delta Q ≤ _; omega)

/-- **Corollary 2**: for `E` even `≥ 2`, `deg Q ≤ E` and `Q_E ≤ 0` the bound is `deg T + E`. -/
theorem order_sub_le_of_class {E : ℕ} (hE : Even E) (hE2 : 2 ≤ E) (P Q T : ℝ[X]) (hP0 : P.eval 0 = 1)
    (hPs : P.Splits) (hQ : Q.natDegree ≤ E) (hQ0 : Q.eval 0 = 0) (hQE : Q.coeff E ≤ 0) (hT0 : T.eval 0 = 1) {M : ℕ}
    (hM : analyticOrderAt (fun z : ℂ ↦ expPoly P Q z - aeval z T) 0 = M) : M ≤ T.natDegree + E := by
  have h := order_sub_le P Q T hP0 hPs hQ0 hT0 hM
  suffices Q.natDegree + delta Q ≤ E by omega
  unfold delta
  split_ifs with h0 h1 h2 h2
  · omega
  all_goals
    rcases hQ.lt_or_eq with hlt | heq
  -- Both directions: `deg Q` is even, so it is at most `E - 2`.
  · have heven : Even Q.natDegree := by
      by_contra hodd
      rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h2
      linarith
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hE
    omega
  · rw [leadingCoeff, heq] at h1
    exact absurd h1 hQE.not_gt
  · omega
  · rw [leadingCoeff, heq] at h1
    exact absurd h1 hQE.not_gt
  · omega
  · rw [leadingCoeff, heq, hE.neg_one_pow, mul_one] at h2
    exact absurd h2 hQE.not_gt
  · omega
  · omega

/-! ## Theorem 3 -/

/-- If the logarithmic derivatives of `F` and `T` agree up to degree `n - 1`, then `F` and `T` agree up to degree `n`. -/
lemma coeff_eq_of_derivative_eq_mul {F T L L' : ℂ⟦X⟧} {n : ℕ} (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 T)
    (hF : d⁄dX F = L * F) (hT : d⁄dX T = L' * T) (hL : ∀ m < n, PowerSeries.coeff m L = PowerSeries.coeff m L') :
    ∀ m ≤ n, PowerSeries.coeff m F = PowerSeries.coeff m T := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | m
    · exact h0
    have h1 := congrArg (PowerSeries.coeff m) hF
    have h2 := congrArg (PowerSeries.coeff m) hT
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1 h2
    have : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff a.1 L * PowerSeries.coeff a.2 F =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff a.1 L' * PowerSeries.coeff a.2 T := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [hL a.1 (by omega), ih a.2 (by omega) (by omega)]
    rw [this, ← h2] at h1
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) h1

/-- **Theorem 3**, finitely many zeros: if `Y` is not real, then `p_E (Y) < p_E (X)`. -/
theorem sum_pow_lt_of_finite {E K : ℕ} (hE : Even E) (hE2 : 2 ≤ E) (X : Multiset ℝ) (Y : Multiset ℂ)
    (hY : Y.map conj = Y) (hY0 : ∀ y ∈ Y, y ≠ 0) (hcard : Y.card ≤ K) (hnr : ∃ y ∈ Y, y.im ≠ 0)
    (hm : ∀ j ∈ Finset.Icc 1 K, (((X.map (· ^ (E + j))).sum : ℝ) : ℂ) = (Y.map (· ^ (E + j))).sum) :
    (Y.map (· ^ E)).sum.re < (X.map (· ^ E)).sum := by
  by_contra hle
  rw [not_lt] at hle
  -- Real polynomials `P = ∏_X (1 - x z)` and `T = ∏_Y (1 - y z)`.
  set P : ℝ[X] := (X.map fun x ↦ 1 - Polynomial.C x * Polynomial.X).prod with hP
  have hPmap : P.map ofRealHom = reciprocalPoly (X.map ofReal) := by
    rw [hP, reciprocalPoly, Multiset.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun x _ ↦ by simp)
  have hP0 : P.eval 0 = 1 := by simp [hP, eval_multiset_prod, Multiset.map_map]
  have hPs : P.Splits := by
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
    exact Splits.of_natDegree_le_one ((natDegree_sub_le _ _).trans (by
      simpa using (natDegree_C_mul_le x Polynomial.X).trans natDegree_X_le))
  have hTconj : (reciprocalPoly Y).map (starRingEnd ℂ) = reciprocalPoly Y := by
    conv_rhs => rw [← hY]
    rw [reciprocalPoly, reciprocalPoly, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun y _ ↦ by simp)
  obtain ⟨T, hTmap⟩ : ∃ T : ℝ[X], T.map ofRealHom = reciprocalPoly Y := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
    have h := congrArg (fun p ↦ p.coeff n) hTconj
    simp only [coeff_map] at h
    exact ⟨_, conj_eq_iff_re.1 h⟩
  have hT0 : T.eval 0 = 1 := by
    have h : (reciprocalPoly Y).eval 0 = 1 := by simp [reciprocalPoly, eval_multiset_prod, Multiset.map_map]
    rw [← hTmap, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero] at h
    exact ofReal_eq_one.1 h
  have hTdeg : T.natDegree ≤ K := by
    have h1 : (reciprocalPoly Y).natDegree ≤ Y.card := by
      refine (natDegree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      refine (Multiset.sum_le_card_nsmul _ 1 fun a ha ↦ ?_).trans (by simp)
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (natDegree_sub_le _ _).trans (by
        simpa using (natDegree_C_mul_le y Polynomial.X).trans natDegree_X_le)
    rw [← hTmap, natDegree_map] at h1
    exact h1.trans hcard
  -- The power sums of `Y` are real.
  have hYre (n : ℕ) : (Y.map (· ^ n)).sum = ((Y.map (· ^ n)).sum.re : ℂ) := by
    refine (conj_eq_iff_re.1 ?_).symm
    conv_rhs => rw [← hY]
    rw [map_multiset_sum]
    simp [Multiset.map_map]
  -- `Q` kills the power sums of degree `≤ E`.
  set c : ℕ → ℝ := fun n ↦ ((X.map (· ^ n)).sum - (Y.map (· ^ n)).sum.re) / n with hcdef
  set Q : ℝ[X] := ∑ n ∈ Finset.Icc 1 E, monomial n (c n) with hQdef
  have hQcoeff (n : ℕ) : Q.coeff n = if n ∈ Finset.Icc 1 E then c n else 0 := by
    rw [hQdef, finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  have hQdeg : Q.natDegree ≤ E := natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
    rw [hQcoeff, ite_eq_right (by simp; omega)]
  have hQ0 : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hQcoeff, ite_eq_right (by simp)]
  have hQE : Q.coeff E ≤ 0 := by
    rw [hQcoeff, ite_eq_left (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (Nat.cast_nonneg _)
  -- `f = e^Q p`.
  have hf : expPoly P Q = (fun z ↦ (reciprocalPoly (X.map ofReal)).eval z) *
      fun z ↦ exp ((Q.map ofRealHom).eval z) := by
    funext z
    rw [expPoly, aeval_eq_eval_map, aeval_eq_eval_map, hPmap, Pi.mul_apply]
  have hTf : (fun z : ℂ ↦ aeval z T) = fun z ↦ (reciprocalPoly Y).eval z := by
    funext z
    rw [aeval_eq_eval_map, hTmap]
  have hfan : AnalyticOnNhd ℂ (expPoly P Q) univ := fun z _ ↦ by
    rw [hf]
    exact (analyticAt_eval _ z).mul (analyticAt_cexp_eval _ z)
  set D : ℂ → ℂ := fun z ↦ expPoly P Q z - aeval z T with hD
  have hTan (z : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ aeval z T) z := hTf ▸ analyticAt_eval _ z
  have hDan : AnalyticOnNhd ℂ D univ := fun z hz ↦ (hfan z hz).sub (hTan z)
  -- `f ≠ T`: a non-real zero of `T` is not a zero of `f`.
  have hDtop : analyticOrderAt D 0 ≠ ⊤ := by
    intro htop
    have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun z ↦ hDan z (mem_univ z))).1 htop
    obtain ⟨y, hy, hyim⟩ := hnr
    have h := congrFun hzero y⁻¹
    have hTy : (reciprocalPoly Y).eval y⁻¹ = 0 := by
      rw [reciprocalPoly, eval_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨y, hy, ?_⟩)
      simp [mul_inv_cancel₀ (hY0 y hy)]
    simp only [hD, Pi.zero_apply] at h
    rw [congrFun hf, congrFun hTf, Pi.mul_apply, hTy, sub_zero, mul_eq_zero] at h
    have h := h.resolve_right (exp_ne_zero _)
    rw [reciprocalPoly, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at h
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 h
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X] at ha0
    have hyx : y = (x : ℂ) := by
      have := congrArg (· * y) (sub_eq_zero.1 ha0)
      simpa [mul_assoc, inv_mul_cancel₀ (hY0 y hy)] using this
    exact hyim (by rw [hyx, ofReal_im])
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 hDtop
  replace hM : analyticOrderAt D 0 = M := hM.symm
  -- The matching: `f - T` vanishes to order `E + K + 1`.
  have hMge : E + K + 1 ≤ M := by
    have hFd : d⁄dX (taylorSeries (expPoly P Q)) =
        ((derivative (Q.map ofRealHom) : ℂ⟦X⟧) - powerSums (X.map ofReal)) * taylorSeries (expPoly P Q) := by
      rw [hf, taylorSeries_mul (analyticAt_eval _ 0) (analyticAt_cexp_eval _ 0), taylorSeries_eval,
        Derivation.leibniz, derivative_reciprocalPoly, derivative_taylorSeries_cexp, smul_eq_mul, smul_eq_mul]
      ring
    have hTd : d⁄dX (taylorSeries fun z : ℂ ↦ aeval z T) =
        (-powerSums Y) * taylorSeries fun z : ℂ ↦ aeval z T := by
      rw [hTf, taylorSeries_eval, derivative_reciprocalPoly]
      ring
    have hL : ∀ m < E + K, PowerSeries.coeff m ((derivative (Q.map ofRealHom) : ℂ⟦X⟧) - powerSums (X.map ofReal)) =
        PowerSeries.coeff m (-powerSums Y) := by
      intro m hm'
      have hXs : ((X.map ofReal).map (· ^ (m + 1))).sum = (((X.map (· ^ (m + 1))).sum : ℝ) : ℂ) := by
        rw [← ofRealHom_eq_coe, map_multiset_sum]
        simp [Multiset.map_map]
      simp only [map_sub, map_neg, Polynomial.coeff_coe, coeff_derivative, coeff_map, powerSums,
        PowerSeries.coeff_mk, hXs, hQcoeff]
      rcases lt_or_ge m E with h | h
      · rw [ite_eq_left (Finset.mem_Icc.2 ⟨by omega, by omega⟩), hYre (m + 1), hcdef]
        have : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
        simp only [ofRealHom_eq_coe]
        push_cast
        field_simp
        ring
      · have hj := hm (m + 1 - E) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [show E + (m + 1 - E) = m + 1 by omega] at hj
        rw [ite_eq_right (by simp; omega), map_zero, zero_mul, zero_sub, hj]
    have h0 : PowerSeries.coeff 0 (taylorSeries (expPoly P Q)) =
        PowerSeries.coeff 0 (taylorSeries fun z : ℂ ↦ aeval z T) := by
      have h1 : aeval (0 : ℂ) T = 1 := by
        rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hT0, map_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_taylorSeries, constantCoeff_taylorSeries, expPoly_zero hP0 hQ0, h1]
    have hcoeff := coeff_eq_of_derivative_eq_mul h0 hFd hTd hL
    have hle : ((E + K + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hDan 0 (mem_univ _))]
      intro i hi
      have h := hcoeff i (by omega)
      rw [coeff_taylorSeries, coeff_taylorSeries, div_left_inj₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero)] at h
      change iteratedDeriv i (expPoly P Q - fun z : ℂ ↦ aeval z T) 0 = 0
      rw [iteratedDeriv_sub (hfan 0 (mem_univ _)).contDiffAt (hTan 0).contDiffAt, h, sub_self]
    rw [hM] at hle
    exact_mod_cast hle
  have := order_sub_le_of_class hE hE2 P Q T hP0 hPs hQdeg hQ0 hQE hT0 hM
  omega

/-- **Theorem 3**, finitely or infinitely many zeros. Zeros of the sequence `x` contribute nothing. -/
theorem sum_pow_lt {E K : ℕ} (hE : Even E) (hE2 : 2 ≤ E) {x : ℕ → ℝ} (hs : Summable fun n ↦ x n ^ E) (Y : Multiset ℂ)
    (hY : Y.map conj = Y) (hY0 : ∀ y ∈ Y, y ≠ 0) (hcard : Y.card ≤ K) (hnr : ∃ y ∈ Y, y.im ≠ 0)
    (hm : ∀ j ∈ Finset.Icc 1 K, ((seqSum x (E + j) : ℝ) : ℂ) = (Y.map (· ^ (E + j))).sum) :
    (Y.map (· ^ E)).sum.re < seqSum x E := by
  by_cases hfin : {n | x n ≠ 0}.Finite
  · have hsum (k : ℕ) (hk : k ≠ 0) : seqSum x k = ((hfin.toFinset.val.map x).map (· ^ k)).sum := by
      rw [seqSum, Multiset.map_map, tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ ?_]
      · rfl
      · have : x n = 0 := by simpa using hn
        rw [this, zero_pow hk]
    rw [hsum E (by omega)]
    exact sum_pow_lt_of_finite hE hE2 _ Y hY hY0 hcard hnr fun j hj ↦ by
      rw [← hsum (E + j) (by omega)]
      exact hm j hj
  · obtain ⟨X, -, hX, hXE⟩ := exists_finite_of_infinite hE hE2 K hs hfin
    exact (sum_pow_lt_of_finite hE hE2 X Y hY hY0 hcard hnr fun j hj ↦ by rw [hX j hj]; exact hm j hj).trans hXE

end Hayman274.Net

namespace Hayman274

open Polynomial
open scoped PowerSeries ComplexConjugate

/-- **Hayman-Lingham 2.74**: a non-polynomial `f ∈ V_{2p}` has no `2p + 2` consecutive zero Taylor coefficients. -/
theorem no_gap (p : ℕ) (f : ℂ → ℂ) (hf : InV p f) (hpoly : ¬ ∃ P : Polynomial ℂ, ∀ w, f w = P.eval w) (k : ℕ) :
    ¬ ∀ i < 2 * p + 2, coeff f (k + i) = 0 := by
  intro hgap
  rcases k with _ | K
  · -- `a_0 = 1`.
    obtain ⟨x, Q, -, -, hQ0, -, rfl⟩ := hf.exists_canonicalFun
    have h := hgap 0 (by omega)
    simp [coeff, canonicalFun_zero hQ0] at h
  by_cases hreal : ∀ w ∈ (truncation f K).roots, w.im = 0
  · exact hf.no_gap_of_real_truncation hpoly (K + 1) hreal hgap
  push Not at hreal
  obtain ⟨w, hw, him⟩ := hreal
  obtain ⟨x, Q, hs, hQ, hQ0, hQE, rfl⟩ := hf.exists_canonicalFun
  set E := 2 * p + 2 with hEdef
  have hE : Even E := ⟨p + 1, by omega⟩
  have hE2 : 2 ≤ E := by omega
  have hgap' : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (canonicalFun E Q x) i = 0 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have := hgap (i - (K + 1)) (by omega)
    rwa [show K + 1 + (i - (K + 1)) = i by omega] at this
  obtain ⟨hcard, hne, hp, hpE⟩ := gap_reduction_tsum hE2 hs K Q hQ hQ0 hgap'
  set Y : Multiset ℂ := (truncation (canonicalFun E Q x) K).roots.map (·⁻¹) with hY
  have hsx : Summable fun n ↦ x n ^ E := by simpa only [hE.pow_abs] using hs
  have hcast (n : ℕ) : ∑' m, (x m : ℂ) ^ n = (seqSum x n : ℂ) := by simp [seqSum, Complex.ofReal_tsum]
  -- `p_E(x) ≤ p_E(Y)`, from the sign of `Q_E`.
  have hle : seqSum x E ≤ (Y.map (· ^ E)).sum.re := by
    have h := congrArg Complex.re hpE
    rw [hcast, show -(E : ℂ) * (Q.coeff E : ℂ) = ((-(E : ℝ) * Q.coeff E : ℝ) : ℂ) by push_cast; ring,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h
    nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have hnr : ∃ y ∈ Y, y.im ≠ 0 := by
    have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
    refine ⟨w⁻¹, Multiset.mem_map_of_mem _ hw, ?_⟩
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 him) (Complex.normSq_pos.2 hw0).ne'
  refine (Net.sum_pow_lt hE hE2 hsx Y (map_conj_roots_truncation hE2 hs hQ0 K) hne hcard hnr fun j hj ↦ ?_).not_ge hle
  rw [← hcast]
  exact hp j hj

end Hayman274
