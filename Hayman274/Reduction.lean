module

public import Hayman274.Countable

@[expose] public section

/-!
# Hayman-Lingham 2.74: from a Taylor gap to power sums

Let `E ≥ 2`, `f = P e^Q` or `f = e^Q ∏ E_{E-1}(x_n z)` with real zeros and `deg Q ≤ E`, and suppose the Taylor
coefficients `K + 1, ..., K + E` of `f` vanish. Let `Y` be the reciprocals of the roots of the truncation of `f` to
degree `K`. Then the power sums of the reciprocal zeros of `f` agree with those of `Y` in the degrees
`E + 1, ..., E + K`, and `p_E(Y) - p_E(zeros) = -E Q_E` (`gap_reduction`, `gap_reduction_tsum`).

With the walk theorems this settles the case of real truncations: for `E` even and `Q_E ≤ 0`, if `Y` is real then `f`
is its truncation (`InV.eq_truncation_of_gap`, `InV.no_gap_of_real_truncation`).

Proof. `coeff_logDeriv_of_gap`: `f` agrees with its truncation `A` modulo `z^{K+E+1}`, so `f'/f ≡ A'/A` modulo
`z^{K+E}`, as formal power series. The logarithmic derivative of `A` is `-∑ p_{n+1}(Y) z^n`, and that of `f` is
`Q'` minus the same series for the zeros, up to terms of degree below `E - 1`.
-/

namespace Hayman274

open Polynomial Filter Topology
open scoped Nat PowerSeries ComplexConjugate

/-! ## Definitions of the challenge statement

`weierstrassFactor`, `InV` and `coeff` must stay identical to those in `Challenge.lean`. -/

section Definitions

open Complex

/-- Weierstrass elementary factor `E_h(w) = (1 - w) exp(w + w²/2 + ... + w^h/h)`. -/
noncomputable def weierstrassFactor (h : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * exp (∑ k ∈ Finset.Icc 1 h, w ^ k / k)

/-- `f` is in `V_{2p}` with `f(0) = 1`: `f = exp(Q) · ∏ E_{2p+1}(z / z_n)` with real nonzero zeros `z n` for `n < N`
(`N : ℕ∞`; `N = ⊤` for infinitely many, repeated values for multiplicity), `Σ |z_n|^{-(2p+2)} < ∞`, `Q` real of degree `≤ 2p+2`, `Q(0) = 0`, and nonpositive `z^{2p+2}`
coefficient. -/
def InV (p : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ (z : ℕ → ℝ) (N : ℕ∞) (Q : Polynomial ℝ),
    (∀ n : ℕ, (n : ℕ∞) < N → z n ≠ 0) ∧
    Summable (fun n : ℕ ↦ if (n : ℕ∞) < N then |z n|⁻¹ ^ (2 * p + 2) else 0) ∧
    Q.natDegree ≤ 2 * p + 2 ∧ Q.eval 0 = 0 ∧ Q.coeff (2 * p + 2) ≤ 0 ∧
    ∀ w : ℂ, HasProd (fun n : ℕ ↦ if (n : ℕ∞) < N then weierstrassFactor (2 * p + 1) (w / z n) else 1)
      (f w / exp ((Q.map ofRealHom).eval w))

/-- Taylor coefficient of `f` at `0`. -/
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

end Definitions

/-! ## Taylor series of a function at `0` -/

/-- The Taylor series of `f` at `0`, as a formal power series. -/
noncomputable def taylorSeries (f : ℂ → ℂ) : ℂ⟦X⟧ := .mk (coeff f)

/-- The Taylor polynomial of `f` at `0` of degree at most `K`. -/
noncomputable def truncation (f : ℂ → ℂ) (K : ℕ) : ℂ[X] := (taylorSeries f).trunc (K + 1)

variable {f g : ℂ → ℂ}

@[simp] lemma coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f) = iteratedDeriv n f 0 / n ! :=
  PowerSeries.coeff_mk _ _

@[simp] lemma constantCoeff_taylorSeries (f : ℂ → ℂ) : (taylorSeries f).constantCoeff = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

lemma taylorSeries_congr (h : f =ᶠ[𝓝 0] g) : taylorSeries f = taylorSeries g := by
  ext n
  simp [h.iteratedDeriv_eq n]

lemma taylorSeries_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f + g) = taylorSeries f + taylorSeries g := by
  ext n
  simp [iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_taylorSeries,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have h2 : ((n - i) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
  have h3 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose ℂ hin]
  field_simp

lemma taylorSeries_deriv (f : ℂ → ℂ) : taylorSeries (deriv f) = d⁄dX (taylorSeries f) := by
  ext n
  have h : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h' : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [PowerSeries.coeff_derivative, coeff_taylorSeries, coeff_taylorSeries, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  field_simp

lemma taylorSeries_const (c : ℂ) : taylorSeries (fun _ ↦ c) = PowerSeries.C c := by
  ext n
  rcases n with _ | n <;> simp [iteratedDeriv_const, PowerSeries.coeff_C]

lemma taylorSeries_id : taylorSeries (fun z ↦ z) = PowerSeries.X := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

lemma analyticAt_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w ↦ p.eval w) z :=
  AnalyticOnNhd.eval_polynomial p z (Set.mem_univ _)

lemma taylorSeries_eval (p : ℂ[X]) : taylorSeries (fun z ↦ p.eval z) = p := by
  have hp (q : ℂ[X]) := analyticAt_eval q 0
  induction p using Polynomial.induction_on with
  | C a => simp [taylorSeries_const]
  | add p q ihp ihq =>
    rw [Polynomial.coe_add, ← ihp, ← ihq, ← taylorSeries_add (hp p) (hp q)]
    exact congrArg _ (funext fun z ↦ eval_add)
  | monomial n a ih =>
    have : (fun z ↦ (C a * X ^ (n + 1)).eval z) = (fun z ↦ (C a * X ^ n).eval z) * fun z ↦ z :=
      funext fun z ↦ by simp [pow_succ, mul_assoc]
    have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
    rw [this, taylorSeries_mul (hp _) hid, ih, taylorSeries_id]
    simp [pow_succ, mul_assoc]

/-- A convergent power series expansion near `0` is the Taylor series. -/
lemma taylorSeries_eq_of_hasSum {c : ℕ → ℂ} (h : ∀ᶠ z in 𝓝 0, HasSum (fun n ↦ c n * z ^ n) (f z)) :
    taylorSeries f = .mk c := by
  have h1 : HasFPowerSeriesAt f (.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    simpa [mul_comm] using hz
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ (h2.eq_formalMultilinearSeries h1)
  exact congrArg _ this

/-! ## Power sums as logarithmic derivatives -/

/-- `∑ n, p_{n+1}(Y) z^n`, minus the logarithmic derivative of `∏_{y ∈ Y} (1 - y z)`. -/
noncomputable def powerSums (Y : Multiset ℂ) : ℂ⟦X⟧ := .mk fun n ↦ (Y.map (· ^ (n + 1))).sum

/-- The polynomial `∏_{y ∈ Y} (1 - y z)`, whose zeros are the reciprocals of the `y ∈ Y`. -/
noncomputable def reciprocalPoly (Y : Multiset ℂ) : ℂ[X] := (Y.map fun y ↦ 1 - C y * X).prod

lemma powerSums_cons (y : ℂ) (Y : Multiset ℂ) :
    powerSums (y ::ₘ Y) = PowerSeries.C y * .mk (y ^ ·) + powerSums Y := by
  ext n
  simp [powerSums, pow_succ']

lemma one_sub_mul_mk_pow (y : ℂ) : (1 - PowerSeries.C y * PowerSeries.X) * .mk (y ^ ·) = 1 := by
  have := congrArg (PowerSeries.rescale y) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk, mul_comm] at this
  simpa [Pi.one_def, Pi.mul_def] using this

lemma derivative_reciprocalPoly (Y : Multiset ℂ) :
    d⁄dX (reciprocalPoly Y : ℂ⟦X⟧) = -(reciprocalPoly Y : ℂ⟦X⟧) * powerSums Y := by
  induction Y using Multiset.induction with
  | empty =>
    have : powerSums 0 = 0 := by ext; simp [powerSums]
    simp [reciprocalPoly, this]
  | cons y Y ih =>
    have h : (reciprocalPoly (y ::ₘ Y) : ℂ⟦X⟧) =
        (1 - PowerSeries.C y * PowerSeries.X) * (reciprocalPoly Y : ℂ⟦X⟧) := by
      simp [reciprocalPoly]
    have hd : d⁄dX (1 - PowerSeries.C y * PowerSeries.X) = -PowerSeries.C y := by
      simp [Derivation.leibniz, PowerSeries.derivative_C]
    rw [h, Derivation.leibniz, ih, hd, powerSums_cons, smul_eq_mul, smul_eq_mul]
    linear_combination (reciprocalPoly Y : ℂ⟦X⟧) * PowerSeries.C y * one_sub_mul_mk_pow y

/-- A split polynomial with constant term `1` is the product over the reciprocals of its roots. -/
lemma eq_reciprocalPoly {p : ℂ[X]} (hp : p.Splits) (h0 : p.eval 0 = 1) :
    p = reciprocalPoly (p.roots.map (·⁻¹)) := by
  have hne : ∀ r ∈ p.roots, r ≠ 0 := by
    rintro r hr rfl
    exact one_ne_zero (h0.symm.trans (isRoot_of_mem_roots hr))
  have hfac : (p.roots.map (X - C ·)).prod =
      C (p.roots.map (-·)).prod * reciprocalPoly (p.roots.map (·⁻¹)) := by
    rw [reciprocalPoly, Multiset.map_map, map_multiset_prod C, Multiset.map_map,
      ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun r hr ↦ ?_)
    have : C r * C r⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ (hne r hr), C_1]
    simp only [Function.comp_apply, map_neg]
    linear_combination (-X) * this
  have h1 : (reciprocalPoly (p.roots.map (·⁻¹))).eval 0 = 1 := by
    simp [reciprocalPoly, eval_multiset_prod, Multiset.map_map]
  have hp' := hp.eq_prod_roots
  rw [hfac, ← mul_assoc, ← C_mul] at hp'
  have hc := congrArg (eval 0) hp'
  rw [h0, eval_mul, eval_C, h1, mul_one] at hc
  rwa [← hc, C_1, one_mul] at hp'

/-! ## The formal core -/

/-- If the formal logarithmic derivative of `T` is `L`, and the coefficients `K + 1, ..., K + E` of `T` vanish, then
up to degree `K + E - 1` the series `L` is the logarithmic derivative of the truncation of `T` to degree `K`. -/
lemma coeff_logDeriv_of_gap (E K : ℕ) {T L : ℂ⟦X⟧} (hT0 : T.constantCoeff = 1) (hT : d⁄dX T = L * T)
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), PowerSeries.coeff i T = 0) {n : ℕ} (hn : n < K + E) :
    PowerSeries.coeff n L = -(((T.trunc (K + 1)).roots.map (·⁻¹)).map (· ^ (n + 1))).sum := by
  set A := T.trunc (K + 1) with hA
  have hA0 : A.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hA, PowerSeries.coeff_trunc, ite_eq_left K.succ_pos,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  have hprod := eq_reciprocalPoly (IsAlgClosed.splits A) hA0
  set Y := A.roots.map (·⁻¹)
  have hdA : d⁄dX (A : ℂ⟦X⟧) = -(A : ℂ⟦X⟧) * powerSums Y := by
    rw [hprod]
    exact derivative_reciprocalPoly Y
  have hlow : (PowerSeries.X : ℂ⟦X⟧) ^ (K + E + 1) ∣ T - (A : ℂ⟦X⟧) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rw [map_sub, Polynomial.coeff_coe, hA, PowerSeries.coeff_trunc]
    split_ifs with h
    · exact sub_self _
    · rw [hgap m (Finset.mem_Icc.2 ⟨by omega, by omega⟩), sub_zero]
  have hder : (PowerSeries.X : ℂ⟦X⟧) ^ (K + E) ∣ d⁄dX (T - (A : ℂ⟦X⟧)) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.1 hlow (m + 1) (by omega), zero_mul]
  have hmul : (PowerSeries.X : ℂ⟦X⟧) ^ (K + E) ∣ (A : ℂ⟦X⟧) * (L + powerSums Y) := by
    have : (A : ℂ⟦X⟧) * (L + powerSums Y) =
        d⁄dX (T - (A : ℂ⟦X⟧)) - L * (T - (A : ℂ⟦X⟧)) := by
      rw [map_sub, hT, hdA]
      ring
    rw [this]
    exact dvd_sub hder (((pow_dvd_pow _ (Nat.le_succ _)).trans hlow).mul_left _)
  have hunit : IsUnit (A : ℂ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hA0]
    exact isUnit_one
  have := PowerSeries.X_pow_dvd_iff.1 (hunit.dvd_mul_left.1 hmul) n hn
  rw [map_add] at this
  simpa [powerSums] using eq_neg_of_add_eq_zero_left this

/-- The reduction in terms of the logarithmic derivative `L` of `f`: if from degree `E - 1` on the coefficients of
`L` are those of `Q'` minus the numbers `p (n + 1)`, then a gap after degree `K` says that `p` agrees with the power
sums of the reciprocal roots of the truncation. -/
lemma reduction_core (E K : ℕ) (hE : 1 ≤ E) (Q : ℝ[X]) (hQ : Q.natDegree ≤ E) (p : ℕ → ℂ) (L : ℂ⟦X⟧)
    (hf0 : f 0 = 1) (hT : d⁄dX (taylorSeries f) = L * taylorSeries f)
    (hL : ∀ n, E - 1 ≤ n → PowerSeries.coeff n L = Q.coeff (n + 1) * (n + 1) - p (n + 1))
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff f i = 0) :
    let Y : Multiset ℂ := (truncation f K).roots.map (·⁻¹)
    Y.card ≤ K ∧ (∀ y ∈ Y, y ≠ 0) ∧
      (∀ j ∈ Finset.Icc 1 K, p (E + j) = (Y.map (· ^ (E + j))).sum) ∧
      (Y.map (· ^ E)).sum - p E = -(E : ℂ) * (Q.coeff E : ℂ) := by
  intro Y
  have hT0 : (taylorSeries f).constantCoeff = 1 := by simp [hf0]
  have hcoeff : ∀ n, E - 1 ≤ n → n < K + E →
      (Q.coeff (n + 1) : ℂ) * (n + 1) - p (n + 1) = -(Y.map (· ^ (n + 1))).sum := fun n h1 h2 ↦ by
    rw [← hL n h1]
    exact coeff_logDeriv_of_gap E K hT0 hT (fun i hi ↦ (PowerSeries.coeff_mk _ _).trans (hgap i hi)) h2
  refine ⟨?_, ?_, fun j hj ↦ ?_, ?_⟩
  · rw [Multiset.card_map]
    exact (card_roots' _).trans (Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _))
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    refine inv_ne_zero fun h ↦ ?_
    have h0 : (truncation f K).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, truncation, PowerSeries.coeff_trunc, ite_eq_left K.succ_pos,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
    have hr' := isRoot_of_mem_roots hr
    rw [h] at hr'
    exact one_ne_zero (h0.symm.trans hr')
  · rw [Finset.mem_Icc] at hj
    have h := hcoeff (E + j - 1) (by omega) (by omega)
    rw [show E + j - 1 + 1 = E + j by omega, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < E + j),
      Complex.ofReal_zero, zero_mul, zero_sub] at h
    exact neg_injective h
  · have h := hcoeff (E - 1) le_rfl (by omega)
    rw [show E - 1 + 1 = E by omega, show ((E - 1 : ℕ) : ℂ) + 1 = E by
      rw [Nat.cast_sub hE]; push_cast; ring] at h
    linear_combination h

/-! ## Stage A: polynomial times exponential of a polynomial -/

/-- `f(z) = P(z) e^{Q(z)}`. -/
noncomputable def expPoly (P Q : ℝ[X]) (z : ℂ) : ℂ := aeval z P * Complex.exp (aeval z Q)

lemma analyticAt_cexp_eval (q : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w ↦ Complex.exp (q.eval w)) z :=
  (analyticAt_eval q z).cexp

lemma derivative_taylorSeries_cexp (q : ℂ[X]) :
    d⁄dX (taylorSeries fun w ↦ Complex.exp (q.eval w)) =
      (derivative q : ℂ⟦X⟧) * taylorSeries fun w ↦ Complex.exp (q.eval w) := by
  have h : deriv (fun w ↦ Complex.exp (q.eval w)) =
      (fun w ↦ (derivative q).eval w) * fun w ↦ Complex.exp (q.eval w) := by
    funext z
    rw [((q.hasDerivAt z).cexp).deriv, Pi.mul_apply, mul_comm]
  rw [← taylorSeries_deriv, h, taylorSeries_mul (analyticAt_eval _ 0) (analyticAt_cexp_eval q 0), taylorSeries_eval]

lemma aeval_eq_eval_map (P : ℝ[X]) (z : ℂ) : aeval z P = (P.map Complex.ofRealHom).eval z := by
  rw [aeval_def, eval_map]
  rfl

section StageA

variable {P Q : ℝ[X]}

lemma expPoly_zero (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 0) : expPoly P Q 0 = 1 := by
  simp [expPoly, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hP0, hQ0]

/-- The reciprocal roots of `P`, as complex numbers, give back `P`. -/
lemma map_eq_reciprocalPoly (hP0 : P.eval 0 = 1) (hPs : P.Splits) :
    P.map Complex.ofRealHom = reciprocalPoly ((P.roots.map (·⁻¹)).map Complex.ofReal) := by
  have h0 : (P.map Complex.ofRealHom).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hP0, map_one]
  conv_lhs => rw [eq_reciprocalPoly (hPs.map _) h0, hPs.roots_map]
  simp [Multiset.map_map]

/-- The logarithmic derivative of `P e^Q` is `Q'` minus the power sum series of the reciprocal roots of `P`. -/
lemma derivative_taylorSeries_expPoly (hP0 : P.eval 0 = 1) (hPs : P.Splits) :
    d⁄dX (taylorSeries (expPoly P Q)) =
      ((derivative (Q.map Complex.ofRealHom) : ℂ⟦X⟧) -
        powerSums ((P.roots.map (·⁻¹)).map Complex.ofReal)) * taylorSeries (expPoly P Q) := by
  set X' := (P.roots.map (·⁻¹)).map Complex.ofReal
  have hf : expPoly P Q = (fun z ↦ (reciprocalPoly X').eval z) *
      fun z ↦ Complex.exp ((Q.map Complex.ofRealHom).eval z) := by
    funext z
    rw [expPoly, aeval_eq_eval_map, aeval_eq_eval_map, map_eq_reciprocalPoly hP0 hPs, Pi.mul_apply]
  rw [hf, taylorSeries_mul (analyticAt_eval _ 0) (analyticAt_cexp_eval _ 0), taylorSeries_eval, Derivation.leibniz,
    derivative_reciprocalPoly, derivative_taylorSeries_cexp, smul_eq_mul, smul_eq_mul]
  ring

/-- If all roots of a complex polynomial are real, so are their reciprocals. -/
lemma exists_map_ofReal_of_real_roots {p : ℂ[X]} (h : ∀ w ∈ p.roots, w.im = 0) :
    ∃ Y : Multiset ℝ, Y.map Complex.ofReal = p.roots.map (·⁻¹) := by
  refine ⟨(p.roots.map (·⁻¹)).map Complex.re, ?_⟩
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun y hy ↦ ?_).trans (Multiset.map_id _)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hy
  exact Complex.ext rfl (by simp [h w hw])

variable {E K : ℕ}

/-- **The reduction**, finitely many zeros. Let `f = P e^Q` with `P` real with only real roots, `P 0 = 1`, `Q` real of
degree at most `E` with `Q 0 = 0`, and suppose the Taylor coefficients `K + 1, ..., K + E` of `f` vanish. Let `X` be the
reciprocals of the roots of `P` and `Y` the reciprocals of the roots of the truncation of `f` to degree `K`. Then `X`
and `Y` have the same power sums in the degrees `E + 1, ..., E + K`, and `p_E(Y) - p_E(X) = -E Q_E`. -/
theorem gap_reduction (E K : ℕ) (hE : 1 ≤ E) (P Q : ℝ[X]) (hP0 : P.eval 0 = 1) (hPs : P.Splits)
    (hQ : Q.natDegree ≤ E) (hQ0 : Q.eval 0 = 0)
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (expPoly P Q) i = 0) :
    let X : Multiset ℝ := P.roots.map (·⁻¹)
    let Y : Multiset ℂ := (truncation (expPoly P Q) K).roots.map (·⁻¹)
    Y.card ≤ K ∧ (∀ y ∈ Y, y ≠ 0) ∧
      (∀ j ∈ Finset.Icc 1 K, (X.map fun x : ℝ ↦ (x : ℂ) ^ (E + j)).sum = (Y.map (· ^ (E + j))).sum) ∧
      (Y.map (· ^ E)).sum - (X.map fun x : ℝ ↦ (x : ℂ) ^ E).sum = -(E : ℂ) * (Q.coeff E : ℂ) := by
  intro X Y
  have h := reduction_core E K hE Q hQ (fun n ↦ (X.map fun x : ℝ ↦ (x : ℂ) ^ n).sum) _
    (expPoly_zero hP0 hQ0) (derivative_taylorSeries_expPoly hP0 hPs) (fun n _ ↦ ?_) hgap
  · exact h
  rw [map_sub, Polynomial.coeff_coe, coeff_derivative, coeff_map]
  simp [powerSums, X, Multiset.map_map]

/-- **Real truncations**, finitely many zeros. In the situation of `gap_reduction` with `E ≥ 2` even and `Q_E ≤ 0`: if
the truncation has only real roots, then `Q = 0` and `P` is the truncation, so `f` is a polynomial. -/
theorem eq_truncation_of_gap (E K : ℕ) (hE : Even E) (hE2 : 2 ≤ E) (P Q : ℝ[X]) (hP0 : P.eval 0 = 1)
    (hPs : P.Splits) (hQ : Q.natDegree ≤ E) (hQ0 : Q.eval 0 = 0) (hQE : Q.coeff E ≤ 0)
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (expPoly P Q) i = 0)
    (hreal : ∀ w ∈ (truncation (expPoly P Q) K).roots, w.im = 0) :
    Q = 0 ∧ P.map Complex.ofRealHom = truncation (expPoly P Q) K := by
  obtain ⟨hcard, hne, hp, hpE⟩ := gap_reduction E K (by omega) P Q hP0 hPs hQ hQ0 hgap
  set X : Multiset ℝ := P.roots.map (·⁻¹) with hX
  set Y : Multiset ℂ := (truncation (expPoly P Q) K).roots.map (·⁻¹) with hY
  obtain ⟨Y', hYY'⟩ := exists_map_ofReal_of_real_roots hreal
  rw [← hY] at hYY'
  have hcast (n : ℕ) : (Y.map (· ^ n)).sum = Complex.ofReal (Y'.map (· ^ n)).sum := by
    rw [← hYY', ← Complex.ofRealHom_eq_coe, map_multiset_sum]
    simp [Multiset.map_map]
  have hcastX (n : ℕ) : (X.map fun x : ℝ ↦ (x : ℂ) ^ n).sum = Complex.ofReal (X.map (· ^ n)).sum := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum]
    simp [Multiset.map_map]
  have hXY : X = Y' := by
    by_contra hXY
    have hlt := walk_theorem E K hE hE2 X Y' (fun x hx ↦ ?_) (fun y hy h0 ↦ ?_) (by simpa [← hYY'] using hcard)
      hXY fun j hj ↦ ?_
    · rw [hcast, hcastX] at hpE
      have : (Y'.map (· ^ E)).sum - (X.map (· ^ E)).sum = -(E : ℝ) * Q.coeff E := by exact_mod_cast hpE
      nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      refine inv_ne_zero ?_
      rintro rfl
      exact one_ne_zero (hP0.symm.trans (isRoot_of_mem_roots hr))
    · exact hne y (hYY' ▸ Multiset.mem_map_of_mem _ hy) (by simp [h0])
    · have := hp j hj
      rw [hcast, hcastX] at this
      exact_mod_cast this
  have hXY' : X.map Complex.ofReal = Y := by rw [hXY, hYY']
  have hT0 : (taylorSeries (expPoly P Q)).constantCoeff = 1 := by simp [expPoly_zero hP0 hQ0]
  have htrunc0 : (truncation (expPoly P Q) K).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, truncation, PowerSeries.coeff_trunc, ite_eq_left K.succ_pos,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  refine ⟨?_, ?_⟩
  · have hQ' : derivative Q = 0 := by
      ext n
      rw [coeff_derivative, coeff_zero]
      by_cases hn : n < E
      · have h := coeff_logDeriv_of_gap E K hT0 (derivative_taylorSeries_expPoly hP0 hPs)
          (fun i hi ↦ (PowerSeries.coeff_mk _ _).trans (hgap i hi)) (n := n) (by omega)
        rw [← truncation, ← hY, ← hXY', map_sub, Polynomial.coeff_coe, coeff_derivative, coeff_map] at h
        simp only [powerSums, PowerSeries.coeff_mk, ← hX, Complex.ofRealHom_eq_coe] at h
        have : (Q.coeff (n + 1) : ℂ) * (n + 1) = 0 := by linear_combination h
        exact_mod_cast this
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [eq_C_of_derivative_eq_zero hQ', coeff_zero_eq_eval_zero, hQ0, map_zero]
  · rw [map_eq_reciprocalPoly hP0 hPs, ← hX, hXY']
    exact (eq_reciprocalPoly (IsAlgClosed.splits _) htrunc0).symm

end StageA

/-! ## Stage B: canonical products

The zeros are `1 / x n`. An index with `x n = 0` contributes the factor `1`, so finitely many zeros are included. -/

/-- `f(z) = e^{Q(z)} ∏ E_{E-1}(x_n z)`. -/
noncomputable def canonicalFun (E : ℕ) (Q : ℝ[X]) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (aeval z Q) * ∏' n, weierstrassFactor (E - 1) (x n * z)

@[simp] lemma weierstrassFactor_zero (h : ℕ) : weierstrassFactor h 0 = 1 := by
  have : ∑ k ∈ Finset.Icc 1 h, (0 : ℂ) ^ k / k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [zero_pow (by simp at hk; omega), zero_div]
  rw [weierstrassFactor, this]
  simp

lemma weierstrassFactor_ne_zero (h : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : weierstrassFactor h w ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.2 ?_) (Complex.exp_ne_zero _)
  rintro rfl
  norm_num at hw

lemma norm_weierstrassFactor_sub_one_le {h : ℕ} (hh : 1 ≤ h) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖weierstrassFactor h w - 1‖ ≤ 2 * ‖w‖ ^ (h + 1) := by
  set u := Complex.log (1 + -w) - Complex.logTaylor (h + 1) (-w) with hu
  have htaylor : Complex.logTaylor (h + 1) (-w) = -∑ k ∈ Finset.Icc 1 h, w ^ k / k := by
    rw [Complex.logTaylor, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos h),
      Nat.cast_zero, div_zero, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow w, ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨k, by ring⟩]
    ring
  have hexp : Complex.exp u = weierstrassFactor h w := by
    have h1 : (1 : ℂ) + -w ≠ 0 := by
      rw [← sub_eq_add_neg, sub_ne_zero]
      rintro rfl
      norm_num at hw
    rw [hu, htaylor, sub_neg_eq_add, Complex.exp_add, Complex.exp_log h1, ← sub_eq_add_neg, weierstrassFactor]
  have hunorm : ‖u‖ ≤ ‖w‖ ^ (h + 1) := by
    refine (Complex.norm_log_sub_logTaylor_le h (by rw [norm_neg]; linarith)).trans ?_
    rw [norm_neg, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h3 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hu1 : ‖u‖ ≤ 1 :=
    hunorm.trans (pow_le_one₀ (norm_nonneg _) (hw.trans (by norm_num)))
  rw [← hexp]
  exact (Complex.norm_exp_sub_one_le hu1).trans (by linarith)

lemma hasDerivAt_weierstrassFactor (h : ℕ) (w : ℂ) :
    HasDerivAt (weierstrassFactor h) (-w ^ h * Complex.exp (∑ k ∈ Finset.Icc 1 h, w ^ k / k)) w := by
  have hsum : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ Finset.Icc 1 h, w ^ k / k) (∑ i ∈ Finset.range h, w ^ i) w := by
    have : ∑ i ∈ Finset.range h, w ^ i = ∑ k ∈ Finset.Icc 1 h, w ^ (k - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp
    rw [this]
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by simp at hk; omega)
    simpa [hk0] using (hasDerivAt_pow k w).div_const (k : ℂ)
  refine (((hasDerivAt_id w).const_sub 1).mul hsum.cexp).congr_deriv ?_
  simp only [id]
  linear_combination Complex.exp (∑ k ∈ Finset.Icc 1 h, w ^ k / k) * mul_neg_geom_sum w h

lemma logDeriv_weierstrassFactor_mul (h : ℕ) (a : ℂ) {z : ℂ} (hz : ‖a * z‖ ≤ 1 / 2) :
    logDeriv (fun z ↦ weierstrassFactor h (a * z)) z = -(a ^ (h + 1) * z ^ h * (1 - a * z)⁻¹) := by
  have hne := weierstrassFactor_ne_zero h hz
  have h1 : 1 - a * z ≠ 0 := left_ne_zero_of_mul hne
  have hd : HasDerivAt (fun z ↦ weierstrassFactor h (a * z))
      (-(a * z) ^ h * Complex.exp (∑ k ∈ Finset.Icc 1 h, (a * z) ^ k / k) * (a * 1)) z :=
    (hasDerivAt_weierstrassFactor h (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  rw [logDeriv_apply, hd.deriv, div_eq_iff hne, weierstrassFactor]
  field_simp
  ring

section StageB

variable {E : ℕ} {x : ℕ → ℝ} (hE : 2 ≤ E) (hs : Summable fun n ↦ |x n| ^ E)
include hs

lemma abs_le_one_add_tsum (hE0 : E ≠ 0) (n : ℕ) : |x n| ≤ 1 + ∑' n, |x n| ^ E := by
  have h1 : |x n| ^ E ≤ ∑' n, |x n| ^ E := hs.le_tsum n fun m _ ↦ by positivity
  have h2 : 0 ≤ ∑' n, |x n| ^ E := tsum_nonneg fun m ↦ by positivity
  rcases le_total |x n| 1 with h | h
  · linarith
  · linarith [le_self_pow₀ h hE0]

include hE

/-- The canonical product converges locally uniformly on every disc. -/
lemma hasProdLocallyUniformlyOn_weierstrass {R : ℝ} (hR : 0 < R) :
    HasProdLocallyUniformlyOn (fun n z ↦ weierstrassFactor (E - 1) (x n * z))
      (fun z ↦ ∏' n, weierstrassFactor (E - 1) (x n * z)) (Metric.ball 0 R) := by
  have hsmall : ∀ᶠ n in atTop, |x n| < (2 * R)⁻¹ := by
    have hδ : 0 < (2 * R)⁻¹ := by positivity
    have := hs.tendsto_atTop_zero.eventually_lt_const (pow_pos hδ E)
    exact this.mono fun n hn ↦ lt_of_pow_lt_pow_left₀ E hδ.le hn
  have h := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n z ↦ weierstrassFactor (E - 1) (x n * z) - 1) (K := Metric.ball (0 : ℂ) R) Metric.isOpen_ball
    (hs.mul_left (2 * R ^ E)) (hsmall.mono fun n hn z hz ↦ ?_) fun n ↦ ?_
  · simpa only [add_sub_cancel] using h
  · rw [mem_ball_zero_iff] at hz
    have hxz : ‖(x n : ℂ) * z‖ ≤ |x n| * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hz.le (abs_nonneg _)
    have hhalf : |x n| * R ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_right hn.le hR.le).trans_eq ?_
      field_simp
    refine (norm_weierstrassFactor_sub_one_le (by omega) (hxz.trans hhalf)).trans ?_
    rw [show E - 1 + 1 = E by omega, mul_assoc, ← mul_pow, mul_comm R]
    gcongr
  · have : Differentiable ℂ fun z ↦ weierstrassFactor (E - 1) (x n * z) - 1 := fun z ↦
      (((hasDerivAt_weierstrassFactor _ _).differentiableAt.comp z (by fun_prop)).sub_const 1)
    exact this.continuous.continuousOn

/-- The canonical product is entire. -/
lemma differentiable_tprod_weierstrass :
    Differentiable ℂ fun z ↦ ∏' n, weierstrassFactor (E - 1) (x n * z) := by
  intro z
  have h := hasProdLocallyUniformlyOn_weierstrass hE hs (R := ‖z‖ + 1) (by positivity)
  have hd : DifferentiableOn ℂ (fun z ↦ ∏' n, weierstrassFactor (E - 1) (x n * z)) (Metric.ball 0 (‖z‖ + 1)) := by
    refine (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 h).differentiableOn (.of_forall fun s ↦ ?_)
      Metric.isOpen_ball
    exact DifferentiableOn.fun_finsetProd fun n _ w _ ↦
      ((hasDerivAt_weierstrassFactor _ _).differentiableAt.comp w (by fun_prop)).differentiableWithinAt
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The logarithmic derivative of the canonical product near `0`. -/
lemma deriv_tprod_weierstrass {z : ℂ} (hz : ‖z‖ < (2 * (1 + ∑' n, |x n| ^ E))⁻¹) :
    deriv (fun z ↦ ∏' n, weierstrassFactor (E - 1) (x n * z)) z =
      -(z ^ (E - 1) * ∑' n, (x n : ℂ) ^ E * (1 - x n * z)⁻¹) *
        ∏' n, weierstrassFactor (E - 1) (x n * z) := by
  set M := 1 + ∑' n, |x n| ^ E with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑' n, |x n| ^ E := tsum_nonneg fun m ↦ by positivity
    linarith
  set r := (2 * M)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hhalf : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖(x n : ℂ) * w‖ ≤ 1 / 2 := fun n w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (abs_le_one_add_tsum hs (by omega) n) hw.le (norm_nonneg _) hM0.le).trans_eq ?_
    rw [← hM, hr]
    field_simp
  have hzr : z ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.2 hz
  have hnorm : Summable fun n ↦ ‖weierstrassFactor (E - 1) (x n * z) - 1‖ := by
    refine (hs.mul_left (2 * ‖z‖ ^ E)).of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ ?_
    refine (norm_weierstrassFactor_sub_one_le (by omega) (hhalf n z hzr)).trans_eq ?_
    rw [show E - 1 + 1 = E by omega, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    ring
  have hne : ∏' n, weierstrassFactor (E - 1) (x n * z) ≠ 0 := by
    have := tprod_one_add_ne_zero_of_summable (f := fun n ↦ weierstrassFactor (E - 1) (x n * z) - 1)
      (fun n ↦ by rw [add_sub_cancel]; exact weierstrassFactor_ne_zero _ (hhalf n z hzr)) hnorm
    simpa only [add_sub_cancel] using this
  have hterm (n : ℕ) : logDeriv (fun z ↦ weierstrassFactor (E - 1) (x n * z)) z =
      -(z ^ (E - 1) * ((x n : ℂ) ^ E * (1 - x n * z)⁻¹)) := by
    rw [logDeriv_weierstrassFactor_mul _ _ (hhalf n z hzr), show E - 1 + 1 = E by omega]
    ring
  have hsum : Summable fun n ↦ logDeriv (fun z ↦ weierstrassFactor (E - 1) (x n * z)) z := by
    refine (hs.mul_left (2 * ‖z‖ ^ (E - 1))).of_norm_bounded fun n ↦ ?_
    have h2 : ‖(1 - (x n : ℂ) * z)⁻¹‖ ≤ 2 := by
      have h3 := norm_sub_norm_le (1 : ℂ) (x n * z)
      rw [norm_one] at h3
      have h4 := hhalf n z hzr
      rw [norm_inv, inv_le_comm₀ (by linarith) two_pos]
      linarith
    rw [hterm, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)).trans_eq ?_
    ring
  have h := logDeriv_tprod_eq_tsum Metric.isOpen_ball hzr (f := fun n z ↦ weierstrassFactor (E - 1) (x n * z))
    (fun n ↦ weierstrassFactor_ne_zero _ (hhalf n z hzr))
    (fun n w _ ↦ ((hasDerivAt_weierstrassFactor _ _).differentiableAt.comp w (by fun_prop)).differentiableWithinAt)
    hsum (hasProdLocallyUniformlyOn_weierstrass hE hs hr0).multipliableLocallyUniformlyOn hne
  rw [logDeriv_apply, div_eq_iff hne] at h
  rw [h, tsum_congr hterm, tsum_neg, tsum_mul_left]

omit hE in
/-- Expanding the geometric series in `∑ x_n^E / (1 - x_n z)` gives the power sums as coefficients. -/
lemma hasSum_powerSum_mul_pow (hE0 : E ≠ 0) {z : ℂ} (hz : ‖z‖ < (2 * (1 + ∑' n, |x n| ^ E))⁻¹) :
    HasSum (fun k ↦ (∑' n, (x n : ℂ) ^ (E + k)) * z ^ k) (∑' n, (x n : ℂ) ^ E * (1 - x n * z)⁻¹) := by
  have hM0 : 0 < 1 + ∑' n, |x n| ^ E := by
    have : 0 ≤ ∑' n, |x n| ^ E := tsum_nonneg fun m ↦ by positivity
    linarith
  have hhalf : ∀ n, ‖(x n : ℂ) * z‖ ≤ 1 / 2 := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (abs_le_one_add_tsum hs hE0 n) hz.le (norm_nonneg _) hM0.le).trans_eq ?_
    field_simp
  set F : ℕ × ℕ → ℂ := fun a ↦ (x a.1 : ℂ) ^ E * (x a.1 * z) ^ a.2 with hF
  have hFs : Summable F := by
    refine Summable.of_norm_bounded (g := fun a ↦ |x a.1| ^ E * (1 / 2) ^ a.2)
      (hs.mul_of_nonneg summable_geometric_two (fun n ↦ by positivity) fun n ↦ by positivity) fun a ↦ ?_
    simp only [hF]
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hhalf _
  have hrows : ∑' a, F a = ∑' n, (x n : ℂ) ^ E * (1 - x n * z)⁻¹ := by
    rw [hFs.tsum_prod]
    refine tsum_congr fun n ↦ ?_
    simp only [hF]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one ((hhalf n).trans_lt (by norm_num))]
  have hcols := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hFs.hasSum).prod_fiberwise
    fun k ↦ ((Equiv.prodComm ℕ ℕ).summable_iff.2 hFs |>.prod_factor k).hasSum
  rw [hrows] at hcols
  refine hcols.congr_fun fun k ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, hF]
  ring

/-- The logarithmic derivative of `e^Q ∏ E_{E-1}(x_n z)` is `Q' - z^{E-1} ∑_k p_{E+k} z^k`. -/
lemma derivative_taylorSeries_canonicalFun (Q : ℝ[X]) :
    d⁄dX (taylorSeries (canonicalFun E Q x)) =
      ((derivative (Q.map Complex.ofRealHom) : ℂ⟦X⟧) -
        PowerSeries.X ^ (E - 1) * .mk fun k ↦ ∑' n, (x n : ℂ) ^ (E + k)) * taylorSeries (canonicalFun E Q x) := by
  set Φ := fun z ↦ ∏' n, weierstrassFactor (E - 1) (x n * z) with hΦ
  set G := fun z : ℂ ↦ ∑' n, (x n : ℂ) ^ E * (1 - x n * z)⁻¹ with hG
  have hr0 : 0 < (2 * (1 + ∑' n, |x n| ^ E))⁻¹ := by
    have : 0 ≤ ∑' n, |x n| ^ E := tsum_nonneg fun m ↦ by positivity
    positivity
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < (2 * (1 + ∑' n, |x n| ^ E))⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz using mem_ball_zero_iff.1 hz
  have hGsum : ∀ᶠ z in 𝓝 0, HasSum (fun k ↦ (∑' n, (x n : ℂ) ^ (E + k)) * z ^ k) (G z) :=
    hnear.mono fun z hz ↦ hasSum_powerSum_mul_pow hs (by omega) hz
  have hGan : AnalyticAt ℂ G 0 := by
    refine (show HasFPowerSeriesAt G (.ofScalars ℂ fun k ↦ ∑' n, (x n : ℂ) ^ (E + k)) 0 from ?_).analyticAt
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hGsum] with z hz
    simpa [mul_comm] using hz
  have hΦan : AnalyticAt ℂ Φ 0 := (differentiable_tprod_weierstrass hE hs).analyticAt 0
  have hXan : AnalyticAt ℂ (fun z ↦ (-(X ^ (E - 1)) : ℂ[X]).eval z) 0 := analyticAt_eval _ 0
  have hΦ' : d⁄dX (taylorSeries Φ) =
      -(PowerSeries.X ^ (E - 1) * .mk fun k ↦ ∑' n, (x n : ℂ) ^ (E + k)) * taylorSeries Φ := by
    have h : deriv Φ =ᶠ[𝓝 0] (fun z ↦ (-(X ^ (E - 1)) : ℂ[X]).eval z) * G * Φ := by
      filter_upwards [hnear] with z hz
      rw [hΦ, deriv_tprod_weierstrass hE hs hz]
      simp [hG]
    rw [← taylorSeries_deriv, taylorSeries_congr h, taylorSeries_mul (hXan.mul hGan) hΦan,
      taylorSeries_mul hXan hGan, taylorSeries_eval, taylorSeries_eq_of_hasSum hGsum]
    simp
  have hf : canonicalFun E Q x = (fun z ↦ Complex.exp ((Q.map Complex.ofRealHom).eval z)) * Φ := by
    funext z
    rw [canonicalFun, aeval_eq_eval_map, Pi.mul_apply]
  rw [hf, taylorSeries_mul (analyticAt_cexp_eval _ 0) hΦan, Derivation.leibniz, hΦ', derivative_taylorSeries_cexp,
    smul_eq_mul, smul_eq_mul]
  ring

omit hE hs in
lemma canonicalFun_zero {Q : ℝ[X]} (hQ0 : Q.eval 0 = 0) : canonicalFun E Q x 0 = 1 := by
  simp [canonicalFun, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hQ0]

/-- **The reduction**, canonical products. Let `f = e^Q ∏ E_{E-1}(x_n z)` with `x` real, `∑ |x_n|^E < ∞`, `Q` real of
degree at most `E` with `Q 0 = 0`, and suppose the Taylor coefficients `K + 1, ..., K + E` of `f` vanish. Let `Y` be the
reciprocals of the roots of the truncation of `f` to degree `K`. Then `x` and `Y` have the same power sums in the
degrees `E + 1, ..., E + K`, and `p_E(Y) - p_E(x) = -E Q_E`. -/
theorem gap_reduction_tsum (K : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ E) (hQ0 : Q.eval 0 = 0)
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (canonicalFun E Q x) i = 0) :
    let Y : Multiset ℂ := (truncation (canonicalFun E Q x) K).roots.map (·⁻¹)
    Y.card ≤ K ∧ (∀ y ∈ Y, y ≠ 0) ∧
      (∀ j ∈ Finset.Icc 1 K, ∑' n, (x n : ℂ) ^ (E + j) = (Y.map (· ^ (E + j))).sum) ∧
      (Y.map (· ^ E)).sum - ∑' n, (x n : ℂ) ^ E = -(E : ℂ) * (Q.coeff E : ℂ) := by
  refine reduction_core E K (by omega) Q hQ (fun m ↦ ∑' n, (x n : ℂ) ^ m) _ (canonicalFun_zero hQ0)
    (derivative_taylorSeries_canonicalFun hE hs Q) (fun m hm ↦ ?_) hgap
  rw [map_sub, Polynomial.coeff_coe, coeff_derivative, coeff_map, PowerSeries.coeff_X_pow_mul',
    ite_eq_left hm, PowerSeries.coeff_mk, show E + (m - (E - 1)) = m + 1 by omega]
  rfl

end StageB

/-- **Real truncations**, infinitely many zeros: a gap forces a non-real root of the truncation. -/
theorem exists_nonreal_root_of_gap (E K : ℕ) (hE : Even E) (hE2 : 2 ≤ E) (x : ℕ → ℝ) (hx0 : ∀ n, x n ≠ 0)
    (hs : Summable fun n ↦ |x n| ^ E) (Q : ℝ[X]) (hQ : Q.natDegree ≤ E) (hQ0 : Q.eval 0 = 0) (hQE : Q.coeff E ≤ 0)
    (hgap : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (canonicalFun E Q x) i = 0) :
    ∃ w ∈ (truncation (canonicalFun E Q x) K).roots, w.im ≠ 0 := by
  by_contra! hreal
  obtain ⟨hcard, hne, hp, hpE⟩ := gap_reduction_tsum hE2 hs K Q hQ hQ0 hgap
  set Y : Multiset ℂ := (truncation (canonicalFun E Q x) K).roots.map (·⁻¹) with hY
  obtain ⟨Y', hYY'⟩ := exists_map_ofReal_of_real_roots hreal
  rw [← hY] at hYY'
  have hcast (n : ℕ) : (Y.map (· ^ n)).sum = Complex.ofReal (Y'.map (· ^ n)).sum := by
    rw [← hYY', ← Complex.ofRealHom_eq_coe, map_multiset_sum]
    simp [Multiset.map_map]
  have hcastx (n : ℕ) : ∑' m, (x m : ℂ) ^ n = Complex.ofReal (∑' m, x m ^ n) := by
    simp [Complex.ofReal_tsum]
  have hlt := walk_theorem_tsum E K hE hE2 x Y' hx0 (fun y hy h0 ↦ ?_) (by simpa [← hYY'] using hcard) hs
    fun j hj ↦ ?_
  · rw [hcast, hcastx] at hpE
    have : (Y'.map (· ^ E)).sum - ∑' m, x m ^ E = -(E : ℝ) * Q.coeff E := by exact_mod_cast hpE
    nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  · exact hne y (hYY' ▸ Multiset.mem_map_of_mem _ hy) (by simp [h0])
  · have := hp j hj
    rw [hcast, hcastx] at this
    exact_mod_cast this

/-! ## The class `V_{2p}` -/

/-- For finitely many zeros the canonical product is a polynomial times the exponential of a polynomial. -/
lemma canonicalFun_eq_expPoly {E : ℕ} {x : ℕ → ℝ} {m : ℕ} (hx : ∀ n, m ≤ n → x n = 0) (Q : ℝ[X]) :
    canonicalFun E Q x = expPoly (∏ n ∈ Finset.range m, (1 - C (x n) * X))
      (Q + ∑ n ∈ Finset.range m, ∑ k ∈ Finset.Icc 1 (E - 1), C (x n ^ k / k) * X ^ k) := by
  funext z
  have htprod : ∏' n, weierstrassFactor (E - 1) (x n * z) =
      ∏ n ∈ Finset.range m, weierstrassFactor (E - 1) (x n * z) :=
    tprod_eq_prod fun n hn ↦ by simp [hx n (by simpa using hn)]
  rw [canonicalFun, htprod]
  simp only [expPoly, weierstrassFactor, Finset.prod_mul_distrib, ← Complex.exp_sum, map_prod, map_sub, map_one,
    map_mul, aeval_C, aeval_X, map_add, map_sum, map_pow, Complex.coe_algebraMap]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 3
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- **Real truncations** in `V_{2p}`: if `f` has `2p + 2` consecutive zero coefficients after degree `K` and the
truncation of `f` to degree `K` has only real roots, then `f` is that truncation. -/
theorem InV.eq_truncation_of_gap {p : ℕ} {f : ℂ → ℂ} (hf : InV p f) (K : ℕ)
    (hgap : ∀ i < 2 * p + 2, coeff f (K + 1 + i) = 0) (hreal : ∀ w ∈ (truncation f K).roots, w.im = 0) (w : ℂ) :
    f w = (truncation f K).eval w := by
  obtain ⟨z, N, Q, hz0, hsum, hQ, hQ0, hQE, hprod⟩ := hf
  set E := 2 * p + 2 with hEdef
  have hE : Even E := ⟨p + 1, by omega⟩
  have hE2 : 2 ≤ E := by omega
  set x : ℕ → ℝ := fun n ↦ if (n : ℕ∞) < N then (z n)⁻¹ else 0 with hx
  have hs : Summable fun n ↦ |x n| ^ E := by
    refine hsum.congr fun n ↦ ?_
    simp only [hx]
    split_ifs
    · rw [abs_inv]
    · rw [abs_zero, zero_pow (by omega)]
  have hfx : f = canonicalFun E Q x := by
    funext w
    have hfac : (fun n : ℕ ↦ if (n : ℕ∞) < N then weierstrassFactor (2 * p + 1) (w / z n) else 1) =
        fun n ↦ weierstrassFactor (E - 1) (x n * w) := by
      funext n
      simp only [hx, show E - 1 = 2 * p + 1 by omega]
      split_ifs
      · rw [Complex.ofReal_inv, inv_mul_eq_div]
      · simp
    have h := (hfac ▸ hprod w).tprod_eq
    rw [canonicalFun, h, aeval_eq_eval_map, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have hgap' : ∀ i ∈ Finset.Icc (K + 1) (K + E), coeff (canonicalFun E Q x) i = 0 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have := hgap (i - (K + 1)) (by omega)
    rwa [show K + 1 + (i - (K + 1)) = i by omega, hfx] at this
  rw [hfx] at hreal ⊢
  cases N with
  | top =>
    have hx0 : ∀ n, x n ≠ 0 := fun n ↦ by
      simp only [hx, ENat.natCast_lt_top, ite_true]
      exact inv_ne_zero (hz0 n (ENat.natCast_lt_top n))
    obtain ⟨w, hw, him⟩ := exists_nonreal_root_of_gap E K hE hE2 x hx0 hs Q hQ hQ0 hQE hgap'
    exact absurd (hreal w hw) him
  | coe m =>
    have hxm : ∀ n, m ≤ n → x n = 0 := fun n hn ↦ by
      simp only [hx, Nat.cast_lt, hn.not_gt, ite_false]
    rw [canonicalFun_eq_expPoly hxm] at hgap' hreal ⊢
    set P := ∏ n ∈ Finset.range m, (1 - C (x n) * X) with hP
    set R := Q + ∑ n ∈ Finset.range m, ∑ k ∈ Finset.Icc 1 (E - 1), C (x n ^ k / k) * X ^ k with hR
    have hP0 : P.eval 0 = 1 := by simp [hP, eval_prod]
    have hPs : P.Splits := Splits.prod fun n _ ↦ Splits.of_natDegree_le_one <|
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have hlow : (∑ n ∈ Finset.range m, ∑ k ∈ Finset.Icc 1 (E - 1), C (x n ^ k / k) * X ^ k).natDegree ≤ E - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun n _ ↦ natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.1 hk).2
    have hRdeg : R.natDegree ≤ E := (natDegree_add_le _ _).trans (max_le hQ (hlow.trans (Nat.sub_le _ _)))
    have hR0 : R.eval 0 = 0 := by
      rw [hR, eval_add, hQ0, zero_add, eval_finsetSum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [eval_mul, eval_pow, eval_X, zero_pow (by simp at hk; omega), mul_zero]
    have hRE : R.coeff E ≤ 0 := by
      rwa [hR, coeff_add, coeff_eq_zero_of_natDegree_lt (hlow.trans_lt (by omega)), add_zero]
    obtain ⟨hR', htr⟩ := Hayman274.eq_truncation_of_gap E K hE hE2 P R hP0 hPs hRdeg hR0 hRE hgap' hreal
    rw [← htr, expPoly, hR', map_zero, Complex.exp_zero, mul_one, aeval_eq_eval_map]

/-- The real-truncation case of Problem 2.74: a non-polynomial `f ∈ V_{2p}` has no `2p + 2` consecutive zero Taylor
coefficients starting at `k` if the truncation of `f` below `k` has only real roots. -/
theorem InV.no_gap_of_real_truncation {p : ℕ} {f : ℂ → ℂ} (hf : InV p f)
    (hpoly : ¬ ∃ P : ℂ[X], ∀ w, f w = P.eval w) (k : ℕ) (hreal : ∀ w ∈ (truncation f (k - 1)).roots, w.im = 0) :
    ¬ ∀ i < 2 * p + 2, coeff f (k + i) = 0 := by
  intro hgap
  rcases k with _ | K
  · have h0 : f 0 = 1 := by
      obtain ⟨z, N, Q, -, -, -, hQ0, -, hprod⟩ := hf
      have h : (fun n : ℕ ↦ if (n : ℕ∞) < N then weierstrassFactor (2 * p + 1) (0 / z n) else 1) = fun _ ↦ 1 := by
        funext n
        simp
      have := (h ▸ hprod 0).unique hasProd_one
      simpa [← aeval_eq_eval_map, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hQ0] using this
    simpa [coeff, h0] using hgap 0 (by omega)
  · exact hpoly ⟨_, hf.eq_truncation_of_gap K hgap hreal⟩

/-! ## `V_{2p}` as canonical products -/

/-- Every `f ∈ V_{2p}` is a canonical product of genus `2p + 1`. Zeros of the sequence `x` pad out a finite product. -/
lemma InV.exists_canonicalFun {p : ℕ} {f : ℂ → ℂ} (hf : InV p f) :
    ∃ (x : ℕ → ℝ) (Q : ℝ[X]), (Summable fun n ↦ |x n| ^ (2 * p + 2)) ∧ Q.natDegree ≤ 2 * p + 2 ∧ Q.eval 0 = 0 ∧
      Q.coeff (2 * p + 2) ≤ 0 ∧ f = canonicalFun (2 * p + 2) Q x := by
  obtain ⟨z, N, Q, -, hsum, hQ, hQ0, hQE, hprod⟩ := hf
  refine ⟨fun n ↦ if (n : ℕ∞) < N then (z n)⁻¹ else 0, Q, hsum.congr fun n ↦ ?_, hQ, hQ0, hQE, ?_⟩
  · dsimp only
    split_ifs
    · rw [abs_inv]
    · rw [abs_zero, zero_pow (by omega)]
  funext w
  have hfac : (fun n : ℕ ↦ if (n : ℕ∞) < N then weierstrassFactor (2 * p + 1) (w / z n) else 1) = fun n : ℕ ↦
      weierstrassFactor (2 * p + 2 - 1) ((if (n : ℕ∞) < N then (z n)⁻¹ else 0 : ℝ) * w) := by
    funext n
    rw [show 2 * p + 2 - 1 = 2 * p + 1 by omega]
    split_ifs
    · rw [Complex.ofReal_inv, inv_mul_eq_div]
    · simp
  have h := (hfac ▸ hprod w).tprod_eq
  rw [canonicalFun, h, aeval_eq_eval_map, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-! ## The truncation is a real polynomial -/

/-- A solution of `T' = L T` is fixed by every ring endomorphism fixing `L` and `T 0`. -/
lemma map_eq_self_of_derivative_eq_mul {σ : ℂ →+* ℂ} {T L : ℂ⟦X⟧} (hT : d⁄dX T = L * T) (hL : L.map σ = L)
    (h0 : σ (PowerSeries.coeff 0 T) = PowerSeries.coeff 0 T) : T.map σ = T := by
  ext n
  rw [PowerSeries.coeff_map]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact h0
    have h := congrArg (PowerSeries.coeff n) hT
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
    have hσ : σ (PowerSeries.coeff (n + 1) T * (n + 1)) = PowerSeries.coeff (n + 1) T * (n + 1) := by
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [map_mul, ih a.2 (by omega), ← PowerSeries.coeff_map, hL]
    rw [map_mul, map_add, map_natCast, map_one] at hσ
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) hσ

/-- The reciprocal roots of a truncation of a canonical product are closed under conjugation. -/
lemma map_conj_roots_truncation {E : ℕ} (hE : 2 ≤ E) {x : ℕ → ℝ} (hs : Summable fun n ↦ |x n| ^ E) {Q : ℝ[X]}
    (hQ0 : Q.eval 0 = 0) (K : ℕ) :
    ((truncation (canonicalFun E Q x) K).roots.map (·⁻¹)).map conj =
      (truncation (canonicalFun E Q x) K).roots.map (·⁻¹) := by
  have hT : (taylorSeries (canonicalFun E Q x)).map (starRingEnd ℂ) = taylorSeries (canonicalFun E Q x) := by
    refine map_eq_self_of_derivative_eq_mul (derivative_taylorSeries_canonicalFun hE hs Q) ?_ ?_
    · have hQ' : (((derivative (Q.map Complex.ofRealHom) : ℂ[X]) : ℂ⟦X⟧)).map (starRingEnd ℂ) =
          (derivative (Q.map Complex.ofRealHom) : ℂ[X]) := by
        ext n
        simp [coeff_derivative]
      have hP : (PowerSeries.mk fun k ↦ ∑' n, (x n : ℂ) ^ (E + k)).map (starRingEnd ℂ) =
          .mk fun k ↦ ∑' n, (x n : ℂ) ^ (E + k) := by
        ext n
        simp [Complex.conj_tsum]
      rw [map_sub, map_mul, map_pow, PowerSeries.map_X, hQ', hP]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, canonicalFun_zero hQ0, map_one]
  set A := truncation (canonicalFun E Q x) K with hA
  have hAσ : A.map (starRingEnd ℂ) = A := by
    ext n
    rw [coeff_map, hA, truncation, PowerSeries.coeff_trunc]
    split_ifs
    · rw [← PowerSeries.coeff_map, hT]
    · rw [map_zero]
  have hroots : A.roots.map conj = A.roots := by
    rw [← (IsAlgClosed.splits A).roots_map_of_injective (starRingEnd ℂ).injective, hAσ]
  conv_rhs => rw [← hroots]
  simp only [Multiset.map_map, Function.comp_def, map_inv₀]

end Hayman274
