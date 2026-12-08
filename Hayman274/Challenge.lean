module

public import Mathlib

@[expose] public section

/-!
# Hayman-Lingham Problem 2.74 (J. Williamson)

V_{2p} = { g(z) exp(-a z^{2p+2}) : a ≥ 0, g a constant multiple of a real entire function of genus at most 2p+1 with only
real zeros }. Question: can f = 1 + a_1 z + ... in U_{2p} = V_{2p} - V_{2p-2} have 2p+2 consecutive zero Taylor
coefficients? (Hayman and Lingham, *Research Problems in Function Theory*, 2019, Problem 2.74.)

Answer: no. `no_gap` states it for every non-polynomial f in V_{2p} with f(0) = 1 (`InV p f`), which covers U_{2p}.
-/

open Complex


namespace Hayman274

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

/-- Problem 2.74: a non-polynomial `f ∈ V_{2p}` with `f(0) = 1` never has `2p+2` consecutive zero Taylor coefficients.
Stated for all of `V_{2p}`; since `U_{2p} ⊆ V_{2p}` and lower levels give stronger bounds, this is equivalent over all `p`
to the book's `U_{2p}` question. -/
theorem no_gap (p : ℕ) (f : ℂ → ℂ) (hf : InV p f) (hpoly : ¬ ∃ P : Polynomial ℂ, ∀ w, f w = P.eval w) (k : ℕ) :
    ¬ ∀ i < 2 * p + 2, coeff f (k + i) = 0 := by
  sorry

end Hayman274
