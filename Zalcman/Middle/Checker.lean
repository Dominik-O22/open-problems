module

public import Zalcman.Defs

@[expose] public section

/-!
# The box checker for `D_pos_middle`

A Boolean function over `ℚ` that the kernel evaluates. See `Sound.lean` for its soundness.
-/

namespace Zalcman.Middle

/-- `q ^ n` by plain recursion, so the kernel reduces it without unfolding `Monoid.npow`. -/
def qpow (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => qpow q n * q

/-- A complex number with rational parts. -/
structure CQ where
  re : ℚ
  im : ℚ

namespace CQ

def add (a b : CQ) : CQ := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : CQ) : CQ := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : CQ) : CQ := ⟨a.re, -a.im⟩
def smul (q : ℚ) (a : CQ) : CQ := ⟨q * a.re, q * a.im⟩

def pow (z : CQ) : ℕ → CQ
  | 0 => ⟨1, 0⟩
  | n + 1 => mul (pow z n) z

/-- An upper bound for the modulus: `max + min / 2 ≥ √(u² + v²)`. -/
def ub (a : CQ) : ℚ := max |a.re| |a.im| + min |a.re| |a.im| / 2

end CQ

/-- Coefficient of `z ^ (2k + n)` in the series of `J_n`. -/
def coef (n k : ℕ) : ℚ :=
  qpow (-1) k / (qpow 2 (2 * k + n) * ((k.factorial : ℚ) * ((n + k).factorial : ℚ)))

/-- `C(m, j)` as a rational, through the descending factorial. -/
def chooseQ (m j : ℕ) : ℚ := (m.descFactorial j : ℚ) / (j.factorial : ℚ)

/-- Taylor coefficient `j` at `z0` of the partial sum with `K` terms of the series of `J_n`. -/
def tcoef (n : ℕ) (z0 : CQ) (j : ℕ) : ℕ → CQ
  | 0 => ⟨0, 0⟩
  | K + 1 => (tcoef n z0 j K).add (CQ.smul (coef n K * chooseQ (2 * K + n) j) (z0.pow (2 * K + n - j)))

/-- `∑_{j < J} C(m, j) r^(m - j) ρ^j`. -/
def tpoly (m : ℕ) (r ρ : ℚ) : ℕ → ℚ
  | 0 => 0
  | J + 1 => tpoly m r ρ J + chooseQ m J * qpow r (m - J) * qpow ρ J

/-- Majorant of the Taylor remainder after order `M` of the `K`-term partial sum, on `|z0| ≤ r`,
`|w| ≤ ρ`. -/
def maj (n M : ℕ) (r ρ : ℚ) : ℕ → ℚ
  | 0 => 0
  | K + 1 => maj n M r ρ K + |coef n K| * (qpow (r + ρ) (2 * K + n) - tpoly (2 * K + n) r ρ (M + 1))

/-- `∑_{2 ≤ j < J} ub(c_j) ρ^j`. -/
def midTerms (n : ℕ) (z0 : CQ) (K : ℕ) (ρ : ℚ) : ℕ → ℚ
  | 0 => 0
  | J + 1 => midTerms n z0 K ρ J + if 2 ≤ J then (tcoef n z0 J K).ub * qpow ρ J else 0

/-- Bound on `‖J_n(z0 + w) - c_0 - c_1 w‖` for `|z0| ≤ r`, `|w| ≤ ρ`. -/
def errB (n N M : ℕ) (z0 : CQ) (r ρ : ℚ) : ℚ :=
  midTerms n z0 N ρ (M + 1) + maj n M r ρ N +
    2 * (qpow ((r + ρ) / 2) (2 * N + n) / ((N.factorial : ℚ) * ((n + N).factorial : ℚ)))

/-- Lower bound for `D` on the box with centre `x0 + i y0` and half-width `h`. -/
def lowerB (N M : ℕ) (x0 y0 h : ℚ) : ℚ :=
  let z0 : CQ := ⟨x0, y0⟩
  let ρ := 3 * h / 2
  let r := z0.ub
  let a := tcoef 0 z0 0 N
  let b := tcoef 0 z0 1 N
  let c := tcoef 1 z0 0 N
  let d := tcoef 1 z0 1 N
  let e0 := errB 0 N M z0 r ρ
  let e1 := errB 1 N M z0 r ρ
  let na := a.ub
  let nc := c.ub
  let eA := b.ub * ρ + e0
  let eB := d.ub * ρ + e1
  let F0 := 1 - (a.re * a.re + a.im * a.im) - ((z0.mul c).mul a.conj).re
  let G := (((CQ.smul 2 b).mul a.conj).add (c.mul a.conj)).add
    (((z0.mul d).mul a.conj).add ((z0.mul c).conj.mul b))
  F0 - (|G.re| + |G.im|) * h -
    (2 * na * e0 + eA * eA + r * nc * e0 + r * e1 * na + r * eB * eA + ρ * nc * eA + ρ * eB * na +
      ρ * eB * eA)

/-- The full test of a checked box: the tail condition of `besselJ_tail_bound` for `n ≤ 1` on the
disc `|z| ≤ ub z0 + 3h/2`, and a positive lower bound. -/
def boxCheck (N M : ℕ) (x0 y0 h : ℚ) : Bool :=
  decide (1 ≤ M) && decide (0 ≤ h) &&
    decide (2 * ((CQ.ub ⟨x0, y0⟩ + 3 * h / 2) / 2) ^ 2 ≤ ((N : ℚ) + 1) * ((N : ℚ) + 1)) &&
    decide (0 < lowerB N M x0 y0 h)

/-- A leaf of the cover passes if its box lies in `|z| ≤ 0.7`, in `x ≤ y`, or in `|z| ≥ 6`
(within the closed first quadrant), or if `boxCheck` passes. -/
def leafOK (N M : ℕ) (x0 y0 h : ℚ) : Bool :=
  decide ((x0 + h) ^ 2 + (y0 + h) ^ 2 ≤ 49 / 100) || decide (x0 + h ≤ y0 - h) ||
    (decide (0 ≤ x0 - h) && decide (0 ≤ y0 - h) && decide (36 ≤ (x0 - h) ^ 2 + (y0 - h) ^ 2)) ||
    boxCheck N M x0 y0 h

/-- The shape of a quadtree. -/
inductive QT where
  | leaf
  | node (a b c d : QT)

/-- Checks every leaf of the quadtree `t` on the box with centre `x0 + i y0` and half-width `h`.
The children of a node are the quarters with centres `(x0 ∓ h/2, y0 ∓ h/2)`, in the order
`(-,-), (-,+), (+,-), (+,+)`. -/
def cover (N M : ℕ) : QT → ℚ → ℚ → ℚ → Bool
  | .leaf, x0, y0, h => leafOK N M x0 y0 h
  | .node a b c d, x0, y0, h =>
    cover N M a (x0 - h / 2) (y0 - h / 2) (h / 2) && cover N M b (x0 - h / 2) (y0 + h / 2) (h / 2) &&
      cover N M c (x0 + h / 2) (y0 - h / 2) (h / 2) && cover N M d (x0 + h / 2) (y0 + h / 2) (h / 2)

end Zalcman.Middle
