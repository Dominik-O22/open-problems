# Zalcman's problem: J₀(z) = 1 on rays

## The problem

Problem 2.45 in Hayman and Lingham, *Research Problems in Function Theory* ([arXiv 1809.07200](https://arxiv.org/abs/1809.07200)),
posed by Lawrence Zalcman:

> Is it true that the equation J₀(z) = 1 has at most one solution on each ray from the origin? An affirmative answer would show
> that the exceptional set in a theorem of Delsarte and Lions is, in fact, void.

The 2019 edition says no progress had been reported. I found no later solution.

## The result

**Theorem.** Yes. For every angle θ, the equation `J₀(t e^{iθ}) = 1` has at most one solution `t > 0`.

The proof gives more. Along every ray the function

    Ψ(t) = (|J₀(t e^{iθ})|² - 1) / t²

is strictly increasing in `t > 0`. A root of `J₀ = 1` has `|J₀| = 1`, so `Ψ = 0` there, and an increasing function vanishes at
most once.

The Delsarte-Lions consequence is the problem's own claim. Two roots `r₁λ` and `r₂λ` of `J₀ = 1` with `λ ≠ 0` would lie on one ray,
so the exceptional set of ratios `r₁/r₂` contains only the trivial ratio 1. I have not read Delsarte and Lions.

## The Lean statement

[Challenge.lean](Challenge.lean) imports only Mathlib:

```lean
theorem Zalcman.zalcman (θ : ℝ) :
    {t : ℝ | 0 < t ∧ Complex.besselJ 0 (t * Complex.exp (θ * Complex.I)) = 1}.Subsingleton
```

`Complex.besselJ 0` is Mathlib's `J₀`, and `Subsingleton` means the set has at most one element.

## The proof

Write `z = x + iy` and

    D(z) = 1 - |J₀(z)|² - Re(z J₁(z) conj J₀(z)).

Since `J₀' = -J₁`, differentiating Ψ along the ray `z = t e^{iθ}` gives `t³ Ψ'(t) = 2 D(z)`. So everything reduces to one
inequality, `D(z) > 0` for every `z ≠ 0`. `D` is unchanged under `z ↦ -z` and `z ↦ conj z`, which leaves the quarter plane
`x, y ≥ 0`. Four arguments cover it.

**A power series with signs you can read.** Multiplying the series of `J₀(z)` and `J₀(conj z)` and collecting terms gives

    D(z) = Σ_{N≥2} (N-1)/N!² Σ_l C(N,2l) C(2l,l) (-u/2)^{N-2l} (r/4)^{2l},    u = x² - y²,  r = x² + y².

The inner sums come from the identity `Σ_j C(N,j)² a^j b^{N-j} = Σ_l C(N,2l) C(2l,l) (a+b)^{N-2l} (ab)^l`. When `|x| ≤ |y|`,
`u ≤ 0` and every term is non-negative. The `N = 2` term is at least `r²/32`, so `D > 0` above the diagonal at every distance from
the origin, with no computation. For `|z| ≤ 0.7` the same `N = 2` term beats the whole tail.

**Large |z| from an integral.** Bessel's integral `J₀(z) = π⁻¹ ∫_{-1}^{1} e^{izu} (1 - u²)^{-1/2} du` follows from the series
term by term. For `Re z > 0` the path can be pushed up to the two vertical rays `u = ±1 + iv`, which turns `J₀` and `J₁` into
Laplace integrals:

    J₀(z) = (i/π) [ e^{-iz} ∫₀^∞ e^{-zv} v^{-1/2} (v+2i)^{-1/2} dv  -  e^{iz} ∫₀^∞ e^{-zv} v^{-1/2} (v-2i)^{-1/2} dv ].

Each integral is its leading term `√(π/z)` times `1 + error`, and simple mean-value bounds keep the error below `1/(4|z|)` for
`J₀` and `3/(4|z|)` for `J₁` when `y ≤ x`. Feeding this into `D`, the part that grows like `e^{2y}` comes with the factor
`b - y` for a bounded `b`, so it can never get large and positive. The resulting lower bound for `D` is positive for `|z| ≥ 6` (about 0.17 at `|z| = 6`).

**The rest by a checked computation.** What is left is `0.7 ≤ |z| ≤ 6` below the diagonal. A checker written in Lean covers
the square `[0, 6]²` with a quadtree of 397 boxes, discarding the boxes that the arguments above already handle. On each of the
other 340 boxes it bounds `D` from below. It computes the exact rational Taylor coefficients of the 12-term partial sums of `J₀`
and `J₁` at the box centre, up to order 3. It bounds everything else crudely: higher Taylor orders, the series tail, and the
distance from the centre. The arithmetic is exact, so the smallest lower bound, 0.00027 near `|z| = 0.65`, is as good as any other
positive number. The soundness of the checker is a Lean theorem. Lean's kernel then runs the checker on all 397 boxes (about
43 seconds); `native_decide` is not used.

The ranges overlap, so `D > 0` everywhere.

## Files

| File | Content |
|---|---|
| [Challenge.lean](Challenge.lean) | the statement |
| [Solution.lean](Solution.lean) | assembles the proof of `Zalcman.zalcman` |
| [Defs.lean](Defs.lean) | `J0`, `J1`, `D` and the Laplace representation as a statement |
| [Basic.lean](Basic.lean) | symmetries and `J₀' = -J₁` |
| [Series.lean](Series.lean) | the series of `D`, the region above the diagonal, and `\|z\| ≤ 0.7` |
| [Reduction.lean](Reduction.lean) | from `D > 0` to Ψ increasing to the theorem |
| [Laplace.lean](Laplace.lean) | Bessel's integral and the Laplace representation |
| [Large.lean](Large.lean) | `\|z\| ≥ 6` |
| [Middle/](Middle) | the checker, its soundness proof, the generated cover, and the Python scripts that built it |
| [Vendor/BesselJ.lean](Vendor/BesselJ.lean) | the power series of `J_n` with a tail bound, from [SymLean](https://github.com/lean-dojo/SymLean) (Apache-2.0), unchanged |

## Checking

`lake comparator --config Zalcman/comparator.json` confirms that the solution proves exactly the challenge statement with the
axioms `propext`, `Classical.choice` and `Quot.sound`. The exported proof (53,020 declarations) is also accepted by three
independent kernels: [gruszka](https://github.com/jasisz/gruszka), nano-lean, and `con-leche` from the Lean 4.36 toolchain.

## History

The first proof (December 2026) was computer-assisted outside Lean. It used the same series for small `|z|`, interval arithmetic
(Arb) on about 19.6 million boxes for `0.7 ≤ |z| ≤ 21`, and Olver's error bounds for Hankel's expansion beyond. Two ideas made a
Lean proof practical. The sign pattern of the series removes the upper half of the quarter plane. Error bounds proved directly from
the Laplace integrals move the large-`|z|` range down from 21 to 6. Together they shrink the computed part to a few hundred boxes.
