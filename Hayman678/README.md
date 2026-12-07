# Hayman-Lingham 6.78: the smallest spherical area of f(D)

## The problem

Problem 6.78 in Hayman and Lingham, *Research Problems in Function Theory* ([arXiv 1809.07200](https://arxiv.org/abs/1809.07200)),
posed by Y. Avci:

> Suppose that f in S. Consider the region D(f) on the Riemann sphere which is the stereographic projection of the image of the
> unit disc under f. We can associate with each f in S the spherical area of D(f). What is min{area of D(f)}, f ∈ S, and what is
> the extremal function?

S is the class of functions `f` that are holomorphic and injective on the unit disc `D`, with `f(0) = 0` and `f'(0) = 1`. The 2019
edition says no progress had been reported. I found no later answer.

## The result

**Theorem.** For every `f` in S, the spherical area of `f(D)` is at least half the sphere. Only `f(z) = z` attains it.

With the unit sphere (total area `4π`) the minimum is `2π`. The same argument gives the bound `4πr²/(1+r²)` for the image of the
disc of radius `r`.

The argument is short and uses only classical tools, so it may be known. I could not find it written down.

## The Lean statement

[Challenge.lean](Challenge.lean) imports only Mathlib. `sphMeasure` is Lebesgue measure on `ℂ` with density `4/(1+|w|²)²`, the
area of the unit sphere carried over by stereographic projection. `IsS f` is the class S. It states three theorems:

- `Hayman678.area_ge`: `2π ≤ sphMeasure (f '' ball 0 1)` for every `f` with `IsS f`;
- `Hayman678.area_id`: the identity attains `2π`;
- `Hayman678.eq_id_of_area_eq`: if `f` attains `2π`, then `f z = z` on the disc.

## The proof

Turn the sphere inside out. The map `w ↦ 1/w` preserves spherical area. It carries the part of the sphere that `f(D)` misses
(including `∞`) onto a compact set `E` in the plane: the complement of the image of `{|ζ| > 1}` under `G(ζ) = 1/f(1/ζ)`. Near
infinity `G(ζ) = ζ + b₀ + b₁/ζ + ⋯`.

Grönwall's area theorem says the Euclidean area of `E` is `π(1 - Σ n|b_n|²)`, so at most `π`.

The spherical density `4/(1+|w|²)²` decreases with `|w|`. So among all sets of Euclidean area at most `π`, the unit disc has the
largest spherical area, namely `2π`. Hence `f` misses at most `2π` of the sphere and covers at least `4π - 2π = 2π`.

For equality, `E` must have area exactly `π`. That forces every `b_n` with `n ≥ 1` to vanish, so `E` is a closed disc of radius 1.
The bathtub step then forces its centre to be 0, and `f(z) = z`.

Mathlib has neither the area theorem nor the argument principle. [AreaThm.lean](AreaThm.lean) proves the area theorem without the
Jordan curve theorem:
- A contour integral over `|z| = ρ` evaluates to `2πi` exactly when a point lies in the omitted set. The proof factors out one
  zero and applies Cauchy's theorem to what is left.
- Fubini turns the area of the omitted set into a single contour integral. The inner integral is evaluated with the Cauchy
  transform of a disc, `∫_{|w|<M} (a - w)⁻¹ dA(w) = π·conj a` ([Cauchy.lean](Cauchy.lean)).
- Parseval for the coefficients of `z/f(z)` evaluates that contour integral.

## Files

| File | Content |
|---|---|
| [Challenge.lean](Challenge.lean) | the statement |
| [Defs.lean](Defs.lean) | `sphDensity`, `sphMeasure`, `IsS` (the same text as the challenge) |
| [Common.lean](Common.lean) | the omitted set and the Cauchy-transform statement |
| [Cauchy.lean](Cauchy.lean) | the Cauchy transform of a disc |
| [AreaThm.lean](AreaThm.lean) | Grönwall's area theorem with its equality case |
| [Sphere.lean](Sphere.lean) | total area `4π`, inversion preserves spherical area, the bathtub bounds |
| [Solution.lean](Solution.lean) | assembly |

## Checking

`lake comparator --config Hayman678/comparator.json` confirms that the solution proves exactly the three challenge statements with
the axioms `propext`, `Classical.choice` and `Quot.sound`. The exported proof (66,015 declarations) is also accepted by
[gruszka](https://github.com/jasisz/gruszka), nano-lean, and `con-leche` from the Lean 4.36 toolchain.
