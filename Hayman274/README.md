# Hayman-Lingham 2.74: no 2p + 2 consecutive zero Taylor coefficients

## The problem

Problem 2.74 in Hayman and Lingham, *Research Problems in Function Theory* ([arXiv 1809.07200](https://arxiv.org/abs/1809.07200)),
posed by J. Williamson:

> Suppose that f(z) = 1 + a_1 z + a_2 z² + ... ∈ U_{2p}. If p = 0 (so that f ∈ U_0) and if f is not a polynomial, it is
> well-known that f cannot have two consecutive Taylor coefficients equal to zero. If p > 0, can an analogous assertion be made?
> Is it true, for example, that the Taylor series of f in U_{2p} cannot have 2p + 2 consecutive coefficients equal to zero?

Here `V_{2p}` is the class of functions `g(z) e^{-a z^{2p+2}}` with `a ≥ 0` and `g` a constant multiple of a real entire function of
genus at most `2p + 1` with only real zeros, and `U_{2p} = V_{2p} - V_{2p-2}`. `V_0` is the Laguerre-Pólya class. The 2019 edition
says no progress had been reported. I found no later answer.

## The result

**Theorem.** Let `f ∈ V_{2p}` with `f(0) = 1`, and suppose `f` is not a polynomial. Then `f` has no `2p + 2` consecutive Taylor
coefficients equal to zero.

So the answer to Williamson's question is yes: the analogous assertion holds, with `2p + 2` in place of `2`. The bound is sharp,
since `e^{-z^{2p+2}}` has `2p + 1` consecutive zero coefficients. The theorem is stated for all of `V_{2p}`, which contains `U_{2p}`.

## The Lean statement

[Challenge.lean](Challenge.lean) imports only Mathlib.
- `weierstrassFactor h w` is the elementary factor `(1 - w) exp(w + w²/2 + ... + w^h/h)`.
- `InV p f` says that `f` is in `V_{2p}` with `f(0) = 1`, written as `f = exp(Q) · ∏ E_{2p+1}(z / z_n)`. Here the `z_n` are real and
  nonzero (finitely or infinitely many, repeated for multiplicity), `Σ |z_n|^{-(2p+2)} < ∞`, and `Q` is a real polynomial of degree
  at most `2p + 2` with `Q(0) = 0` and a nonpositive coefficient of `z^{2p+2}`.
- `coeff f n` is the `n`-th Taylor coefficient at `0`.

```lean
theorem no_gap (p : ℕ) (f : ℂ → ℂ) (hf : InV p f) (hpoly : ¬ ∃ P : Polynomial ℂ, ∀ w, f w = P.eval w) (k : ℕ) :
    ¬ ∀ i < 2 * p + 2, coeff f (k + i) = 0
```

Every function in `V_{2p}` with `f(0) = 1` has this form, and every function of this form is in `V_{2p}`. A product of genus
`q ≤ 2p + 1` equals the genus-`(2p+1)` product times the exponential of a real polynomial of degree at most `2p + 1`.

## The proof

Write `E = 2p + 2`. Suppose `a_{K+1} = ... = a_{K+E} = 0`, and let `T = a_0 + ... + a_K z^K` be the Taylor polynomial before the
gap.

**From coefficients to power sums.** Take logarithmic derivatives. The gap says that the reciprocal zeros `X` of `f` and the
reciprocal roots `Y` of `T` have equal power sums `p_n` for `n = E+1, ..., E+K`, and `p_E(Y) - p_E(X) = E·a ≥ 0`. So it is
enough to show `p_E(X) > p_E(Y)` unless `X = Y`, in which case `f = T`.

**The net of `T/f`.** Let `Φ = T/f` and look at the regions of the upper half plane where `Φ` is not real. If `f - T` vanishes
to order `M` at `0`, then `M` sectors leave the origin, and they lie in `M` different regions.
- **Zeros or ends.** By the maximum principle each region needs a zero of `T` on its boundary, or an end at infinity along
  which `Φ → 0`.
- **Zeros of `T`.** They serve at most `deg T` regions. A complex pair counts exactly like two real roots, so complex roots of
  `T` cost nothing extra.
- **Ends at infinity.** These run along the directions `kπ/E`, alternating between `Φ → 0` and `Φ → ∞`. Because `a ≥ 0` and `E`
  is even, both real directions are of the second kind. A crossing lemma for paths in a half annulus orders the regions and
  their ends, and caps the number of regions that end at infinity without a zero of `T` at `E`.

So `M ≤ deg T + E ≤ K + E`, which contradicts the gap unless `f = T`. Infinitely many zeros reduce to finitely many by moving
`K` of them slightly (inverse function theorem). When `T` has only real roots, a separate integer-walk argument
([Walk.lean](Walk.lean), [Countable.lean](Countable.lean)) shows `f = T` directly.

The crossing lemma is proved with a winding-number argument and needs no Jordan curve theorem. Mathlib has neither the
Jordan curve theorem nor Brouwer's fixed point theorem.

## Files

| File | Content |
|---|---|
| [Challenge.lean](Challenge.lean) | the statement |
| [Solution.lean](Solution.lean) | imports the proof for the comparator |
| [Reduction.lean](Reduction.lean) | the definitions (the same text as the challenge), gap to power sums, the real-root case |
| [Walk.lean](Walk.lean), [Countable.lean](Countable.lean) | the integer-walk theorem for real roots, finitely and infinitely many zeros |
| [NetDefs.lean](NetDefs.lean) | regions, sectors at 0, ends at infinity |
| [NetLocal.lean](NetLocal.lean) | local normal form at zeros and poles, counting regions at a zero |
| [NetSectors.lean](NetSectors.lean), [NetPolar.lean](NetPolar.lean) | the sectors at 0 |
| [NetEnds.lean](NetEnds.lean) | the ends at infinity |
| [NetMax.lean](NetMax.lean) | the maximum principle on regions |
| [NetCrossing.lean](NetCrossing.lean), [NetTube.lean](NetTube.lean), [NetRetract.lean](NetRetract.lean), [NetPlanar.lean](NetPlanar.lean) | the crossing lemma and the planar ordering of regions |
| [NetCount.lean](NetCount.lean) | the region count and the bound on the order |
| [NetPerturb.lean](NetPerturb.lean) | infinitely many zeros reduce to finitely many |
| [NetFinal.lean](NetFinal.lean) | `no_gap` |
| [NOTES.md](NOTES.md) | developer notes |

## History

A first attempt proved the case where `T` has only real roots, by an integer walk: the counting function of `X` against `Y`.
- **Real roots.** Matching power sums force at least `K` sign changes of the walk. Unit steps allow at most `K + 1` and fix the
  signs next to the origin. Integrality is essential here: with real weights instead of unit multiplicities the inequality is
  false.
- **Complex roots.** Several rounds of certificates covered complex roots away from the real axis and gaps starting at
  `a_1, ..., a_4`. Nearly real complex pairs resisted.
- **The net argument.** Counting regions of `T/f` removed that obstacle, since it never distinguishes real roots from complex
  pairs.

Counting the regions cut out by the level curves of a function is a known method, used for example by Bergweiler, Eremenko and
Langley for Wiman's conjecture ([arXiv math/0207229](https://arxiv.org/abs/math/0207229)), and the same objects are the "nets" of
Eremenko and Gabrielov. I did not find the order bound for `f - T` or this answer to 2.74 in the literature. I could not read
Hellerstein and Williamson (Trans. AMS 1977), which surveys describe as being about zeros of derivatives.

Two independent AI referees checked the paper proof before the formalisation. Besides `lake comparator`, the full dependency
closure of `no_gap` was exported with `leanexport` and checked by the independent kernel nanoda 0.4.17 (58,726 declarations,
no errors).
