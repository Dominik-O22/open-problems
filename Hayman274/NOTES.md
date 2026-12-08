# Hayman274 developer notes

`Hayman274.no_gap` (`NetFinal.lean`) answers Hayman-Lingham Problem 2.74: no. `Challenge.lean` holds the statement.

```
mise x -- lake exe cache get   # fresh checkout only
mise x -- lake build Hayman274
mise x -- lake comparator --config Hayman274/comparator.json
```

`#print axioms Hayman274.no_gap` lists `propext`, `Classical.choice` and `Quot.sound`. The only `sorry` in this folder
is the one in `Challenge.lean`. The library is in `defaultTargets`.

`weierstrassFactor`, `InV` and `coeff` in `Reduction.lean` must stay identical to those in `Challenge.lean`.

## How the proof splits

Suppose `f` has a gap of length `E = 2p + 2` after degree `K`. Let `T` be its Taylor polynomial of degree `K`, `x` the
reciprocal zeros of `f` and `Y` the reciprocal roots of `T`.

- If all roots of `T` are real, the walk theorems show `f = T` (`InV.no_gap_of_real_truncation`).
- Otherwise the gap makes the power sums of `x` and `Y` agree in degrees `E+1..E+K` and gives `p_E(x) ≤ p_E(Y)`
  (`gap_reduction_tsum`). `Net.sum_pow_lt` proves the strict inequality the other way.
- For finitely many zeros, a failure of that inequality gives `g = P e^Q` in the class with `g - T` vanishing to order
  at least `E + K + 1` at `0`. The net argument bounds the order by `deg T + E` (`Net.order_sub_le_of_class`), by
  counting regions of the upper half plane where `T / g` is not real.
- Infinitely many zeros reduce to finitely many (`Net.exists_finite_of_infinite`).

The lemma and section numbers in the `Net*` docstrings refer to the paper version,
`math-notes/problems/hayman-274-net-proof.md`.

## Files

| File | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean`, `comparator.json` | the statement, and the comparator check of `no_gap` |
| `Walk.lean` | real roots, finitely many zeros: `walk_theorem` |
| `Countable.lean` | real roots, infinitely many zeros: `walk_theorem_tsum` |
| `Reduction.lean` | the definitions, Taylor gap to power sums, the real-truncation case |
| `NetDefs.lean` | `NetData`, tubes, `InnerSectors`, `EndSystem` |
| `NetTube.lean` | tubes are preconnected |
| `NetCrossing.lean` | Lemma 6, two paths with interlaced end points meet |
| `NetPolar.lean` | angle walls in polar coordinates, shared by sectors and ends |
| `NetSectors.lean` | the sectors at `0` |
| `NetEnds.lean` | Lemmas 3 and 4, the ends at `∞` |
| `NetLocal.lean` | Lemma 1, local form at zeros and poles |
| `NetMax.lean` | Lemma 5, maximum principle on regions |
| `NetRetract.lean` | Lemma 7, retraction into a half annulus |
| `NetPlanar.lean` | Lemmas 8 to 10 |
| `NetCount.lean` | Proposition 11 and the bound on the order |
| `NetPerturb.lean` | Lemma 12, infinitely many zeros to finitely many |
| `NetFinal.lean` | Theorems 1 and 3, `no_gap` |

An earlier route through certificates, which only reached gaps starting at `a_k` with `k ≤ 4`, is stored in
`math-notes/lean/hayman274-archive/`.
