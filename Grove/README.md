# Grove's problem: distinct triangle areas

## The problem

Eddie Grove asked on sci.math on 6 March 1990 for a function `t(n)`, linear if possible, such that every convex `n`-gon has a
triangulation with at least `t(n)` triangles of pairwise distinct areas. The question is recorded on David Eppstein's
[Geometry Junkyard](https://ics.uci.edu/~eppstein/junkyard/tri-diff-areas.html). Grove also asked whether some convex polygon
forces three triangles of equal area in every triangulation. I found no later work on either question.

## The result

**Theorem.** Every convex `n`-gon with `n ≥ 3` has a triangulation with at least `(n-2)²/(3n-4)` triangles of pairwise
distinct areas. This is more than `(n-3)/3`, so `t(n)` grows linearly.

The triangulation is a fan: all diagonals from one vertex. The regular `n`-gon shows the truth is at most about `0.6 n`
(exhaustive search up to `n = 16`). So `n/3 - 1 < t(n) ≤ about 0.6 n`. The exact constant and Grove's second question stay
open.

## The Lean statement

[Challenge.lean](Challenge.lean) states the theorem with no reference to fans:

- The polygon is a map `p : Fin n → ℝ × ℝ` in which every three vertices, taken in index order, make a strict left turn. This
  is a strictly convex polygon listed counterclockwise.
- A triangulation is a set of diagonals, no two of which cross, such that every other diagonal crosses one of them. For
  vertices in convex position this is the usual notion. Its triangles are the triples of vertices whose three sides are
  polygon sides or diagonals of the set.
- `Grove.distinct_areas`: some triangulation has a set `S` of triangles with pairwise distinct areas and
  `(n - 2)² ≤ (3n - 4) · |S|`.
- `Grove.linear`: the same with `|S| ≥ n / 5`, which is the linear form of Grove's question.

## The proof

Number the vertices `p_0, …, p_{n-1}` counterclockwise and call `e_i` the edge from `p_i` to `p_{i+1}`. The fan from a vertex
`v` consists of the `n - 2` triangles with apex `v` on the edges that do not touch `v`.

**Pair lemma.** Fix two different edges `e` and `e'`. At most two vertices `v` give the triangles `(v, e)` and `(v, e')` the
same area.

For a fixed edge, the area of the triangle with apex `v` is an affine function of the position of `v`. So the vertices where
the two areas agree lie on the zero set of an affine function. That function is not constant, because two different edges of
a strictly convex polygon never point in the same direction. Its zero set is therefore a line, and a line meets a strictly
convex polygon in at most two vertices.

**Counting.** Count the triples made of a vertex `v` and two edges whose triangles with apex `v` have equal area. By the pair
lemma there are at most `n(n - 1)` of them. Now fix `v` and say its fan has `K_v` distinct areas. By Cauchy–Schwarz the fan
contains at least `((n-2)²/K_v - (n-2))/2` pairs of triangles with equal area. Summing over all `v` gives

```
Σ_v (n-2)²/K_v ≤ 2n(n-1) + n(n-2) = n(3n-4),
```

so some vertex has `K_v ≥ (n-2)²/(3n-4)`.

The same sum shows that at least half of the vertices have fans with about `n/6` distinct areas or more.

In Lean, [Fan.lean](Fan.lean) proves the counting bound for fans and [Solution.lean](Solution.lean) shows that a fan is a
triangulation in the sense of the challenge.

## Checks

- `lake comparator --config Grove/comparator.json`: the Lean kernel accepts the solution, and it proves the challenge
  statements with the axioms `propext`, `Classical.choice` and `Quot.sound` only.
- The exported proof was also accepted by the independent kernels [gruszka](https://github.com/jasisz/gruszka) and
  [nano-lean](https://github.com/sdiehl/nano-lean).
- Before the proof was written, exact-arithmetic computations confirmed the pair lemma and the bound on lattice polygons,
  points on parabolas and hyperbolas, 300 random lattice polygons, and regular polygons up to `n = 49`.

## What this does not settle

- **The constant.** On regular polygons the best fan has `(n-2)/2` distinct areas. On every polygon I tested, the average
  number of vertices per pair of edges in the pair lemma stayed at most 1, not 2. Proving that would give `t(n) ≥ about n/2`.
- **Grove's second question**, whether some polygon forces three equal areas in every triangulation, is untouched.

## Provenance

Claude (Anthropic) found the argument and wrote the Lean proof in Claude Code, under my direction, in December 2026. No human
mathematician has reviewed it. Web searches for the problem and for fan-based arguments found only Eppstein's page. They were
not exhaustive, and the argument is short enough that someone may have known it without publishing it. Corrections and
earlier references are welcome.
