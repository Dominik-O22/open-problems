# Open problems, solved in Lean

Results on open mathematical problems, each proved in Lean 4 and checked against a separate statement file. One folder per
problem. Each folder has a `Challenge.lean` with the statement and `sorry`, a `Solution.lean` that proves the same statement,
and a `README.md` with the problem, the proof idea and its history.

| Problem | Result | Folder |
|---|---|---|
| Grove (1990): triangulations of convex polygons with many distinct triangle areas | `t(n)` is linear: every convex `n`-gon has a triangulation with at least `(n-2)²/(3n-4) > (n-3)/3` triangles of pairwise distinct areas | [Grove](Grove) |
| Zalcman (Hayman-Lingham 2.45): roots of `J₀(z) = 1` on rays | Yes, at most one root on each ray from the origin, and `(\|J₀(te^{iθ})\|² - 1)/t²` is strictly increasing in `t` | [Zalcman](Zalcman) |
| Avci (Hayman-Lingham 6.78): smallest spherical area of `f(D)` for `f` in the class S | Half the sphere, attained only by `f(z) = z` | [Hayman678](Hayman678) |
| Williamson (Hayman-Lingham 2.74): can `f = 1 + a₁z + ⋯` in `U_{2p}` have `2p + 2` consecutive zero Taylor coefficients? | No: no non-polynomial `f` in `V_{2p}` has them, and `e^{-z^{2p+2}}` with `2p + 1` is sharp | [Hayman274](Hayman274) |

## Build and check

Lean 4.36.0 and Mathlib v4.36.0, nothing else. One file of [SymLean](https://github.com/lean-dojo/SymLean) (Apache-2.0)
is copied into `Zalcman/Vendor`.

```
lake exe cache get
lake build
lake comparator --config Grove/comparator.json
lake comparator --config Zalcman/comparator.json
lake comparator --config Hayman678/comparator.json
lake comparator --config Hayman274/comparator.json
```

The comparator checks that the solution proves exactly the statements in the challenge file, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Provenance

AI agents (Claude, by Anthropic, in Claude Code) found the arguments and wrote the Lean code under my direction. No human
mathematician has reviewed them. The Lean statements are the claims; the prose is an explanation.

Licence: Apache-2.0.
