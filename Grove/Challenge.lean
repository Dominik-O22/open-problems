module

public import Mathlib

@[expose] public section

/-!
# Grove's problem: distinct triangle areas in triangulations of convex polygons

Grove asked (sci.math, 1990; recorded in Eppstein's Geometry Junkyard) for a function `t(n)`, linear if possible, such
that every convex `n`-gon has a triangulation with at least `t(n)` triangles of pairwise distinct areas.

The polygon has vertices `p 0, …, p (n - 1)` in counterclockwise order. Because the vertices are in convex position, a
triangulation is determined by its diagonals, and is described combinatorially: a set of diagonals, no two crossing, to which
no further diagonal can be added. Its triangles are the triples of vertices whose three sides are sides of the polygon or
diagonals of the triangulation.
-/

namespace Grove

variable {n : ℕ}

/-- The points `p 0, …, p (n - 1)` are the vertices of a strictly convex polygon in counterclockwise order: any three of them,
taken in index order, make a strict left turn. -/
def ConvexPolygon (p : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k →
    0 < (p j - p i).1 * (p k - p i).2 - (p j - p i).2 * (p k - p i).1

/-- For `a < b`, the vertices `a` and `b` are joined by a side of the polygon. -/
def IsSide (a b : Fin n) : Prop :=
  (b : ℕ) = a + 1 ∨ ((a : ℕ) = 0 ∧ (b : ℕ) = n - 1)

/-- A diagonal `(a, b)`, written with `a < b`: two vertices that are not joined by a side. -/
def IsDiagonal (d : Fin n × Fin n) : Prop :=
  d.1 < d.2 ∧ ¬ IsSide d.1 d.2

/-- Two diagonals cross when their endpoints alternate around the polygon. -/
def Cross (d e : Fin n × Fin n) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- `D` is the set of diagonals of a triangulation: its members are diagonals, no two of them cross, and every other diagonal
crosses one of them. -/
def IsTriangulation (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ d ∈ D, IsDiagonal d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Cross d e) ∧
    ∀ d, IsDiagonal d → d ∉ D → ∃ e ∈ D, Cross d e

/-- For `a < b`, the vertices `a` and `b` are joined by a side of the polygon or by a diagonal in `D`. -/
def Joined (D : Finset (Fin n × Fin n)) (a b : Fin n) : Prop :=
  IsSide a b ∨ (a, b) ∈ D

/-- `(a, b, c)` with `a < b < c` is a triangle of the triangulation `D`: its three sides are sides of the polygon or
diagonals in `D`. -/
def IsTriangle (D : Finset (Fin n × Fin n)) (t : Fin n × Fin n × Fin n) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ Joined D t.1 t.2.1 ∧ Joined D t.2.1 t.2.2 ∧ Joined D t.1 t.2.2

/-- The area of the triangle with vertices `p a`, `p b`, `p c`. -/
noncomputable def area (p : Fin n → ℝ × ℝ) (t : Fin n × Fin n × Fin n) : ℝ :=
  |(p t.2.1 - p t.1).1 * (p t.2.2 - p t.1).2 - (p t.2.1 - p t.1).2 * (p t.2.2 - p t.1).1| / 2

/-- Every convex `n`-gon has a triangulation with a set `S` of triangles of pairwise distinct areas,
where `(n - 2)² ≤ (3n - 4) · |S|`. -/
theorem distinct_areas (n : ℕ) (hn : 3 ≤ n) (p : Fin n → ℝ × ℝ) (hp : ConvexPolygon p) :
    ∃ D : Finset (Fin n × Fin n), IsTriangulation D ∧
      ∃ S : Finset (Fin n × Fin n × Fin n), (∀ t ∈ S, IsTriangle D t) ∧
        Set.InjOn (area p) S ∧ (n - 2) ^ 2 ≤ (3 * n - 4) * S.card := by
  sorry

/-- Grove's question has a positive answer: `t(n)` grows linearly. Every convex `n`-gon has a triangulation with at least
`n / 5` triangles of pairwise distinct areas. -/
theorem linear :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → ∀ p : Fin n → ℝ × ℝ, ConvexPolygon p →
      ∃ D : Finset (Fin n × Fin n), IsTriangulation D ∧
        ∃ S : Finset (Fin n × Fin n × Fin n), (∀ t ∈ S, IsTriangle D t) ∧
          Set.InjOn (area p) S ∧ c * n ≤ S.card := by
  sorry

end Grove
