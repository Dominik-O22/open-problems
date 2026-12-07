module

public import Grove.Fan

@[expose] public section

/-!
# Proof of `Grove/Challenge.lean`

The triangulation is a fan: all diagonals from one vertex `v`. `GroveFan.core` shows that some fan has at least
`(n - 2)² / (3n - 4)` distinct triangle areas; here the fan is shown to be a triangulation in the sense of the challenge,
and its triangles to be those of `GroveFan`.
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


open Finset

section Proof

variable {k : ℕ}

open Classical in
/-- The fan from `v`: all diagonals with an endpoint at `v`. -/
noncomputable def fan (v : Fin (k + 3)) : Finset (Fin (k + 3) × Fin (k + 3)) :=
  univ.filter fun d => IsDiagonal d ∧ (d.1 = v ∨ d.2 = v)

lemma mem_fan {v : Fin (k + 3)} {d : Fin (k + 3) × Fin (k + 3)} :
    d ∈ fan v ↔ IsDiagonal d ∧ (d.1 = v ∨ d.2 = v) := by
  simp [fan]

lemma isDiagonal_iff (x y : Fin (k + 3)) :
    IsDiagonal (x, y) ↔ (x : ℕ) < y ∧ (y : ℕ) ≠ x + 1 ∧ ¬((x : ℕ) = 0 ∧ (y : ℕ) = k + 2) := by
  simp only [IsDiagonal, IsSide, Fin.lt_def, not_or]
  omega

lemma fan_isTriangulation (v : Fin (k + 3)) : IsTriangulation (fan v) := by
  refine ⟨fun d hd => (mem_fan.1 hd).1, ?_, ?_⟩
  · rintro ⟨a, b⟩ hd ⟨c, e⟩ he hx
    have h1 := (mem_fan.1 hd).2
    have h2 := (mem_fan.1 he).2
    simp only [Cross, Fin.lt_def, Fin.ext_iff] at hx h1 h2
    omega
  · rintro ⟨a, b⟩ hd hnot
    have ha : (a : ℕ) ≠ v := fun h => hnot (mem_fan.2 ⟨hd, Or.inl (Fin.ext h)⟩)
    have hb : (b : ℕ) ≠ v := fun h => hnot (mem_fan.2 ⟨hd, Or.inr (Fin.ext h)⟩)
    rw [isDiagonal_iff] at hd
    have hb2 := b.isLt
    have hv2 := v.isLt
    by_cases h1 : (v : ℕ) < a
    · refine ⟨(v, ⟨a + 1, by omega⟩), mem_fan.2 ⟨?_, Or.inl rfl⟩, ?_⟩
      · rw [isDiagonal_iff]; simp only; omega
      · simp only [Cross, Fin.lt_def]; omega
    by_cases h2 : (b : ℕ) < v
    · refine ⟨(⟨a + 1, by omega⟩, v), mem_fan.2 ⟨?_, Or.inr rfl⟩, ?_⟩
      · rw [isDiagonal_iff]; simp only; omega
      · simp only [Cross, Fin.lt_def]; omega
    by_cases h3 : 0 < (a : ℕ)
    · refine ⟨(⟨0, by omega⟩, v), mem_fan.2 ⟨?_, Or.inr rfl⟩, ?_⟩
      · rw [isDiagonal_iff]; simp only; omega
      · simp only [Cross, Fin.lt_def]; omega
    · refine ⟨(v, ⟨k + 2, by omega⟩), mem_fan.2 ⟨?_, Or.inl rfl⟩, ?_⟩
      · rw [isDiagonal_iff]; simp only; omega
      · simp only [Cross, Fin.lt_def]; omega

lemma joined_fan {v x y : Fin (k + 3)} (hxy : x < y) (hv : x = v ∨ y = v) : Joined (fan v) x y := by
  by_cases h : IsSide x y
  · exact Or.inl h
  · exact Or.inr (mem_fan.2 ⟨⟨hxy, h⟩, hv⟩)

/-- Each triangle of the fan from `v` is a triangle of the triangulation `fan v`. -/
lemma fan_triangle (p : Fin (k + 3) → ℝ × ℝ) {v i : Fin (k + 3)} (hi : i ∈ GroveFan.E v) :
    ∃ t, IsTriangle (fan v) t ∧ area p t = GroveFan.f p v i := by
  simp only [GroveFan.E, mem_filter, mem_univ, true_and] at hi
  obtain ⟨hiv, hsv⟩ := hi
  have hs := GroveFan.val_succ i
  have hiv' : (i : ℕ) ≠ v := fun h => hiv (Fin.ext h)
  have hsv' : ((i + 1 : Fin (k + 3)) : ℕ) ≠ v := fun h => hsv (Fin.ext h)
  have hi2 := i.isLt
  have hv2 := v.isLt
  simp only [area, GroveFan.f, GroveFan.A]
  by_cases hw : (i : ℕ) = k + 2
  · simp only [hw, ↓reduceIte] at hs
    refine ⟨(i + 1, v, i), ⟨?_, ?_, joined_fan ?_ (Or.inr rfl), joined_fan ?_ (Or.inl rfl), Or.inl ?_⟩, ?_⟩
    all_goals first
      | (simp only [Fin.lt_def]; omega)
      | (simp only [IsSide]; omega)
      | (congr 2; simp only [Prod.fst_sub, Prod.snd_sub]; ring)
  · simp only [hw, ↓reduceIte] at hs
    by_cases hvi : (v : ℕ) < i
    · refine ⟨(v, i, i + 1), ⟨?_, ?_, joined_fan ?_ (Or.inl rfl), Or.inl ?_, joined_fan ?_ (Or.inl rfl)⟩, ?_⟩
      all_goals first
        | (simp only [Fin.lt_def]; omega)
        | (simp only [IsSide]; omega)
        | rfl
    · refine ⟨(i, i + 1, v), ⟨?_, ?_, Or.inl ?_, joined_fan ?_ (Or.inr rfl), joined_fan ?_ (Or.inr rfl)⟩, ?_⟩
      all_goals first
        | (simp only [Fin.lt_def]; omega)
        | (simp only [IsSide]; omega)
        | (congr 2; simp only [Prod.fst_sub, Prod.snd_sub]; ring)

end Proof

theorem distinct_areas (n : ℕ) (hn : 3 ≤ n) (p : Fin n → ℝ × ℝ) (hp : ConvexPolygon p) :
    ∃ D : Finset (Fin n × Fin n), IsTriangulation D ∧
      ∃ S : Finset (Fin n × Fin n × Fin n), (∀ t ∈ S, IsTriangle D t) ∧
        Set.InjOn (area p) S ∧ (n - 2) ^ 2 ≤ (3 * n - 4) * S.card := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, hv⟩ := GroveFan.core (p := p) hp
  obtain ⟨S, hS, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    {t | IsTriangle (fan v) t} ((GroveFan.E v).image (GroveFan.f p v)) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact fan_triangle p hi)
  refine ⟨fan v, fan_isTriangulation v, S, fun t ht => hS ht, hinj, ?_⟩
  have hc : S.card = ((GroveFan.E v).image (GroveFan.f p v)).card := by
    rw [← himg, card_image_of_injOn hinj]
  rw [hc, show k + 3 - 2 = k + 1 by omega, show 3 * (k + 3) - 4 = 3 * k + 5 by omega]
  exact hv

theorem linear :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → ∀ p : Fin n → ℝ × ℝ, ConvexPolygon p →
      ∃ D : Finset (Fin n × Fin n), IsTriangulation D ∧
        ∃ S : Finset (Fin n × Fin n × Fin n), (∀ t ∈ S, IsTriangle D t) ∧
          Set.InjOn (area p) S ∧ c * n ≤ S.card := by
  refine ⟨1 / 5, by norm_num, fun n hn p hp => ?_⟩
  obtain ⟨D, hD, S, hS, hinj, hle⟩ := distinct_areas n hn p hp
  refine ⟨D, hD, S, hS, hinj, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show 3 * (k + 3) - 4 = 3 * k + 5 by omega] at hle
  have h5 : k + 3 ≤ 5 * S.card := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0] at hle; simp at hle
      · omega
    · by_contra hlt
      push Not at hlt
      nlinarith
  have : ((k + 3 : ℕ) : ℝ) ≤ 5 * S.card := by exact_mod_cast h5
  linarith

end Grove
