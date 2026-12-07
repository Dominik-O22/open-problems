module

public import Mathlib

@[expose] public section

open Finset

/-! Grove's problem: some fan of a convex `n`-gon has at least `(n-2)²/(3n-4)` distinct areas.

Proof: for two edges `i ≠ j`, the vertices `v` with `area(v, i) = area(v, j)` satisfy one affine
equation in `p v`, whose zero set is a line (the edge directions differ), so there are at most two
(no three vertices are collinear). Counting equal pairs over all fans and applying Cauchy-Schwarz in
each fan gives the bound. Vertices are indexed by `Fin (k + 3)`, where `i + 1` wraps around. -/

namespace GroveFan

variable {k : ℕ} (p : Fin (k + 3) → ℝ × ℝ)

/-- Twice the signed area of the triangle `(p v, p i, p (i + 1))`. -/
def A (v i : Fin (k + 3)) : ℝ :=
  (p i - p v).1 * (p (i + 1) - p v).2 - (p i - p v).2 * (p (i + 1) - p v).1

/-- Strict convexity, counterclockwise: every triple in index order turns left. -/
def Conv : Prop := ∀ i j l : Fin (k + 3), i < j → j < l →
  0 < (p j - p i).1 * (p l - p i).2 - (p j - p i).2 * (p l - p i).1

/-- Edges of the fan from `v`: those not containing `v`. -/
def E (v : Fin (k + 3)) : Finset (Fin (k + 3)) := univ.filter fun i => i ≠ v ∧ i + 1 ≠ v

/-- Area of the fan triangle on edge `i`. -/
noncomputable def f (v i : Fin (k + 3)) : ℝ := |A p v i| / 2

/-- Ordered pairs of fan edges with equal areas. -/
noncomputable def Pc (v : Fin (k + 3)) : ℕ :=
  #(((E v) ×ˢ (E v)).filter fun x => f p v x.1 = f p v x.2)

lemma val_succ (i : Fin (k + 3)) :
    ((i + 1 : Fin (k + 3)) : ℕ) = if (i : ℕ) = k + 2 then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

variable {p}

/-- No three vertices are collinear. -/
lemma noncol (hc : Conv p) {a b c : Fin (k + 3)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((p b).1 - (p a).1) * ((p c).2 - (p a).2) - ((p b).2 - (p a).2) * ((p c).1 - (p a).1) ≠ 0 := by
  intro h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | (exfalso; simp only [Fin.lt_def] at h1 h2 h3; omega)
    | (have := hc _ _ _ h1 h3; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)
    | (have := hc _ _ _ h2 h3; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)
    | (have := hc _ _ _ h1 h2; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)
    | (have := hc _ _ _ h3 h2; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)
    | (have := hc _ _ _ h2 h1; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)
    | (have := hc _ _ _ h3 h1; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith)

/-- Every vertex off edge `i` lies strictly to its left. -/
lemma A_pos (hc : Conv p) {v i : Fin (k + 3)} (h1 : v ≠ i) (h2 : v ≠ i + 1) : 0 < A p v i := by
  unfold A
  have hv := v.isLt
  have e1 : (v : ℕ) ≠ i := fun h => h1 (Fin.ext h)
  have e2 : (v : ℕ) ≠ ((i + 1 : Fin (k + 3)) : ℕ) := fun h => h2 (Fin.ext h)
  rw [val_succ] at e2
  by_cases hl : (i : ℕ) = k + 2
  · simp only [hl, ↓reduceIte] at e2
    have h0 : i + 1 = 0 := Fin.ext (by simp [val_succ, hl])
    rw [h0]
    have := hc 0 v i (by rw [Fin.lt_def, Fin.val_zero]; omega)
      (by rw [Fin.lt_def]; omega)
    simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith
  · simp only [hl, ↓reduceIte] at e2
    have hs : ((i + 1 : Fin (k + 3)) : ℕ) = i + 1 := by simp [val_succ, hl]
    rcases Nat.lt_or_gt_of_ne e1 with h | h
    · have := hc v i (i + 1) (by rw [Fin.lt_def]; omega)
        (by rw [Fin.lt_def, hs]; omega)
      simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
      linarith
    · have := hc i (i + 1) v (by rw [Fin.lt_def, hs]; omega)
        (by rw [Fin.lt_def, hs]; omega)
      simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
      linarith

lemma succ_succ_ne (i : Fin (k + 3)) : i + 1 + 1 ≠ i ∧ i + 1 + 1 ≠ i + 1 := by
  have hi := i.isLt
  constructor <;> intro h <;> have h' := congrArg Fin.val h <;> simp only [val_succ] at h' <;>
    split_ifs at h' <;> omega

lemma dir_ne_succ (hc : Conv p) (i : Fin (k + 3)) :
    p (i + 1) - p i ≠ p (i + 1 + 1) - p (i + 1) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  obtain ⟨n1, n2⟩ := succ_succ_ne i
  have := A_pos hc n1 n2
  unfold A at this
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  have e1 : (p (i + 1 + 1)).1 = 2 * (p (i + 1)).1 - (p i).1 := by linarith
  have e2 : (p (i + 1 + 1)).2 = 2 * (p (i + 1)).2 - (p i).2 := by linarith
  rw [e1, e2] at this
  linarith

/-- Distinct edges have distinct direction vectors. -/
lemma dir_ne (hc : Conv p) {i j : Fin (k + 3)} (hij : i ≠ j) :
    p (i + 1) - p i ≠ p (j + 1) - p j := by
  intro h
  by_cases hj : j = i + 1
  · subst hj; exact dir_ne_succ hc i h
  by_cases hi : i = j + 1
  · subst hi; exact dir_ne_succ hc j h.symm
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  have a1 := A_pos hc (Ne.symm hij) hj
  have a2 := A_pos hc hij hi
  unfold A at a1 a2
  simp only [Prod.fst_sub, Prod.snd_sub] at a1 a2
  have e1 : (p (i + 1)).1 = (p i).1 + ((p (j + 1)).1 - (p j).1) := by linarith
  have e2 : (p (i + 1)).2 = (p i).2 + ((p (j + 1)).2 - (p j).2) := by linarith
  rw [e1, e2] at a1
  linarith

/-- Pair lemma: two distinct edges have equal fan areas from at most two vertices. -/
lemma pair (hc : Conv p) {i j : Fin (k + 3)} (hij : i ≠ j) :
    #(univ.filter fun v => i ∈ E v ∧ j ∈ E v ∧ f p v i = f p v j) ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hcc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
  simp only [E, mem_filter, mem_univ, true_and] at ha hb hcc
  have key : ∀ v, (i ≠ v ∧ i + 1 ≠ v) → (j ≠ v ∧ j + 1 ≠ v) → f p v i = f p v j →
      A p v i = A p v j := by
    intro v hi hj hf
    have p1 := A_pos hc (Ne.symm hi.1) (Ne.symm hi.2)
    have p2 := A_pos hc (Ne.symm hj.1) (Ne.symm hj.2)
    unfold f at hf
    rw [abs_of_pos p1, abs_of_pos p2] at hf
    linarith
  have ea := key a ha.1 ha.2.1 ha.2.2
  have eb := key b hb.1 hb.2.1 hb.2.2
  have ec := key c hcc.1 hcc.2.1 hcc.2.2
  have hw := dir_ne hc hij
  apply noncol hc hab hac hbc
  unfold A at ea eb ec
  simp only [Prod.fst_sub, Prod.snd_sub] at ea eb ec
  have hw' : (p (i + 1)).1 - (p i).1 - ((p (j + 1)).1 - (p j).1) ≠ 0 ∨
      (p (i + 1)).2 - (p i).2 - ((p (j + 1)).2 - (p j).2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> linarith [hcon.1, hcon.2]
  rcases hw' with hw1 | hw2
  · refine (mul_eq_zero.mp ?_).resolve_left hw1
    linear_combination ((p b).1 - (p a).1) * (ec - ea) - ((p c).1 - (p a).1) * (eb - ea)
  · refine (mul_eq_zero.mp ?_).resolve_left hw2
    linear_combination ((p b).2 - (p a).2) * (ec - ea) - ((p c).2 - (p a).2) * (eb - ea)

/-- Cauchy-Schwarz: `#s² ≤ #(distinct values) · #(ordered pairs with equal values)`. -/
lemma cs {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    #s ^ 2 ≤ #(s.image g) * #((s ×ˢ s).filter fun x => g x.1 = g x.2) := by
  have h1 : #s = ∑ y ∈ s.image g, #(s.filter fun a => g a = y) := card_eq_sum_card_image g s
  have h2 : #((s ×ˢ s).filter fun x => g x.1 = g x.2) =
      ∑ y ∈ s.image g, #(s.filter fun a => g a = y) ^ 2 := by
    refine (card_eq_sum_card_fiberwise (f := fun x : ι × ι => g x.1) ?_).trans
      (sum_congr rfl fun y _ => ?_)
    · intro x hx
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hx
      exact mem_image_of_mem g hx.1.1
    · rw [sq, ← card_product]
      congr 1
      ext ⟨x1, x2⟩
      simp only [mem_filter, mem_product]
      aesop
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

lemma card_E (v : Fin (k + 3)) : #(E v) = k + 1 := by
  have h : E v = (univ.erase v).erase (v - 1) := by
    ext i
    simp only [E, mem_filter, mem_univ, true_and, mem_erase, ne_eq, eq_sub_iff_add_eq]
    tauto
  have hne : v - 1 ≠ v := by
    intro h
    rw [sub_eq_self] at h
    exact absurd h (by simp)
  rw [h, card_erase_of_mem (by simp [hne]), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  omega

/-- Sum over all fans of the equal ordered pairs, diagonal included. -/
lemma sum_Pc (hc : Conv p) :
    ∑ v, Pc p v ≤ 2 * ((k + 3) * (k + 3) - (k + 3)) + (k + 3) * (k + 1) := by
  -- split each Pc into diagonal and off-diagonal pairs
  have split : ∀ v, Pc p v ≤ (k + 1) +
      #((univ : Finset (Fin (k + 3) × Fin (k + 3))).filter fun x =>
        x.1 ∈ E v ∧ x.2 ∈ E v ∧ x.1 ≠ x.2 ∧ f p v x.1 = f p v x.2) := by
    intro v
    unfold Pc
    rw [← card_filter_add_card_filter_not (fun x : Fin (k + 3) × Fin (k + 3) => x.1 = x.2)]
    gcongr
    · rw [← card_E v]
      refine card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      · simp only [coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hx
        exact hx.1.1.1
      · simp only [coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext hxy (by rw [← hx.2, ← hy.2, hxy])
    · apply le_of_eq
      ext x
      simp only [mem_filter, mem_product, mem_univ, true_and]
      tauto
  calc ∑ v, Pc p v
      ≤ ∑ v : Fin (k + 3), ((k + 1) +
          #((univ : Finset (Fin (k + 3) × Fin (k + 3))).filter fun x =>
            x.1 ∈ E v ∧ x.2 ∈ E v ∧ x.1 ≠ x.2 ∧ f p v x.1 = f p v x.2)) :=
        sum_le_sum fun v _ => split v
    _ = (k + 3) * (k + 1) + ∑ x : Fin (k + 3) × Fin (k + 3),
          #(univ.filter fun v => x.1 ∈ E v ∧ x.2 ∈ E v ∧ x.1 ≠ x.2 ∧ f p v x.1 = f p v x.2) := by
        rw [sum_add_distrib]
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        congr 1
        simp only [card_filter]
        exact sum_comm
    _ ≤ (k + 3) * (k + 1) + ∑ x : Fin (k + 3) × Fin (k + 3), if x.1 = x.2 then 0 else 2 := by
        gcongr with x
        split_ifs with hx
        · simp [hx]
        · refine le_trans (card_le_card fun v hv => ?_) (pair hc hx)
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact ⟨hv.1, hv.2.1, hv.2.2.2⟩
    _ = 2 * ((k + 3) * (k + 3) - (k + 3)) + (k + 3) * (k + 1) := by
        rw [add_comm]
        congr 1
        rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_comm]
        congr 1
        have : (univ : Finset (Fin (k + 3) × Fin (k + 3))).filter (fun x => ¬ x.1 = x.2) =
            (univ : Finset (Fin (k + 3))).offDiag := by
          ext x; simp [mem_offDiag]
        rw [this, offDiag_card, card_univ, Fintype.card_fin]

theorem core (hc : Conv p) :
    ∃ v : Fin (k + 3), (k + 1) ^ 2 ≤ (3 * k + 5) * #((E v).image (f p v)) := by
  by_contra hne
  push Not at hne
  have lower : ∀ v, 3 * k + 6 ≤ Pc p v := by
    intro v
    have h1 : (k + 1) ^ 2 ≤ #((E v).image (f p v)) * Pc p v := by
      have := cs (E v) (f p v)
      rwa [card_E] at this
    have h2 := hne v
    by_contra hlt
    push Not at hlt
    have h3 : #((E v).image (f p v)) * Pc p v ≤ #((E v).image (f p v)) * (3 * k + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hup := sum_Pc hc
  have hlow : (k + 3) * (3 * k + 6) ≤ ∑ v, Pc p v := by
    calc (k + 3) * (3 * k + 6) = ∑ _v : Fin (k + 3), (3 * k + 6) := by simp
      _ ≤ ∑ v, Pc p v := sum_le_sum fun v _ => lower v
  have hsq : (k + 3) * (k + 3) - (k + 3) = (k + 3) * (k + 2) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_left _ (by omega))]
    ring
  rw [hsq] at hup
  nlinarith

end GroveFan

