module

public import Mathlib

@[expose] public section

/-!
# Hayman-Lingham 2.74, real truncations: the walk theorem

Let `E ≥ 2` be even, `X`, `Y` two different finite multisets of nonzero reals with `|Y| ≤ K`, and suppose the power sums
of `X` and `Y` agree in the degrees `E + 1, ..., E + K`. Then the degree-`E` power sum of `X` is the larger one
(`walk_theorem`).

Proof. On each half-line (the negative one reflected to the positive one) put
`W(t) = #{x ∈ X : x ≥ t} - #{y ∈ Y : y ≥ t}`, a step function. Abel summation gives
`Σ_X F - Σ_Y F = ∑ W · (F(right) - F(left))` over the steps of both sides, so a polynomial `F` whose derivative has the
right sign on every step makes the left side positive.

* `state` reads the walk from far away towards `0`. It records the sign `σ` of the last nonzero value and a point at
  every sign change. `Y` accounts for all downward movement, so there are at most `#Y` (on that side) sign changes, and
  one less if `σ = -1`.
* Orthogonality (the power sum hypothesis) forces at least `K` sign changes on the whole line.
* Together these force `σ ≠ -1` on both sides. Then `F' = x^(E-1) h`, with `h` vanishing at the sign changes and
  `h 0 = 1`, proves the claim.

The last two bullets are `core`, which `Hayman274.Countable` reuses for countably infinite `X`.
-/

namespace Hayman274

open Polynomial Set

/-! ## One side: the walk on `(0, ∞)` -/

/-- A step of the walk: it has the value `w` on the interval `(lo, hi)`. -/
structure Seg where
  lo : ℝ
  hi : ℝ
  w : ℤ

/-- The steps of the walk with jumps `μ a` at the points `a` of an increasing list `L`, to the right of `lo`. The value
just left of `a` is the total weight of `a` and all later points. -/
def segs (μ : ℝ → ℤ) : ℝ → List ℝ → List Seg
  | _, [] => []
  | lo, a :: L => ⟨lo, a, ((a :: L).map μ).sum⟩ :: segs μ a L

/-- Reading one more step (nearer to `0`, ending at `a`, with value `W`): update the list of sign change points and the
sign of the last nonzero value. -/
def step (a : ℝ) (W : ℤ) (p : List ℝ × ℤ) : List ℝ × ℤ :=
  if W = 0 then p else if p.2 = 0 ∨ W.sign = p.2 then (p.1, W.sign) else (a :: p.1, W.sign)

/-- The sign change points of the walk and the sign of its nonzero value nearest to `0`. -/
def state (μ : ℝ → ℤ) : List ℝ → List ℝ × ℤ
  | [] => ([], 0)
  | a :: L => step a ((a :: L).map μ).sum (state μ L)

/-- The total downward movement of the walk. -/
def descent (μ : ℝ → ℤ) (L : List ℝ) : ℤ := (L.map fun a ↦ max 0 (-μ a)).sum

/-- The polynomial with value `1` at `0` and simple roots at the points of `zs`. -/
noncomputable def rootPoly (zs : List ℝ) : ℝ[X] := (zs.map fun z ↦ 1 - C z⁻¹ * X).prod

lemma eval_rootPoly (zs : List ℝ) (t : ℝ) : (rootPoly zs).eval t = (zs.map fun z ↦ 1 - z⁻¹ * t).prod := by
  simp [rootPoly, eval_list_prod, Function.comp_def]

lemma natDegree_rootPoly (zs : List ℝ) : (rootPoly zs).natDegree ≤ zs.length := by
  induction zs with
  | nil => simp [rootPoly]
  | cons z zs ih =>
    have h1 : (1 - C z⁻¹ * X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simpa using natDegree_C_mul_X_pow_le z⁻¹ 1
    simp only [rootPoly, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    exact natDegree_mul_le.trans (by omega)

lemma eval_rootPoly_zero (zs : List ℝ) : (rootPoly zs).eval 0 = 1 := by
  simp [eval_rootPoly]

/-- Left of all its roots `rootPoly` is positive. -/
lemma rootPoly_pos {zs : List ℝ} {t : ℝ} (h : ∀ z ∈ zs, 0 < z ∧ t < z) : 0 < (rootPoly zs).eval t := by
  rw [eval_rootPoly]
  refine List.prod_pos fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h0, ht⟩ := h z hz
  rw [sub_pos, inv_mul_lt_one₀ h0]
  exact ht

lemma rootPoly_pos_neg {zs : List ℝ} {t : ℝ} (h : ∀ z ∈ zs, 0 < z) (ht : 0 < t) : 0 < (rootPoly zs).eval (-t) :=
  rootPoly_pos fun z hz ↦ ⟨h z hz, by linarith [h z hz]⟩

lemma mem_segs {μ : ℝ → ℤ} {lo : ℝ} {L : List ℝ} (hL : L.Pairwise (· < ·)) (hlo : ∀ a ∈ L, lo < a) {s : Seg}
    (hs : s ∈ segs μ lo L) : lo ≤ s.lo ∧ s.lo < s.hi := by
  induction L generalizing lo with
  | nil => simp [segs] at hs
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨le_rfl, hlo a List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hL.2 hL.1 hs
      exact ⟨(hlo a List.mem_cons_self).le.trans h1, h2⟩

lemma descent_nonneg (μ : ℝ → ℤ) (L : List ℝ) : 0 ≤ descent μ L :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_left _ _

/-- The invariant of `state`. -/
structure Inv (μ : ℝ → ℤ) (lo : ℝ) (L : List ℝ) : Prop where
  mem : ∀ z ∈ (state μ L).1, z ∈ L
  sign : (state μ L).2 = -1 ∨ (state μ L).2 = 0 ∨ (state μ L).2 = 1
  current : 0 ≤ (state μ L).2 * (L.map μ).sum
  pos : ∀ s ∈ segs μ lo L, s.w ≠ 0 → ∀ t ∈ Ioo s.lo s.hi,
    0 < ((state μ L).2 : ℝ) * s.w * (rootPoly (state μ L).1).eval t
  of_zero : (state μ L).2 = 0 → (state μ L).1 = [] ∧ (L.map μ).sum = 0
  of_neg : (state μ L).2 = -1 → ((state μ L).1.length : ℤ) + 1 ≤ descent μ L
  of_pos : (state μ L).2 = 1 → ((state μ L).1.length : ℤ) ≤ descent μ L ∧
    ((L.map μ).sum = 0 → ((state μ L).1.length : ℤ) + 1 ≤ descent μ L)

lemma inv (μ : ℝ → ℤ) {lo : ℝ} {L : List ℝ} (h0 : 0 ≤ lo) (hL : L.Pairwise (· < ·)) (hlo : ∀ a ∈ L, lo < a) :
    Inv μ lo L := by
  induction L generalizing lo with
  | nil => constructor <;> simp [state, segs]
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    have ha : 0 < a := h0.trans_lt (hlo a List.mem_cons_self)
    have I := ih ha.le hL.2 hL.1
    have hzs : ∀ z ∈ (state μ L).1, a < z := fun z hz ↦ hL.1 z (I.mem z hz)
    have hhead : ∀ t ∈ Ioo lo a, 0 < (rootPoly (state μ L).1).eval t := fun t ht ↦
      rootPoly_pos fun z hz ↦ ⟨ha.trans (hzs z hz), ht.2.trans (hzs z hz)⟩
    have hsum : ((a :: L).map μ).sum = μ a + (L.map μ).sum := by simp
    have hdesc : descent μ (a :: L) = max 0 (-μ a) + descent μ L := by simp [descent]
    have hmax1 : (0 : ℤ) ≤ max 0 (-μ a) := le_max_left _ _
    have hmax2 : -μ a ≤ max 0 (-μ a) := le_max_right _ _
    have hD0 := descent_nonneg μ L
    obtain ⟨W, hW⟩ : ∃ W, ((a :: L).map μ).sum = W := ⟨_, rfl⟩
    rw [hW] at hsum
    have hstate : state μ (a :: L) = step a W (state μ L) := by rw [← hW]; rfl
    by_cases hW0 : W = 0
    · have hst : state μ (a :: L) = state μ L := by rw [hstate, step, ite_eq_left hW0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hst, hW]
      · exact fun z hz ↦ List.mem_cons_of_mem _ (I.mem z hz)
      · exact I.sign
      · rw [hW0, mul_zero]
      · intro s hs hw t ht
        rw [segs, hW] at hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact absurd hW0 hw
        · exact I.pos s hs hw t ht
      · exact fun h ↦ ⟨(I.of_zero h).1, hW0⟩
      · intro h
        have := I.of_neg h
        omega
      · intro h
        have hcur := I.current
        rw [h, one_mul] at hcur
        have h1 := I.of_pos h
        have : ((state μ L).1.length : ℤ) + 1 ≤ descent μ (a :: L) := by
          rcases hcur.eq_or_lt with h' | h'
          · have := h1.2 h'.symm
            omega
          · have := h1.1
            omega
        exact ⟨by omega, fun _ ↦ this⟩
    have hsign : W.sign = -1 ∧ W < 0 ∨ W.sign = 1 ∧ 0 < W := by
      rcases lt_or_gt_of_ne hW0 with h | h
      · exact .inl ⟨Int.sign_eq_neg_one_of_neg h, h⟩
      · exact .inr ⟨Int.sign_eq_one_of_pos h, h⟩
    have hsW : (0 : ℝ) < (W.sign : ℝ) * W := by
      rcases hsign with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have : (W : ℝ) < 0 := by exact_mod_cast h'
        push_cast
        linarith
      · have : (0 : ℝ) < W := by exact_mod_cast h'
        simpa using this
    have hcur' : 0 ≤ W.sign * W := by
      rcases hsign with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega
    by_cases hkeep : (state μ L).2 = 0 ∨ W.sign = (state μ L).2
    · have hst : state μ (a :: L) = ((state μ L).1, W.sign) := by rw [hstate, step, ite_eq_right hW0, ite_eq_left hkeep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hst, hW]
      · exact fun z hz ↦ List.mem_cons_of_mem _ (I.mem z hz)
      · omega
      · exact hcur'
      · intro s hs hw t ht
        rw [segs, hW] at hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact mul_pos hsW (hhead t ht)
        · have h := I.pos s hs hw t ht
          rcases hkeep with hk | hk
          · simp [hk] at h
          · rwa [hk]
      · omega
      · intro h
        have hWneg : W < 0 := by omega
        rcases hkeep with hk | hk
        · have := I.of_zero hk
          rw [this.1]
          simp only [List.length_nil, Nat.cast_zero]
          omega
        · have := I.of_neg (hk ▸ h)
          omega
      · intro h
        refine ⟨?_, fun h' ↦ absurd h' hW0⟩
        have hWpos : 0 < W := by omega
        rcases hkeep with hk | hk
        · rw [(I.of_zero hk).1]
          simp only [List.length_nil, Nat.cast_zero]
          omega
        · have := (I.of_pos (hk ▸ h)).1
          omega
    · have hst : state μ (a :: L) = (a :: (state μ L).1, W.sign) := by
        rw [hstate, step, ite_eq_right hW0, ite_eq_right hkeep]
      rw [not_or] at hkeep
      have hflip : W.sign = -(state μ L).2 := by
        have := I.sign
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hst, hW]
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (I.mem z hz)
      · omega
      · exact hcur'
      · intro s hs hw t ht
        have hmul : (rootPoly (a :: (state μ L).1)).eval t = (1 - a⁻¹ * t) * (rootPoly (state μ L).1).eval t := by
          simp [eval_rootPoly]
        rw [hmul]
        rw [segs, hW] at hs
        rcases List.mem_cons.1 hs with rfl | hs
        · have : 0 < 1 - a⁻¹ * t := by
            rw [sub_pos, inv_mul_lt_one₀ ha]
            exact ht.2
          exact mul_pos hsW (mul_pos this (hhead t ht))
        · have h := I.pos s hs hw t ht
          have hat : a < t := (mem_segs hL.2 hL.1 hs).1.trans_lt ht.1
          have : 1 - a⁻¹ * t < 0 := by
            rw [sub_neg, ← div_eq_inv_mul, one_lt_div ha]
            exact hat
          rw [hflip]
          push_cast
          nlinarith [mul_pos h (neg_pos.2 this)]
      · omega
      · intro h
        have h1 : (state μ L).2 = 1 := by omega
        have := I.of_pos h1
        have hc := I.current
        rw [h1, one_mul] at hc
        have hWneg : W < 0 := by omega
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hc.eq_or_lt with h' | h'
        · have := this.2 h'.symm
          omega
        · have := this.1
          omega
      · intro h
        have h1 : (state μ L).2 = -1 := by omega
        have := I.of_neg h1
        refine ⟨?_, fun h' ↦ absurd h' hW0⟩
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega

/-- There are at most as many sign changes as there is downward movement, and one fewer if the walk ends negative. -/
lemma Inv.length_le {μ : ℝ → ℤ} {lo : ℝ} {L : List ℝ} (I : Inv μ lo L) :
    ((state μ L).1.length : ℤ) ≤ descent μ L ∧
      ((state μ L).2 = -1 → ((state μ L).1.length : ℤ) + 1 ≤ descent μ L) := by
  refine ⟨?_, I.of_neg⟩
  rcases I.sign with h | h | h
  · have := I.of_neg h
    omega
  · rw [(I.of_zero h).1]
    exact descent_nonneg _ _
  · exact (I.of_pos h).1

/-- Abel summation. -/
lemma sum_eq_sum_segs (μ : ℝ → ℤ) (F : ℝ → ℝ) (lo : ℝ) (L : List ℝ) :
    (L.map fun a ↦ μ a * (F a - F lo)).sum = ((segs μ lo L).map fun s ↦ s.w * (F s.hi - F s.lo)).sum := by
  induction L generalizing lo with
  | nil => simp [segs]
  | cons a L ih =>
    have shift : ∀ M : List ℝ, (M.map fun b ↦ (μ b : ℝ) * (F b - F lo)).sum =
        (M.map fun b ↦ (μ b : ℝ) * (F b - F a)).sum + ((M.map μ).sum : ℤ) * (F a - F lo) := by
      intro M
      induction M with
      | nil => simp
      | cons b M ihM =>
        simp only [List.map_cons, List.sum_cons, ihM, Int.cast_add]
        ring
    simp only [segs, List.map_cons, List.sum_cons, shift L, ih a, Int.cast_add]
    ring

/-- A walk with all values zero has no jumps. -/
lemma eq_zero_of_segs {μ : ℝ → ℤ} {lo : ℝ} {L : List ℝ} (h : ∀ s ∈ segs μ lo L, s.w = 0) : ∀ a ∈ L, μ a = 0 := by
  induction L generalizing lo with
  | nil => simp
  | cons a L ih =>
    have htail := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    have hhead : ((a :: L).map μ).sum = 0 := h _ List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.sum_eq_zero, add_zero] at hhead
    · exact List.forall_mem_cons.2 ⟨hhead, htail⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact htail b hb

/-- `F' > 0` where the walk is positive and `F' < 0` where it is negative. -/
def Aligned (f : ℝ → ℝ) (μ : ℝ → ℤ) (L : List ℝ) : Prop :=
  ∀ s ∈ segs μ 0 L, s.w ≠ 0 → ∀ t ∈ Ioo s.lo s.hi, 0 < t → 0 < s.w * f t

/-- For an aligned `F` every step contributes nonnegatively, so each one bounds the whole sum from below. -/
lemma Aligned.le_sum {F : ℝ[X]} (hF : F.eval 0 = 0) {μ : ℝ → ℤ} {L : List ℝ} (hL : L.Pairwise (· < ·))
    (h0 : ∀ a ∈ L, 0 < a) (h : Aligned (fun t ↦ F.derivative.eval t) μ L) :
    (∀ s ∈ segs μ 0 L, s.w ≠ 0 → 0 < s.w * (F.eval s.hi - F.eval s.lo) ∧
      s.w * (F.eval s.hi - F.eval s.lo) ≤ (L.map fun a ↦ μ a * F.eval a).sum) ∧
    0 ≤ (L.map fun a ↦ μ a * F.eval a).sum := by
  have hsum : (L.map fun a ↦ (μ a : ℝ) * F.eval a).sum =
      ((segs μ 0 L).map fun s ↦ s.w * (F.eval s.hi - F.eval s.lo)).sum := by
    simpa [hF] using sum_eq_sum_segs μ (fun t ↦ F.eval t) 0 L
  have hstep : ∀ s ∈ segs μ 0 L, s.w ≠ 0 → 0 < s.w * (F.eval s.hi - F.eval s.lo) := by
    intro s hs hw
    obtain ⟨hlo, hlt⟩ := mem_segs hL h0 hs
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ F.eval t) (fun t ↦ F.derivative.eval t) hlt
      F.continuousOn (fun t _ ↦ F.hasDerivAt t)
    have := h s hs hw c hc (hlo.trans_lt hc.1)
    rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope
    rw [← hslope, ← mul_assoc]
    exact mul_pos this (sub_pos.2 hlt)
  have hnn : ∀ x ∈ (segs μ 0 L).map fun s ↦ (s.w : ℝ) * (F.eval s.hi - F.eval s.lo), 0 ≤ x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    by_cases hw : s.w = 0
    · simp [hw]
    · exact (hstep s hs hw).le
  rw [hsum]
  exact ⟨fun s hs hw ↦ ⟨hstep s hs hw, List.single_le_sum hnn _ (List.mem_map_of_mem hs)⟩, List.sum_nonneg hnn⟩

/-! ## Both sides -/

/-- The points of `X + Y` on the positive side, increasing. -/
noncomputable def pts (X Y : Multiset ℝ) : List ℝ := ((X + Y).toFinset.filter (0 < ·)).sort (· ≤ ·)

/-- The jump of the walk at `a`. -/
noncomputable def wt (X Y : Multiset ℝ) (a : ℝ) : ℤ := X.count a - Y.count a

lemma mem_pts {X Y : Multiset ℝ} {a : ℝ} : a ∈ pts X Y ↔ (a ∈ X ∨ a ∈ Y) ∧ 0 < a := by
  simp [pts]

lemma pts_pos (X Y : Multiset ℝ) : ∀ a ∈ pts X Y, 0 < a := fun _ ha ↦ (mem_pts.1 ha).2

lemma pts_pairwise (X Y : Multiset ℝ) : (pts X Y).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

lemma sum_map_pts (X Y : Multiset ℝ) (g : ℝ → ℝ) :
    ((pts X Y).map g).sum = ∑ a ∈ (X + Y).toFinset.filter (0 < ·), g a := by
  rw [pts, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

lemma inv_pts (X Y : Multiset ℝ) : Inv (wt X Y) 0 (pts X Y) :=
  inv _ le_rfl (pts_pairwise X Y) (pts_pos X Y)

/-- All downward movement comes from `Y`. -/
lemma descent_le (X Y : Multiset ℝ) : descent (wt X Y) (pts X Y) ≤ (Y.filter (0 < ·)).card := by
  have h1 : descent (wt X Y) (pts X Y) ≤ ((pts X Y).map fun a ↦ (Y.count a : ℤ)).sum :=
    List.sum_le_sum fun a _ ↦ by simp only [wt]; omega
  have h2 : ((pts X Y).map fun a ↦ (Y.count a : ℤ)).sum =
      ∑ a ∈ (X + Y).toFinset.filter (0 < ·), (Y.count a : ℤ) := by
    rw [pts, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  have h3 : ∑ a ∈ (X + Y).toFinset.filter (0 < ·), (Y.filter (0 < ·)).count a = (Y.filter (0 < ·)).card := by
    refine Multiset.sum_count_eq_card fun a ha ↦ ?_
    rw [Multiset.mem_filter] at ha
    simp [ha.1, ha.2]
  have h4 : ∑ a ∈ (X + Y).toFinset.filter (0 < ·), (Y.count a : ℤ) = (Y.filter (0 < ·)).card := by
    rw [← h3]
    push_cast
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Multiset.count_filter_of_pos (p := (0 < ·)) (Finset.mem_filter.1 ha).2]
  omega

/-- The negative side is the positive side of the reflected multisets. -/
lemma sum_sub_sum_eq {X Y : Multiset ℝ} (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) (F : ℝ → ℝ) :
    (X.map F).sum - (Y.map F).sum =
      ((pts X Y).map fun a ↦ wt X Y a * F a).sum +
      ((pts (X.map Neg.neg) (Y.map Neg.neg)).map fun a ↦
        wt (X.map Neg.neg) (Y.map Neg.neg) a * F (-a)).sum := by
  set T := (X + Y).toFinset with hT
  have hcount : ∀ Z : Multiset ℝ, Z ⊆ X + Y → (Z.map F).sum = ∑ a ∈ T, (Z.count a : ℝ) * F a := by
    intro Z hZ
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset (fun a ha ↦ ?_) fun a _ ha ↦ ?_
    · rw [hT, Multiset.mem_toFinset]
      exact hZ (Multiset.mem_toFinset.1 ha)
    · rw [Multiset.mem_toFinset] at ha
      simp [Multiset.count_eq_zero_of_notMem ha]
  have hdiff : (X.map F).sum - (Y.map F).sum = ∑ a ∈ T, (wt X Y a : ℝ) * F a := by
    rw [hcount X (Multiset.subset_of_le (Multiset.le_add_right _ _)),
      hcount Y (Multiset.subset_of_le (Multiset.le_add_left _ _)), ← Finset.sum_sub_distrib]
    simp [wt, sub_mul]
  have hneg : (X.map Neg.neg + Y.map Neg.neg).toFinset.filter (0 < ·) =
      (T.filter fun a ↦ ¬0 < a).image Neg.neg := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, hT, Multiset.mem_toFinset, ← Multiset.map_add,
      Multiset.mem_map]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, ⟨hb, by linarith⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩
      have hb0 : b ≠ 0 := by
        rcases Multiset.mem_add.1 hb with h | h
        exacts [hX b h, hY b h]
      have : b < 0 := lt_of_le_of_ne (not_lt.1 h) hb0
      exact ⟨⟨b, hb, rfl⟩, by linarith⟩
  have hwt : ∀ a, wt (X.map Neg.neg) (Y.map Neg.neg) (-a) = wt X Y a := fun a ↦ by
    simp [wt, Multiset.count_map_eq_count' _ _ neg_injective]
  rw [hdiff, sum_map_pts, sum_map_pts, hneg, Finset.sum_image neg_injective.injOn,
    ← Finset.sum_filter_add_sum_filter_not T (0 < ·)]
  simp only [hwt, neg_neg, ← hT]

/-- If `F` is aligned on both sides then `Σ_X F - Σ_Y F` dominates the contribution of every step, on either side. -/
lemma le_sum_sub_sum {X Y : Multiset ℝ} (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) {F : ℝ[X]} (hF : F.eval 0 = 0)
    (hp : Aligned (fun t ↦ F.derivative.eval t) (wt X Y) (pts X Y))
    (hn : Aligned (fun t ↦ -F.derivative.eval (-t)) (wt (X.map Neg.neg) (Y.map Neg.neg))
      (pts (X.map Neg.neg) (Y.map Neg.neg))) :
    (∀ s ∈ segs (wt X Y) 0 (pts X Y), s.w ≠ 0 → 0 < s.w * (F.eval s.hi - F.eval s.lo) ∧
      s.w * (F.eval s.hi - F.eval s.lo) ≤ (X.map fun x ↦ F.eval x).sum - (Y.map fun x ↦ F.eval x).sum) ∧
    (∀ s ∈ segs (wt (X.map Neg.neg) (Y.map Neg.neg)) 0 (pts (X.map Neg.neg) (Y.map Neg.neg)), s.w ≠ 0 →
      0 < s.w * (F.eval (-s.hi) - F.eval (-s.lo)) ∧
      s.w * (F.eval (-s.hi) - F.eval (-s.lo)) ≤ (X.map fun x ↦ F.eval x).sum - (Y.map fun x ↦ F.eval x).sum) := by
  have hcomp : ∀ t, (F.comp (-Polynomial.X)).eval t = F.eval (-t) := fun t ↦ by simp [eval_comp]
  have hn' : Aligned (fun t ↦ (F.comp (-Polynomial.X)).derivative.eval t) (wt (X.map Neg.neg) (Y.map Neg.neg))
      (pts (X.map Neg.neg) (Y.map Neg.neg)) := by
    simpa [derivative_comp, eval_comp] using hn
  have P := hp.le_sum hF (pts_pairwise _ _) (pts_pos _ _)
  have N := hn'.le_sum (by rw [hcomp, neg_zero, hF]) (pts_pairwise _ _) (pts_pos _ _)
  simp only [hcomp] at N
  rw [sum_sub_sum_eq hX hY fun x ↦ F.eval x]
  exact ⟨fun s hs hw ↦ ⟨(P.1 s hs hw).1, by linarith [(P.1 s hs hw).2, N.2]⟩,
    fun s hs hw ↦ ⟨(N.1 s hs hw).1, by linarith [(N.1 s hs hw).2, P.2]⟩⟩

/-- Different multisets give a walk with a nonzero step on some side. -/
lemma exists_step_ne_zero {X Y : Multiset ℝ} (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) (hXY : X ≠ Y) :
    (∃ s ∈ segs (wt X Y) 0 (pts X Y), s.w ≠ 0) ∨
    ∃ s ∈ segs (wt (X.map Neg.neg) (Y.map Neg.neg)) 0 (pts (X.map Neg.neg) (Y.map Neg.neg)), s.w ≠ 0 := by
  by_contra h
  simp only [not_or, not_exists, not_and, not_not] at h
  refine hXY (Multiset.ext.2 fun a ↦ ?_)
  by_cases ha : a ∈ X ∨ a ∈ Y
  swap
  · rw [not_or] at ha
    rw [Multiset.count_eq_zero_of_notMem ha.1, Multiset.count_eq_zero_of_notMem ha.2]
  have ha0 : a ≠ 0 := by
    rcases ha with h | h
    exacts [hX a h, hY a h]
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · have := eq_zero_of_segs h.2 (-a) (mem_pts.2 ⟨by simpa [Multiset.mem_map_of_injective neg_injective] using ha,
      by linarith⟩)
    simp only [wt, Multiset.count_map_eq_count' _ _ neg_injective] at this
    omega
  · have := eq_zero_of_segs h.1 a (mem_pts.2 ⟨ha, hpos⟩)
    simp only [wt] at this
    omega

lemma sum_sub_sum_pos {X Y : Multiset ℝ} (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) (hXY : X ≠ Y) {F : ℝ[X]}
    (hF : F.eval 0 = 0) (hp : Aligned (fun t ↦ F.derivative.eval t) (wt X Y) (pts X Y))
    (hn : Aligned (fun t ↦ -F.derivative.eval (-t)) (wt (X.map Neg.neg) (Y.map Neg.neg))
      (pts (X.map Neg.neg) (Y.map Neg.neg))) :
    0 < (X.map fun x ↦ F.eval x).sum - (Y.map fun x ↦ F.eval x).sum := by
  have H := le_sum_sub_sum hX hY hF hp hn
  rcases exists_step_ne_zero hX hY hXY with ⟨s, hs, hw⟩ | ⟨s, hs, hw⟩
  · exact (H.1 s hs hw).1.trans_le (H.1 s hs hw).2
  · exact (H.2 s hs hw).1.trans_le (H.2 s hs hw).2

/-! ## The theorem -/

/-- The test polynomials: `a x^E` plus a combination of `x^(E+1), ..., x^(E+K)`. -/
noncomputable def testPoly (E K : ℕ) (a : ℝ) (c : ℕ → ℝ) : ℝ[X] :=
  C a * Polynomial.X ^ E + ∑ i ∈ Finset.range K, C (c i) * Polynomial.X ^ (E + (i + 1))

lemma eval_testPoly (E K : ℕ) (a : ℝ) (c : ℕ → ℝ) (t : ℝ) :
    (testPoly E K a c).eval t = a * t ^ E + ∑ i ∈ Finset.range K, c i * t ^ (E + (i + 1)) := by
  simp [testPoly, eval_finsetSum]

lemma eval_zero_testPoly {E : ℕ} (hE : E ≠ 0) (K : ℕ) (a : ℝ) (c : ℕ → ℝ) : (testPoly E K a c).eval 0 = 0 := by
  simp [eval_testPoly, hE]

lemma sum_eval_testPoly (E K : ℕ) (a : ℝ) (c : ℕ → ℝ) (Z : Multiset ℝ) :
    (Z.map fun x ↦ (testPoly E K a c).eval x).sum =
      a * (Z.map (· ^ E)).sum + ∑ i ∈ Finset.range K, c i * (Z.map (· ^ (E + (i + 1)))).sum := by
  simp only [eval_testPoly]
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons b Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    ring

/-- Every `x^(E-1) (E a + x q(x))` with `deg q < K` is the derivative of a test polynomial. -/
lemma exists_testPoly {E : ℕ} (hE : 1 ≤ E) (K : ℕ) (a : ℝ) {q : ℝ[X]} (hq : q.degree < K) :
    ∃ c, (testPoly E K a c).derivative =
      Polynomial.X ^ (E - 1) * (C (E * a) + Polynomial.X * q) := by
  have hpow : (Polynomial.X : ℝ[X]) ^ E = Polynomial.X ^ (E - 1) * Polynomial.X := by
    rw [← pow_succ, Nat.sub_add_cancel hE]
  have main : ∃ c : ℕ → ℝ, derivative (∑ i ∈ Finset.range K, C (c i) * Polynomial.X ^ (E + (i + 1))) =
      Polynomial.X ^ E * q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, by simp⟩
    refine ⟨fun i ↦ q.coeff i / (E + (i + 1) : ℕ), ?_⟩
    have hq' : q = ∑ i ∈ Finset.range K, C (q.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [q.as_sum_range' K ((natDegree_lt_iff_degree_lt hq0).2 hq)]
      simp [C_mul_X_pow_eq_monomial]
    conv_rhs => rw [hq']
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : ((E + (i + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [derivative_C_mul_X_pow, show E + (i + 1) - 1 = E + i by omega, div_mul_cancel₀ _ h0, pow_add]
    ring
  obtain ⟨c, hc⟩ := main
  refine ⟨c, ?_⟩
  rw [testPoly, derivative_add, derivative_C_mul_X_pow, hc, mul_comm a, hpow]
  ring

/-- `F' = f` has the sign of the walk on both sides. -/
def BothAligned (f : ℝ[X]) (X Y : Multiset ℝ) : Prop :=
  Aligned (fun t ↦ f.eval t) (wt X Y) (pts X Y) ∧
    Aligned (fun t ↦ -f.eval (-t)) (wt (X.map Neg.neg) (Y.map Neg.neg)) (pts (X.map Neg.neg) (Y.map Neg.neg))

/-- The sign changes and the final signs of both sides. -/
noncomputable def lineState (X Y : Multiset ℝ) : (List ℝ × ℤ) × (List ℝ × ℤ) :=
  (state (wt X Y) (pts X Y),
    state (wt (X.map Neg.neg) (Y.map Neg.neg)) (pts (X.map Neg.neg) (Y.map Neg.neg)))

/-- The sign change argument. `X₀` supplies the sign changes, `𝒳` is a family of multisets with the same ones, and `Δ F`
stands for `Σ_X F - Σ_Y F`. It is enough that `Δ F` is positive when `F` is aligned with every member of the family.
Both the finite and the countable theorem are instances. -/
theorem core {E K : ℕ} (hE : Even E) (hE2 : 2 ≤ E) {Y : Multiset ℝ} (hY0 : ∀ y ∈ Y, y ≠ 0) (hYK : Y.card ≤ K)
    (X₀ : Multiset ℝ) (𝒳 : Set (Multiset ℝ)) (h𝒳 : ∀ X ∈ 𝒳, lineState X Y = lineState X₀ Y) (Δ : ℝ[X] → ℝ)
    (orth : ∀ c, Δ (testPoly E K 0 c) = 0)
    (pos : ∀ a c, (∀ X ∈ 𝒳, BothAligned (testPoly E K a c).derivative X Y) → 0 < Δ (testPoly E K a c)) :
    ∃ c, 0 < Δ (testPoly E K (E : ℝ)⁻¹ c) := by
  set X' := X₀.map Neg.neg with hX'
  set Y' := Y.map Neg.neg with hY'
  set zp := (state (wt X₀ Y) (pts X₀ Y)).1 with hzp
  set σp := (state (wt X₀ Y) (pts X₀ Y)).2 with hσp
  set zn := (state (wt X' Y') (pts X' Y')).1 with hzn
  set σn := (state (wt X' Y') (pts X' Y')).2 with hσn
  have Ip₀ := inv_pts X₀ Y
  have In₀ := inv_pts X' Y'
  have hsp : σp = -1 ∨ σp = 0 ∨ σp = 1 := Ip₀.sign
  have hsn : σn = -1 ∨ σn = 0 ∨ σn = 1 := In₀.sign
  have hzp0 : ∀ z ∈ zp, 0 < z := fun z hz ↦ pts_pos _ _ z (Ip₀.mem z hz)
  have hzn0 : ∀ z ∈ zn, 0 < z := fun z hz ↦ pts_pos _ _ z (In₀.mem z hz)
  -- `h` vanishes at every sign change, on both sides.
  set h : ℝ[X] := rootPoly zp * (rootPoly zn).comp (-Polynomial.X) with hh
  have hdeg : h.natDegree ≤ zp.length + zn.length := by
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_rootPoly _) ?_)
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    exact natDegree_rootPoly _
  have hh0 : h.eval 0 = 1 := by simp [hh, eval_comp, eval_rootPoly_zero]
  -- On every member of the family, `h` has the sign of the walk up to the final sign of the side.
  have signs : ∀ X ∈ 𝒳,
      (∀ s ∈ segs (wt X Y) 0 (pts X Y), s.w ≠ 0 → ∀ t ∈ Ioo s.lo s.hi, 0 < t →
        σp ≠ 0 ∧ 0 < (σp : ℝ) * s.w * h.eval t) ∧
      (∀ s ∈ segs (wt (X.map Neg.neg) Y') 0 (pts (X.map Neg.neg) Y'), s.w ≠ 0 → ∀ t ∈ Ioo s.lo s.hi, 0 < t →
        σn ≠ 0 ∧ 0 < (σn : ℝ) * s.w * h.eval (-t)) := by
    intro X hX
    have e := h𝒳 X hX
    simp only [lineState, Prod.mk.injEq] at e
    have Ip := inv_pts X Y
    have In := inv_pts (X.map Neg.neg) Y'
    constructor
    · intro s hs hw t ht ht0
      have key := Ip.pos s hs hw t ht
      rw [e.1, ← hσp, ← hzp] at key
      refine ⟨fun h0 ↦ by simp [h0] at key, ?_⟩
      have eh : h.eval t = (rootPoly zp).eval t * (rootPoly zn).eval (-t) := by simp [hh, eval_comp]
      rw [eh, ← mul_assoc]
      exact mul_pos key (rootPoly_pos_neg hzn0 ht0)
    · intro s hs hw t ht ht0
      have key := In.pos s hs hw t ht
      rw [e.2, ← hX', ← hσn, ← hzn] at key
      refine ⟨fun h0 ↦ by simp [h0] at key, ?_⟩
      have eh : h.eval (-t) = (rootPoly zn).eval t * (rootPoly zp).eval (-t) := by
        simp [hh, eval_comp, mul_comm]
      rw [eh, ← mul_assoc]
      exact mul_pos key (rootPoly_pos_neg hzp0 ht0)
  -- At least `K` sign changes on the line, counting one across `0`.
  have lower : K ≤ zp.length + zn.length + (if σp = σn ∧ σp ≠ 0 then 1 else 0) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hqdeg, hq⟩ : ∃ q : ℝ[X], q.natDegree < K ∧
        ∀ X ∈ 𝒳, BothAligned (Polynomial.X ^ E * q) X Y := by
      by_cases hc : σp = σn ∧ σp ≠ 0
      · refine ⟨C (σp : ℝ) * (Polynomial.X * h), ?_, fun X hX ↦ ⟨?_, ?_⟩⟩
        · rw [ite_eq_left hc] at hlt
          refine (natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt ?_)
          rw [natDegree_X]
          omega
        · intro s hs hw t ht ht0
          have := mul_pos (pow_pos ht0 (E + 1)) ((signs X hX).1 s hs hw t ht ht0).2
          simp only [eval_mul, eval_pow, eval_C, eval_X]
          rw [pow_succ] at this
          linear_combination this
        · intro s hs hw t ht ht0
          have := mul_pos (pow_pos ht0 (E + 1)) ((signs X hX).2 s hs hw t ht ht0).2
          simp only [eval_mul, eval_pow, eval_C, eval_X, hE.neg_pow]
          rw [pow_succ, ← hc.1] at this
          linear_combination this
      · set σ : ℤ := if σp = 0 then -σn else σp with hσ
        refine ⟨C (σ : ℝ) * h, ?_, fun X hX ↦ ⟨?_, ?_⟩⟩
        · rw [ite_eq_right hc] at hlt
          exact (natDegree_C_mul_le _ _).trans_lt (hdeg.trans_lt hlt)
        · intro s hs hw t ht ht0
          obtain ⟨h0, key⟩ := (signs X hX).1 s hs hw t ht ht0
          have e : σ = σp := by rw [hσ, ite_eq_right h0]
          have := mul_pos (pow_pos ht0 E) key
          simp only [eval_mul, eval_pow, eval_C, eval_X, e]
          linear_combination this
        · intro s hs hw t ht ht0
          obtain ⟨h0, key⟩ := (signs X hX).2 s hs hw t ht ht0
          have e : σ = -σn := by
            rw [hσ]
            split_ifs with h1
            · rfl
            · rw [not_and_or, not_not] at hc
              omega
          have := mul_pos (pow_pos ht0 E) key
          simp only [eval_mul, eval_pow, eval_C, eval_X, e, hE.neg_pow, Int.cast_neg]
          linear_combination this
    obtain ⟨c, hc⟩ := exists_testPoly (by omega : 1 ≤ E) K 0
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hqdeg))
    have hd : (testPoly E K 0 c).derivative = Polynomial.X ^ E * q := by
      rw [hc, mul_zero, map_zero, zero_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ E)]
    have := pos 0 c (hd ▸ hq)
    rw [orth] at this
    exact lt_irrefl 0 this
  -- At most as many sign changes on each side as `Y` has points there.
  have hcard : (Y.filter (0 < ·)).card + (Y'.filter (0 < ·)).card ≤ K := by
    have e : (Y'.filter (0 < ·)).card = (Y.filter (· < 0)).card := by
      rw [hY', Multiset.filter_map, Multiset.card_map]
      simp only [Function.comp_def, Left.neg_pos_iff]
    have e' : Y.filter (· < 0) = Y.filter (fun a ↦ ¬0 < a) :=
      Multiset.filter_congr fun a ha ↦ ⟨fun h ↦ h.le.not_gt, fun h ↦ lt_of_le_of_ne (not_lt.1 h) (hY0 a ha)⟩
    rw [e, e', ← Multiset.card_add, Multiset.filter_add_not]
    exact hYK
  have Lp := Ip₀.length_le
  have Ln := In₀.length_le
  have Dp := descent_le X₀ Y
  have Dn := descent_le X' Y'
  rw [← hzp, ← hσp] at Lp
  rw [← hzn, ← hσn] at Ln
  have hp1 : σp ≠ -1 := by
    intro e
    have := Lp.2 e
    split_ifs at lower with hc
    · have := Ln.2 (hc.1 ▸ e)
      omega
    · omega
  have hn1 : σn ≠ -1 := by
    intro e
    have := Ln.2 e
    split_ifs at lower with hc
    · have := Lp.2 (hc.1.trans e)
      omega
    · omega
  have hlen : h.natDegree ≤ K := by omega
  -- The test polynomial with derivative `x^(E-1) h(x)`.
  have hq : h.divX.degree < K := by
    by_cases h0 : h.natDegree = 0
    · have : h.divX = 0 := by
        rw [eq_C_of_natDegree_eq_zero h0, divX_C]
      rw [this, degree_zero]
      exact WithBot.bot_lt_coe K
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 ?_)
      rw [natDegree_divX_eq_natDegree_tsub_one]
      show h.natDegree - 1 < K
      omega
  obtain ⟨c, hc⟩ := exists_testPoly (by omega : 1 ≤ E) K (E : ℝ)⁻¹ hq
  have hd : (testPoly E K (E : ℝ)⁻¹ c).derivative = Polynomial.X ^ (E - 1) * h := by
    have hE0 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hdiv : 1 + Polynomial.X * h.divX = h := by
      have := X_mul_divX_add h
      rwa [coeff_zero_eq_eval_zero, hh0, map_one, add_comm] at this
    rw [hc, mul_inv_cancel₀ hE0, map_one, hdiv]
  have hodd : Odd (E - 1) := Nat.Even.sub_odd (by omega) hE odd_one
  refine ⟨c, pos _ c fun X hX ↦ hd ▸ ⟨?_, ?_⟩⟩
  · intro s hs hw t ht ht0
    obtain ⟨h0, key⟩ := (signs X hX).1 s hs hw t ht ht0
    have e : σp = 1 := by omega
    have := mul_pos (pow_pos ht0 (E - 1)) key
    rw [e, Int.cast_one, one_mul] at this
    simp only [eval_mul, eval_pow, eval_X]
    linear_combination this
  · intro s hs hw t ht ht0
    obtain ⟨h0, key⟩ := (signs X hX).2 s hs hw t ht ht0
    have e : σn = 1 := by omega
    have := mul_pos (pow_pos ht0 (E - 1)) key
    rw [e, Int.cast_one, one_mul] at this
    simp only [eval_mul, eval_pow, eval_X, hodd.neg_pow]
    linear_combination this

/-- **The walk theorem** (Hayman-Lingham 2.74, real truncations). -/
theorem walk_theorem (E K : ℕ) (hE : Even E) (hE2 : 2 ≤ E) (X Y : Multiset ℝ)
    (hX0 : ∀ x ∈ X, x ≠ 0) (hY0 : ∀ y ∈ Y, y ≠ 0) (hYK : Y.card ≤ K) (hXY : X ≠ Y)
    (hp : ∀ j ∈ Finset.Icc 1 K, (X.map (· ^ (E + j))).sum = (Y.map (· ^ (E + j))).sum) :
    (Y.map (· ^ E)).sum < (X.map (· ^ E)).sum := by
  set Δ : ℝ[X] → ℝ := fun F ↦ (X.map fun x ↦ F.eval x).sum - (Y.map fun x ↦ F.eval x).sum with hΔ
  have hval : ∀ a c, Δ (testPoly E K a c) = a * ((X.map (· ^ E)).sum - (Y.map (· ^ E)).sum) := by
    intro a c
    have : ∑ i ∈ Finset.range K, c i * (X.map (· ^ (E + (i + 1)))).sum =
        ∑ i ∈ Finset.range K, c i * (Y.map (· ^ (E + (i + 1)))).sum :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hp (i + 1) (Finset.mem_Icc.2 ⟨by omega, by simp at hi; omega⟩)]
    simp only [hΔ, sum_eval_testPoly, this]
    ring
  obtain ⟨c, hc⟩ := core hE hE2 hY0 hYK X {X} (by simp) Δ (fun c ↦ by rw [hval, zero_mul]) fun a c h ↦
    sum_sub_sum_pos hX0 hY0 hXY (eval_zero_testPoly (by omega) K a c) (h X rfl).1 (h X rfl).2
  rw [hval] at hc
  have := pos_of_mul_pos_right hc (inv_nonneg.2 (Nat.cast_nonneg E))
  linarith

end Hayman274
