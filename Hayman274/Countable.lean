module

public import Hayman274.Walk

@[expose] public section

/-!
# Hayman-Lingham 2.74, real truncations: countably infinite `X`

`walk_theorem_tsum` is `walk_theorem` with `X` the values of a sequence `x` of nonzero reals, `∑ |x n|^E < ∞`. Such an
`X` is infinite, so it differs from the finite `Y` automatically.

Proof. Cut off `X` at `δ`: `trunc x δ` keeps the `x n` with `δ ≤ |x n|`. Below the points of `Y`, lowering `δ` only adds
points nearer to `0` than all the old ones, so on each side the walk is only extended towards `0`. Its number of sign
changes is bounded by `|Y|`, so for small `δ` the sign changes and final signs stop moving, and `core` applies to this
family of truncations. One step of the walk also stays fixed as `δ → 0`, which gives a uniform positive lower bound for
`Σ_{trunc x δ} F - Σ_Y F`, and that bound survives the limit.
-/

namespace Hayman274

open Polynomial Set Filter Topology

/-! ## Extending a walk towards `0` -/

lemma state_congr {μ ν : ℝ → ℤ} {L : List ℝ} (h : ∀ a ∈ L, μ a = ν a) : state μ L = state ν L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [state, state, ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb), List.map_congr_left h]

lemma segs_congr {μ ν : ℝ → ℤ} {lo : ℝ} {L : List ℝ} (h : ∀ a ∈ L, μ a = ν a) : segs μ lo L = segs ν lo L := by
  induction L generalizing lo with
  | nil => rfl
  | cons a L ih =>
    rw [segs, segs, ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb), List.map_congr_left h]

lemma segs_append (μ : ℝ → ℤ) (lo : ℝ) (new L : List ℝ) :
    ∃ pre, segs μ lo (new ++ L) = pre ++ segs μ (new.getLastD lo) L := by
  induction new generalizing lo with
  | nil => exact ⟨[], rfl⟩
  | cons b new ih =>
    obtain ⟨pre, h⟩ := ih b
    refine ⟨⟨lo, b, ((b :: (new ++ L)).map μ).sum⟩ :: pre, ?_⟩
    rw [List.cons_append, segs, h, List.getLastD_cons, List.cons_append]

/-- Grows strictly whenever `step` changes the state. -/
def progress (p : List ℝ × ℤ) : ℕ := p.1.length + if p.2 = 0 then 0 else 1

lemma progress_step (a : ℝ) (W : ℤ) (p : List ℝ × ℤ) :
    progress p ≤ progress (step a W p) ∧ (progress (step a W p) = progress p → step a W p = p) := by
  obtain ⟨zs, σ⟩ := p
  unfold step progress
  by_cases hW : W = 0
  · simp [hW]
  have hs : W.sign ≠ 0 := by simpa [Int.sign_eq_zero_iff_zero] using hW
  by_cases h0 : σ = 0
  · simp [hW, h0]
  by_cases he : W.sign = σ
  · simp [hW, he]
  · simp [hW, h0, he, hs]

lemma progress_append (μ : ℝ → ℤ) (new L : List ℝ) :
    progress (state μ L) ≤ progress (state μ (new ++ L)) ∧
      (progress (state μ (new ++ L)) = progress (state μ L) → state μ (new ++ L) = state μ L) := by
  induction new with
  | nil => simp
  | cons b new ih =>
    have h := progress_step b ((b :: (new ++ L)).map μ).sum (state μ (new ++ L))
    rw [List.cons_append, state]
    refine ⟨ih.1.trans h.1, fun e ↦ ?_⟩
    have e1 : progress (state μ (new ++ L)) = progress (state μ L) := le_antisymm (e ▸ h.1) ih.1
    rw [h.2 (e.trans e1.symm), ih.2 e1]

/-! ## Truncations -/

/-- The indices of the points of size at least `δ` (junk value `∅` if there are infinitely many). -/
noncomputable def idx (x : ℕ → ℝ) (δ : ℝ) : Finset ℕ :=
  open Classical in if h : {n | δ ≤ |x n|}.Finite then h.toFinset else ∅

/-- The points of size at least `δ`. -/
noncomputable def trunc (x : ℕ → ℝ) (δ : ℝ) : Multiset ℝ := (idx x δ).val.map x

/-- Only finitely many points are of size at least `δ`, for every `δ > 0`. -/
def Discrete₀ (x : ℕ → ℝ) : Prop := ∀ δ, 0 < δ → {n | δ ≤ |x n|}.Finite

lemma mem_idx {x : ℕ → ℝ} (hx : Discrete₀ x) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} : n ∈ idx x δ ↔ δ ≤ |x n| := by
  simp [idx, hx δ hδ]

lemma map_neg_trunc (x : ℕ → ℝ) (δ : ℝ) : (trunc x δ).map Neg.neg = trunc (-x) δ := by
  have e : idx (-x) δ = idx x δ := by
    have hset : {n | δ ≤ |(-x) n|} = {n | δ ≤ |x n|} := by simp
    by_cases h : {n | δ ≤ |x n|}.Finite
    · have h' : {n | δ ≤ |(-x) n|}.Finite := hset ▸ h
      rw [idx, idx, dite_eq_left h, dite_eq_left h', Set.Finite.toFinset_inj]
      exact hset
    · have h' : ¬{n | δ ≤ |(-x) n|}.Finite := hset ▸ h
      rw [idx, idx, dite_eq_right h, dite_eq_right h']
  rw [trunc, trunc, e, Multiset.map_map]
  rfl

lemma mem_trunc {x : ℕ → ℝ} (hx : Discrete₀ x) {δ : ℝ} (hδ : 0 < δ) {a : ℝ} :
    a ∈ trunc x δ ↔ ∃ n, δ ≤ |x n| ∧ x n = a := by
  simp [trunc, mem_idx hx hδ]

lemma trunc_eq_filter {x : ℕ → ℝ} (hx : Discrete₀ x) {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ') :
    trunc x δ' = (trunc x δ).filter (δ' ≤ |·|) := by
  have : idx x δ' = (idx x δ).filter fun n ↦ δ' ≤ |x n| := by
    ext n
    rw [Finset.mem_filter, mem_idx hx hδ, mem_idx hx (hδ.trans_le h)]
    exact ⟨fun hn ↦ ⟨h.trans hn, hn⟩, And.right⟩
  rw [trunc, trunc, this, Finset.filter_val, Multiset.filter_map]
  rfl

lemma sort_eq_append (S : Finset ℝ) (t : ℝ) :
    S.sort (· ≤ ·) = (S.filter (· < t)).sort (· ≤ ·) ++ (S.filter fun a ↦ ¬a < t).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (S.pairwise_sort _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_sort, Finset.mem_filter] at ha hb
    exact ha.2.le.trans (not_lt.1 hb.2)
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq, Finset.sort_eq,
      Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]

/-- Lowering the cut off below the points of `Y` extends the walk towards `0`. -/
lemma extend {x : ℕ → ℝ} (hx : Discrete₀ x) {Y : Multiset ℝ} {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ')
    (hY : ∀ y ∈ Y, δ' ≤ |y|) :
    (∃ new, pts (trunc x δ) Y = new ++ pts (trunc x δ') Y) ∧
      ∀ a ∈ pts (trunc x δ') Y, wt (trunc x δ) Y a = wt (trunc x δ') Y a := by
  have hδ' := hδ.trans_le h
  have hlarge : ∀ a ∈ pts (trunc x δ') Y, δ' ≤ |a| := by
    intro a ha
    rcases (mem_pts.1 ha).1 with ha | ha
    · obtain ⟨n, hn, rfl⟩ := (mem_trunc hx hδ').1 ha
      exact hn
    · exact hY a ha
  refine ⟨?_, fun a ha ↦ ?_⟩
  swap
  · rw [wt, wt, trunc_eq_filter hx hδ h, Multiset.count_filter_of_pos (p := (δ' ≤ |·|)) (hlarge a ha)]
  set S := (trunc x δ + Y).toFinset.filter (0 < ·) with hS
  have hold : (trunc x δ' + Y).toFinset.filter (0 < ·) = S.filter fun a ↦ ¬a < δ' := by
    ext a
    simp only [hS, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add, not_lt,
      trunc_eq_filter hx hδ h, Multiset.mem_filter]
    constructor
    · rintro ⟨ha | ha, h0⟩
      · exact ⟨⟨.inl ha.1, h0⟩, abs_of_pos h0 ▸ ha.2⟩
      · exact ⟨⟨.inr ha, h0⟩, abs_of_pos h0 ▸ hY a ha⟩
    · rintro ⟨⟨ha | ha, h0⟩, h1⟩
      · exact ⟨.inl ⟨ha, (abs_of_pos h0).symm ▸ h1⟩, h0⟩
      · exact ⟨.inr ha, h0⟩
  refine ⟨(S.filter (· < δ')).sort (· ≤ ·), ?_⟩
  rw [pts, pts, hold]
  exact sort_eq_append S δ'

/-- The state of the positive side of the truncation. -/
noncomputable def cutState (x : ℕ → ℝ) (Y : Multiset ℝ) (δ : ℝ) : List ℝ × ℤ :=
  state (wt (trunc x δ) Y) (pts (trunc x δ) Y)

lemma progress_cutState {x : ℕ → ℝ} (hx : Discrete₀ x) {Y : Multiset ℝ} {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ')
    (hY : ∀ y ∈ Y, δ' ≤ |y|) :
    progress (cutState x Y δ') ≤ progress (cutState x Y δ) ∧
      (progress (cutState x Y δ) = progress (cutState x Y δ') → cutState x Y δ = cutState x Y δ') := by
  obtain ⟨⟨new, hnew⟩, hwt⟩ := extend hx hδ h hY
  have e : cutState x Y δ' = state (wt (trunc x δ) Y) (pts (trunc x δ') Y) :=
    state_congr fun a ha ↦ (hwt a ha).symm
  rw [e, cutState, hnew]
  exact progress_append _ _ _

lemma progress_cutState_le (x : ℕ → ℝ) (Y : Multiset ℝ) (δ : ℝ) : progress (cutState x Y δ) ≤ Y.card + 1 := by
  have h1 := (inv_pts (trunc x δ) Y).length_le.1
  have h2 := descent_le (trunc x δ) Y
  have h3 : (Y.filter (0 < ·)).card ≤ Y.card := Multiset.card_le_card (Multiset.filter_le _ _)
  unfold progress cutState
  split_ifs <;> omega

/-- Some step of the walk with a nonzero value survives every further lowering of the cut off. -/
lemma persist {x : ℕ → ℝ} (hx : Discrete₀ x) {Y : Multiset ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hY : ∀ y ∈ Y, δ₁ ≤ |y|)
    {s : Seg} (hs : s ∈ segs (wt (trunc x δ₁) Y) 0 (pts (trunc x δ₁) Y)) (hw : s.w ≠ 0) :
    ∃ s' : Seg, s'.w ≠ 0 ∧ ∃ δ', 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ' →
      s' ∈ segs (wt (trunc x δ) Y) 0 (pts (trunc x δ) Y) := by
  obtain ⟨a, rest, hL⟩ : ∃ a rest, pts (trunc x δ₁) Y = a :: rest := by
    cases h : pts (trunc x δ₁) Y with
    | nil => simp [h, segs] at hs
    | cons a rest => exact ⟨a, rest, rfl⟩
  set μ := wt (trunc x δ₁) Y with hμ
  -- At a lower cut off, the old steps reappear after the new ones; only the lower end of the first one can move.
  have lower : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ new, pts (trunc x δ) Y = new ++ a :: rest →
      ∃ pre, segs (wt (trunc x δ) Y) 0 (pts (trunc x δ) Y) = pre ++ segs μ (new.getLastD 0) (a :: rest) := by
    intro δ hδ h new hnew
    have hwt := (extend hx hδ h hY).2
    rw [hL, ← hμ] at hwt
    obtain ⟨pre, hpre⟩ := segs_append (wt (trunc x δ) Y) 0 new (a :: rest)
    exact ⟨pre, by rw [hnew, hpre, segs_congr hwt]⟩
  rw [hL, segs] at hs
  rcases List.mem_cons.1 hs with rfl | hs
  swap
  · refine ⟨s, hw, δ₁, hδ₁, le_rfl, fun δ hδ h ↦ ?_⟩
    obtain ⟨new, hnew⟩ := (extend hx hδ h hY).1
    rw [hL] at hnew
    obtain ⟨pre, e⟩ := lower δ hδ h new hnew
    rw [e, segs]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
  by_cases hnone : ∀ δ, 0 < δ → δ ≤ δ₁ → pts (trunc x δ) Y = a :: rest
  · refine ⟨_, hw, δ₁, hδ₁, le_rfl, fun δ hδ h ↦ ?_⟩
    obtain ⟨pre, e⟩ := lower δ hδ h [] (hnone δ hδ h)
    rw [e, segs]
    exact List.mem_append_right _ List.mem_cons_self
  · simp only [not_forall] at hnone
    obtain ⟨δ₂, hδ₂, h₂, hne⟩ := hnone
    obtain ⟨new, hnew⟩ := (extend hx hδ₂ h₂ hY).1
    rw [hL] at hnew
    have hnew0 : new ≠ [] := by
      rintro rfl
      exact hne hnew
    refine ⟨⟨new.getLast hnew0, a, ((a :: rest).map μ).sum⟩, hw, δ₂, hδ₂, h₂, fun δ hδ h ↦ ?_⟩
    obtain ⟨new', hnew'⟩ := (extend hx hδ h fun y hy ↦ h₂.trans (hY y hy)).1
    rw [hnew, ← List.append_assoc] at hnew'
    obtain ⟨pre, e⟩ := lower δ hδ (h.trans h₂) _ hnew'
    have hlast : (new' ++ new).getLastD 0 = new.getLast hnew0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hnew0, List.getLast?_eq_some_getLast hnew0]
      rfl
    rw [e, segs, hlast]
    exact List.mem_append_right _ List.mem_cons_self

/-! ## The theorem -/

/-- **The walk theorem for countably infinite `X`.** -/
theorem walk_theorem_tsum (E K : ℕ) (hE : Even E) (hE2 : 2 ≤ E) (x : ℕ → ℝ) (Y : Multiset ℝ)
    (hx0 : ∀ n, x n ≠ 0) (hY0 : ∀ y ∈ Y, y ≠ 0) (hYK : Y.card ≤ K) (hs : Summable fun n ↦ |x n| ^ E)
    (hp : ∀ j ∈ Finset.Icc 1 K, ∑' n, x n ^ (E + j) = (Y.map (· ^ (E + j))).sum) :
    (Y.map (· ^ E)).sum < ∑' n, x n ^ E := by
  -- The points tend to `0`.
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in cofinite, |x n| < δ := fun δ hδ ↦
    (hs.tendsto_cofinite_zero.eventually_lt_const (pow_pos hδ E)).mono fun n hn ↦
      lt_of_pow_lt_pow_left₀ E hδ.le hn
  have hx : Discrete₀ x := fun δ hδ ↦ by simpa only [eventually_cofinite, not_lt] using hsmall δ hδ
  have hx' : Discrete₀ (-x) := fun δ hδ ↦ by simpa only [Pi.neg_apply, abs_neg] using hx δ hδ
  have hsum : ∀ j, Summable fun n ↦ x n ^ (E + j) := fun j ↦ by
    refine hs.of_norm_bounded_eventually ((hsmall 1 one_pos).mono fun n hn ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg _) hn.le (Nat.le_add_right _ _)
  -- A cut off below the points of `Y` that keeps more than `|Y|` points of `X`.
  obtain ⟨δ₀, hδ₀, hY₀, hbig⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ (∀ y ∈ Y, δ₀ ≤ |y|) ∧ ∀ n ≤ Y.card, δ₀ ≤ |x n| := by
    set T : Finset ℝ := (Y.toFinset.image abs) ∪ (Finset.range (Y.card + 1)).image fun n ↦ |x n| with hT
    have hne : T.Nonempty := ⟨|x 0|, Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, by simp, rfl⟩)⟩
    refine ⟨T.min' hne, ?_, fun y hy ↦ ?_, fun n hn ↦ ?_⟩
    · rw [Finset.lt_min'_iff]
      intro t ht
      rcases Finset.mem_union.1 ht with ht | ht <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      · exact abs_pos.2 (hY0 u (Multiset.mem_toFinset.1 hu))
      · exact abs_pos.2 (hx0 u)
    · exact T.min'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hy)))
    · exact T.min'_le _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩))
  set Y' := Y.map Neg.neg with hY'
  have hY₀' : ∀ y ∈ Y', δ₀ ≤ |y| := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    rw [abs_neg]
    exact hY₀ z hz
  -- The states stop moving.
  obtain ⟨δ₁, hδ₁, h₁₀, stable⟩ : ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₁ → lineState (trunc x δ) Y = lineState (trunc x δ₁) Y := by
    set total : ℝ → ℕ := fun δ ↦ progress (cutState x Y δ) + progress (cutState (-x) Y' δ) with htotal
    set V : Set ℕ := total '' Ioc 0 δ₀ with hV
    have hne : V.Nonempty := ⟨_, δ₀, ⟨hδ₀, le_rfl⟩, rfl⟩
    have hbdd : BddAbove V := by
      refine ⟨(Y.card + 1) + (Y'.card + 1), ?_⟩
      rintro _ ⟨δ, -, rfl⟩
      exact Nat.add_le_add (progress_cutState_le _ _ _) (progress_cutState_le _ _ _)
    obtain ⟨δ₁, h₁, hmax⟩ := Nat.sSup_mem hne hbdd
    refine ⟨δ₁, h₁.1, h₁.2, fun δ hδ h ↦ ?_⟩
    have P := progress_cutState hx (Y := Y) hδ h fun y hy ↦ h₁.2.trans (hY₀ y hy)
    have N := progress_cutState hx' (Y := Y') hδ h fun y hy ↦ h₁.2.trans (hY₀' y hy)
    have hle : total δ ≤ total δ₁ := hmax ▸ le_csSup hbdd ⟨δ, ⟨hδ, h.trans h₁.2⟩, rfl⟩
    simp only [htotal] at hle
    have eP := P.2 (by have := P.1; have := N.1; omega)
    have eN := N.2 (by have := P.1; have := N.1; omega)
    simp only [lineState, map_neg_trunc, ← hY']
    exact Prod.ext eP eN
  have hY₁ : ∀ y ∈ Y, δ₁ ≤ |y| := fun y hy ↦ h₁₀.trans (hY₀ y hy)
  have hY₁' : ∀ y ∈ Y', δ₁ ≤ |y| := fun y hy ↦ h₁₀.trans (hY₀' y hy)
  have hX0 : ∀ δ, 0 < δ → ∀ a ∈ trunc x δ, a ≠ 0 := fun δ hδ a ha ↦ by
    obtain ⟨n, -, rfl⟩ := (mem_trunc hx hδ).1 ha
    exact hx0 n
  have hne : trunc x δ₁ ≠ Y := by
    intro e
    have : Finset.range (Y.card + 1) ⊆ idx x δ₁ := fun n hn ↦
      (mem_idx hx hδ₁).2 (h₁₀.trans (hbig n (by simp at hn; omega)))
    have h1 := Finset.card_le_card this
    have h2 : (idx x δ₁).card = Y.card := by rw [← e, trunc, Multiset.card_map, Finset.card_val]
    rw [Finset.card_range] at h1
    omega
  set Δ : ℝ[X] → ℝ := fun F ↦ (∑' n, F.eval (x n)) - (Y.map fun y ↦ F.eval y).sum with hΔ
  have hpoly : ∀ a c, HasSum (fun n ↦ (testPoly E K a c).eval (x n))
      (a * (∑' n, x n ^ E) + ∑ i ∈ Finset.range K, c i * ∑' n, x n ^ (E + (i + 1))) := by
    intro a c
    simp only [eval_testPoly]
    exact ((hsum 0).hasSum.mul_left a).add (hasSum_sum fun i _ ↦ (hsum (i + 1)).hasSum.mul_left (c i))
  have hval : ∀ a c, Δ (testPoly E K a c) = a * ((∑' n, x n ^ E) - (Y.map (· ^ E)).sum) := by
    intro a c
    have : ∑ i ∈ Finset.range K, c i * ∑' n, x n ^ (E + (i + 1)) =
        ∑ i ∈ Finset.range K, c i * (Y.map (· ^ (E + (i + 1)))).sum :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hp (i + 1) (Finset.mem_Icc.2 ⟨by omega, by simp at hi; omega⟩)]
    simp only [hΔ, (hpoly a c).tsum_eq, sum_eval_testPoly, this]
    ring
  obtain ⟨c, hc⟩ := core hE hE2 hY0 hYK (trunc x δ₁) (trunc x '' Ioc 0 δ₁)
    (by rintro _ ⟨δ, hδ, rfl⟩; exact stable δ hδ.1 hδ.2) Δ (fun c ↦ by rw [hval, zero_mul]) (fun a c h ↦ by
      set F := testPoly E K a c with hF
      have hF0 : F.eval 0 = 0 := eval_zero_testPoly (by omega) K a c
      -- A positive lower bound for all small cut offs.
      obtain ⟨ε, hε, δ', hδ', hbound⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ δ' > 0, ∀ δ, 0 < δ → δ ≤ δ' →
          ε ≤ ((trunc x δ).map fun t ↦ F.eval t).sum - (Y.map fun t ↦ F.eval t).sum := by
        have H : ∀ δ, 0 < δ → δ ≤ δ₁ → _ := fun δ hδ hle ↦
          le_sum_sub_sum (hX0 δ hδ) hY0 hF0 (h _ ⟨δ, ⟨hδ, hle⟩, rfl⟩).1 (h _ ⟨δ, ⟨hδ, hle⟩, rfl⟩).2
        simp only [map_neg_trunc, ← hY'] at H
        have hstep := exists_step_ne_zero (hX0 δ₁ hδ₁) hY0 hne
        rw [map_neg_trunc, ← hY'] at hstep
        rcases hstep with ⟨s, hs, hw⟩ | ⟨s, hs, hw⟩
        · obtain ⟨s', hw', δ', hδ', hle, hmem⟩ := persist hx hδ₁ hY₁ hs hw
          refine ⟨s'.w * (F.eval s'.hi - F.eval s'.lo), ?_, δ', hδ', fun δ hδ h' ↦ ?_⟩
          · exact ((H δ' hδ' hle).1 s' (hmem δ' hδ' le_rfl) hw').1
          · exact ((H δ hδ (h'.trans hle)).1 s' (hmem δ hδ h') hw').2
        · obtain ⟨s', hw', δ', hδ', hle, hmem⟩ := persist hx' hδ₁ hY₁' hs hw
          refine ⟨s'.w * (F.eval (-s'.hi) - F.eval (-s'.lo)), ?_, δ', hδ', fun δ hδ h' ↦ ?_⟩
          · exact ((H δ' hδ' hle).2 s' (hmem δ' hδ' le_rfl) hw').1
          · exact ((H δ hδ (h'.trans hle)).2 s' (hmem δ hδ h') hw').2
      -- The truncated sums converge.
      set δs : ℕ → ℝ := fun m ↦ δ' / (m + 1) with hδs
      have hpos : ∀ m, 0 < δs m := fun m ↦ div_pos hδ' (by positivity)
      have hle : ∀ m, δs m ≤ δ' := fun m ↦ div_le_self hδ'.le (by simp)
      have hidx : Tendsto (fun m ↦ idx x (δs m)) atTop atTop := by
        refine tendsto_atTop_finset_of_monotone (fun m m' hm n hn ↦ ?_) fun n ↦ ?_
        · rw [mem_idx hx (hpos _)] at hn ⊢
          refine le_trans ?_ hn
          exact div_le_div_of_nonneg_left hδ'.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        · obtain ⟨m, hm⟩ := exists_nat_gt (δ' / |x n|)
          refine ⟨m, (mem_idx hx (hpos _)).2 ?_⟩
          have h0 : 0 < |x n| := abs_pos.2 (hx0 n)
          rw [div_lt_iff₀ h0] at hm
          rw [hδs]
          dsimp only
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      have hlim : Tendsto (fun m ↦ ((trunc x (δs m)).map fun t ↦ F.eval t).sum - (Y.map fun t ↦ F.eval t).sum)
          atTop (𝓝 (Δ F)) := by
        refine (?_ : Tendsto _ atTop (𝓝 (∑' n, F.eval (x n)))).sub_const _
        have e : ∀ m, ((trunc x (δs m)).map fun t ↦ F.eval t).sum = ∑ n ∈ idx x (δs m), F.eval (x n) := fun m ↦ by
          rw [trunc, Multiset.map_map]
          rfl
        simp only [e]
        exact (hpoly a c).summable.hasSum.comp hidx
      exact hε.trans_le (ge_of_tendsto' hlim fun m ↦ hbound _ (hpos m) (hle m)))
  rw [hval] at hc
  have := pos_of_mul_pos_right hc (inv_nonneg.2 (Nat.cast_nonneg E))
  linarith

end Hayman274
