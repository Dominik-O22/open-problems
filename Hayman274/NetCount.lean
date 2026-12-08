module

public import Hayman274.NetPlanar
public import Hayman274.NetSectors
public import Hayman274.NetEnds
public import Hayman274.NetLocal

@[expose] public section

/-!
# The count (net proof, section 4: Proposition 11 and Theorem 1 for `Φ`)

`card_le_of_ends` is Proposition 11 as pure combinatorics: `K i` is the set of indices of the ends in `Ω_i`, `pos i` and
`neg i` say that `Ω_i` has a positive, negative pole on its boundary. `M_le` is `M ≤ deg A + d + δ`.
-/

namespace Hayman274.Net

open Complex Set Polynomial

/-- **Proposition 11**, the bookkeeping: at most `d + δ` regions have no zero on their boundary. -/
lemma card_le_of_ends {M d : ℕ} {q : ℝ} (hq : d ≠ 0 → q ≠ 0) (Z : Finset (Fin M)) (K : Fin M → Set ℕ)
    (pos neg : Fin M → Prop) (hKd : ∀ i, ∀ k ∈ K i, k ≤ d)
    (hmono : ∀ i j, i < j → ∀ a ∈ K i, ∀ b ∈ K j, a ≤ b)
    (hzero : ∀ i ∈ Z, ∃ k ∈ K i, d = 0 ∨ 0 < q * (-1) ^ k)
    (hpole : ∀ i ∈ Z, (∀ k ∈ K i, d = 0 ∨ 0 < q * (-1) ^ k) → pos i ∨ neg i)
    (hpos : ∀ i j, pos i → j < i → ∀ k, k ∉ K j) (hneg : ∀ i j, neg i → i < j → ∀ k, k ∉ K j) :
    Z.card ≤ d + if d = 0 then 2 else (if 0 < q then 1 else 0) + (if 0 < q * (-1) ^ d then 1 else 0) := by
  classical
  -- A positive pole forces the minimum of `Z`, a negative pole the maximum.
  have hmin : ∀ i ∈ Z, pos i → ∀ j ∈ Z, i ≤ j := fun i _ hp j hj ↦ not_lt.1 fun h ↦ by
    obtain ⟨k, hk, -⟩ := hzero j hj
    exact hpos i j hp h k hk
  have hmax : ∀ i ∈ Z, neg i → ∀ j ∈ Z, j ≤ i := fun i _ hn j hj ↦ not_lt.1 fun h ↦ by
    obtain ⟨k, hk, -⟩ := hzero j hj
    exact hneg i j hn h k hk
  split_ifs with hd hq0 hqd hqd
  · -- `d = 0`: every element of `Z` is a minimum or a maximum.
    subst hd
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · simp
    have : Z ⊆ {Z.min' hne, Z.max' hne} := fun i hi ↦ by
      rcases hpole i hi (fun _ _ ↦ .inl rfl) with h | h
      · exact Finset.mem_insert.2 (.inl (le_antisymm (hmin i hi h _ (Z.min'_mem hne)) (Z.min'_le i hi)))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.2 (le_antisymm (Z.le_max' i hi) (hmax i hi h _ (Z.max'_mem hne))))
    exact (Finset.card_le_card this).trans (Finset.card_le_two.trans (by simp))
  all_goals
    rcases le_or_gt Z.card 1 with h1 | h1
    · omega
  all_goals
    -- No element is both, as `Z` has at least two elements.
    have hnot : ∀ i ∈ Z, ∀ j ∈ Z, i < j → ¬neg i ∧ ¬pos j := fun i hi j hj hij ↦
      ⟨fun h ↦ (hmax i hi h j hj).not_gt hij, fun h ↦ (hmin j hj h i hi).not_gt hij⟩
    -- A type 1 element has two different indices.
    have htwo : ∀ i ∈ Z, ¬pos i → ¬neg i → ∃ a ∈ K i, ∃ b ∈ K i, a < b := fun i hi hp hn ↦ by
      obtain ⟨a, ha, haz⟩ := hzero i hi
      obtain ⟨b, hb, hbz⟩ : ∃ b ∈ K i, ¬(d = 0 ∨ 0 < q * (-1) ^ b) := by
        by_contra hc
        push Not at hc
        exact (hpole i hi hc).elim hp hn
      rcases lt_trichotomy a b with h | rfl | h
      exacts [⟨a, ha, b, hb, h⟩, (hbz haz).elim, ⟨b, hb, a, ha, h⟩]
    obtain ⟨δp, hδp⟩ : ∃ n : ℕ, n = if 0 < q then 1 else 0 := ⟨_, rfl⟩
    -- Below a negative pole, the `c`-th element of `Z` reaches index `c - δ₊`.
    have key : ∀ i ∈ Z, (neg i → ∃ j ∈ Z, i < j) → ∃ k ∈ K i, (Z.filter (· ≤ i)).card ≤ k + δp := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        intro hi hni
        rcases (Z.filter (· < i)).eq_empty_or_nonempty with hlow | hlow
        · have hc : Z.filter (· ≤ i) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hj, hji⟩ ↦ hji.eq_of_not_lt fun h ↦ ?_, fun h ↦ ⟨h ▸ hi, h.le⟩⟩
            exact Finset.notMem_empty j (hlow ▸ Finset.mem_filter.2 ⟨hj, h⟩)
          have hnn : ¬neg i := fun h ↦ by
            obtain ⟨j, hj, hij⟩ := hni h
            exact (hmax i hi h j hj).not_gt hij
          rw [hc, Finset.card_singleton]
          by_cases hp : pos i
          · obtain ⟨k, hk, hkz⟩ := hzero i hi
            refine ⟨k, hk, ?_⟩
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · have : 0 < q := by simpa [hd] using hkz
              simp [hδp, this]
            · omega
          · obtain ⟨a, -, b, hb, hab⟩ := htwo i hi hp hnn
            exact ⟨b, hb, by omega⟩
        · set j := (Z.filter (· < i)).max' hlow with hj
          obtain ⟨hjZ, hji⟩ := Finset.mem_filter.1 ((Z.filter (· < i)).max'_mem hlow)
          rw [← hj] at hjZ hji
          have hnj : ¬neg j := (hnot j hjZ i hi hji).1
          obtain ⟨k, hk, hkc⟩ := ih j hji hjZ fun h ↦ (hnj h).elim
          have hnn : ¬neg i := fun h ↦ by
            obtain ⟨l, hl, hil⟩ := hni h
            exact (hmax i hi h l hl).not_gt hil
          obtain ⟨a, ha, b, hb, hab⟩ := htwo i hi (hnot j hjZ i hi hji).2 hnn
          have hc : Z.filter (· ≤ i) = insert i (Z.filter (· ≤ j)) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hl, hli⟩
              rcases hli.eq_or_lt with h | h
              · exact .inl h
              · exact .inr ⟨hl, (Z.filter (· < i)).le_max' l (Finset.mem_filter.2 ⟨hl, h⟩)⟩
            · rintro (h | ⟨hl, hlj⟩)
              exacts [⟨h ▸ hi, h.le⟩, ⟨hl, hlj.trans hji.le⟩]
          have hka := hmono j i hji k hk a ha
          refine ⟨b, hb, ?_⟩
          rw [hc]
          exact (Finset.card_insert_le _ _).trans (by omega)
    have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
    set m := Z.max' hne with hm
    have hmZ : m ∈ Z := Z.max'_mem hne
    have hall : Z.filter (· ≤ m) = Z := Finset.filter_true_of_mem fun i hi ↦ Z.le_max' i hi
    have hbound : Z.card ≤ d + δp + if 0 < q * (-1) ^ d then 1 else 0 := by
      by_cases hn : neg m
      · -- The last element has a negative pole: count up to its predecessor.
        have hlow : (Z.erase m).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hmZ]; omega)
        set j := (Z.erase m).max' hlow with hj
        obtain ⟨hjm, hjZ⟩ := Finset.mem_erase.1 ((Z.erase m).max'_mem hlow)
        rw [← hj] at hjm hjZ
        have hjm' : j < m := lt_of_le_of_ne (Z.le_max' j hjZ) hjm
        obtain ⟨k, hk, hkc⟩ := key j hjZ fun _ ↦ ⟨m, hmZ, hjm'⟩
        have hc : Z.filter (· ≤ j) = Z.erase m := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hl, hlj⟩ ↦ ⟨(hlj.trans_lt hjm').ne, hl⟩, fun ⟨hlm, hl⟩ ↦ ⟨hl, ?_⟩⟩
          exact (Z.erase m).le_max' l (Finset.mem_erase.2 ⟨hlm, hl⟩)
        rw [hc, Finset.card_erase_of_mem hmZ] at hkc
        obtain ⟨l, hl, hlz⟩ := hzero m hmZ
        have hkl := hmono j m hjm' k hk l hl
        have hld := hKd m l hl
        rcases hld.lt_or_eq with h | h
        · omega
        · have : 0 < q * (-1) ^ d := by simpa [hd, h] using hlz
          simp only [this, ite_true]
          omega
      · obtain ⟨k, hk, hkc⟩ := key m hmZ fun h ↦ (hn h).elim
        rw [hall] at hkc
        have := hKd m k hk
        omega
    split_ifs at hbound hδp
    omega

/-- **Theorem 1 for `Φ`**: `M ≤ deg A + d + δ`. -/
theorem M_le (N : NetData) (h : N.d ≠ 0 ∨ N.A.natDegree < N.B.natDegree) :
    N.M ≤ N.A.natDegree + N.d + delta N.Q := by
  classical
  obtain ⟨S⟩ := exists_innerSectors N
  obtain ⟨E⟩ : Nonempty (EndSystem N) := by
    rcases Nat.eq_zero_or_pos N.d with hd | hd
    · exact exists_endSystem_of_d_eq_zero N hd (h.resolve_left (not_not_intro hd))
    · exact exists_endSystem_of_d_pos N hd
  obtain ⟨ρ, R, hρ⟩ := exists_radii S E
  have hinj := region_injective S E
  set Z : Finset (Fin N.M) := {i | ∀ z ∈ closure (S.region i), aeval z N.A ≠ 0} with hZ
  -- (4.1): the other regions have a zero on their boundary.
  have h41 : (Zᶜ).card ≤ N.A.natDegree := by
    rw [← Fintype.card_coe]
    refine card_le_natDegree_of_zero_mem_closure N (fun i : (Zᶜ : Finset _) ↦ S.region i)
      (fun i ↦ S.isRegion_region i) (hinj.comp Subtype.val_injective) fun i ↦ ?_
    have := Finset.mem_compl.1 i.2
    simp only [hZ, Finset.mem_filter_univ] at this
    push Not at this
    exact this
  -- Proposition 11.
  have hq : N.d ≠ 0 → N.Q.leadingCoeff ≠ 0 := fun hd ↦
    leadingCoeff_ne_zero.2 fun e ↦ hd (by simp [NetData.d, e])
  have h11 : Z.card ≤ N.d + if N.d = 0 then 2 else (if 0 < N.Q.leadingCoeff then 1 else 0) +
      (if 0 < N.Q.leadingCoeff * (-1) ^ N.d then 1 else 0) := by
    refine card_le_of_ends hq Z (fun i ↦ {k | ∃ σ, E.set σ ⊆ S.region i ∧ E.index σ = k})
      (fun i ↦ ∃ p ∈ closure (S.region i), aeval p N.B = 0 ∧ 0 < p.re)
      (fun i ↦ ∃ p ∈ closure (S.region i), aeval p N.B = 0 ∧ p.re < 0) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro i k ⟨σ, -, rfl⟩
      exact E.index_le σ
    · rintro i j hij a ⟨σ, hσ, rfl⟩ b ⟨τ, hτ, rfl⟩
      exact index_le_of_lt S E hij hσ hτ
    · intro i hi
      obtain ⟨σ, hσz, hσ⟩ := exists_zeroType_end E (S.isRegion_region i) (hρ.meet i) (by simpa [hZ] using hi)
      exact ⟨_, ⟨σ, hσ, rfl⟩, hσz⟩
    · intro i _ hall
      by_cases hp : ∃ p ∈ closure (S.region i), aeval p N.B = 0
      · obtain ⟨p, hpc, hp⟩ := hp
        have him := N.im_eq_zero_of_pole hp
        have hre : p.re ≠ 0 := fun e ↦ by
          have : p = 0 := Complex.ext e him
          rw [this] at hp
          exact (S.regular 0 (by simpa using S.ρ₀_pos.le)).2 hp
        rcases hre.lt_or_gt with h | h
        exacts [.inr ⟨p, hpc, hp, h⟩, .inl ⟨p, hpc, hp, h⟩]
      · push Not at hp
        obtain ⟨σ, hσz, hσ⟩ := exists_poleType_end E (S.isRegion_region i) (hρ.meet i) hp
        exact (hσz (hall _ ⟨σ, hσ, rfl⟩)).elim
    · rintro i j ⟨p, hpc, hp, h0⟩ hji k ⟨σ, hσ, -⟩
      exact no_end_below_of_pos_pole S E hji hp h0 hpc σ hσ
    · rintro i j ⟨p, hpc, hp, h0⟩ hij k ⟨σ, hσ, -⟩
      exact no_end_above_of_neg_pole S E hij hp h0 hpc σ hσ
  have hsum := Finset.card_add_card_compl Z
  rw [Fintype.card_fin] at hsum
  have hdelta : delta N.Q = if N.d = 0 then 2 else (if 0 < N.Q.leadingCoeff then 1 else 0) +
      (if 0 < N.Q.leadingCoeff * (-1) ^ N.d then 1 else 0) := rfl
  omega

end Hayman274.Net
