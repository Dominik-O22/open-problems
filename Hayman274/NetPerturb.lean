module

public import Mathlib

@[expose] public section

/-!
# Infinitely many zeros reduce to finitely many (net proof, Lemma 12)

Move one copy of each of `K` distinct nonzero values of `x` and drop the tail beyond an index `N`. The moved points
absorb the tail's power sums of degrees `E+1..E+K`. By the inverse function theorem (Vandermonde Jacobian at distinct
nonzero nodes) they have a local inverse, and the tail is small, so the moved points stay near the nodes. Their change
to the `E`-th power sum is at most `L δ` times the tail's `E`-th power sum, where `δ` bounds the tail's terms and
`L δ < 1`, so `p_E` drops.
`exists_local_inverse_nodes` is the local inverse; `weights_eq_zero` (Vandermonde) makes its Jacobian injective.
-/

namespace Hayman274

/-- `p_k` of the sequence `x`. -/
noncomputable def seqSum (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑' n, x n ^ k

section Vandermonde

open Polynomial

/-- At most `N` distinct points carry no nonzero weights annihilating the powers below `N`. -/
lemma weights_eq_zero {s : Finset ℂ} {c : ℂ → ℂ} {N : ℕ} (hN : s.card ≤ N)
    (h : ∀ j < N, ∑ a ∈ s, c a * a ^ j = 0) {a : ℂ} (ha : a ∈ s) : c a = 0 := by
  set P : ℂ[X] := ∏ b ∈ s.erase a, (X - C b) with hP
  have hdeg : P.natDegree < N := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  have h0 : ∑ b ∈ s, c b * P.eval b = 0 := by
    simp only [eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.sum_congr rfl fun b _ ↦ mul_left_comm (c b) (P.coeff j) (b ^ j), ← Finset.mul_sum,
      h j (Finset.mem_range.1 hj), mul_zero]
  have hPb : ∀ b ∈ s, b ≠ a → P.eval b = 0 := fun b hb hba ↦ by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hba, hb⟩) (by simp)
  have hPa : P.eval a ≠ 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun b hb ↦ ?_
    simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hb).symm
  rw [Finset.sum_eq_single_of_mem a ha fun b hb hba ↦ by rw [hPb b hb hba, mul_zero]] at h0
  exact (mul_eq_zero.1 h0).resolve_right hPa

end Vandermonde

end Hayman274

namespace Hayman274.Net

open Filter Topology

/-! ## Power sums of a finite configuration -/

/-- The power sums of degrees `E+1..E+K` of `u : Fin K → ℝ`, indexed by `j` as degree `E + j + 1`. -/
noncomputable def nodeSums (E : ℕ) {K : ℕ} (u : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ ∑ i, u i ^ (E + j + 1)

/-- The `E`-th power sum `∑ i, u i ^ E`. -/
noncomputable def sumPow (E : ℕ) {K : ℕ} (u : Fin K → ℝ) : ℝ :=
  ∑ i, u i ^ E

/-- The derivative of `nodeSums E` at `c`: row `j` is `(E + j + 1) c_i ^ (E + j)`. -/
noncomputable def nodeSumsDeriv (E : ℕ) {K : ℕ} (c : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    ∑ i, (((E + j + 1 : ℕ) : ℝ) * c i ^ (E + j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i

lemma hasStrictFDerivAt_nodeSums (E : ℕ) {K : ℕ} (c : Fin K → ℝ) :
    HasStrictFDerivAt (nodeSums E) (nodeSumsDeriv E c) c := by
  refine hasStrictFDerivAt_pi.2 fun j ↦ ?_
  have h : ∀ i : Fin K, HasStrictFDerivAt (fun u : Fin K → ℝ ↦ u i ^ (E + j + 1))
      ((((E + j + 1 : ℕ) : ℝ) * c i ^ (E + j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) c := by
    intro i
    have := (hasStrictDerivAt_pow (E + j + 1) (c i)).comp_hasStrictFDerivAt c
      (f := fun u : Fin K → ℝ ↦ u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).hasStrictFDerivAt
    exact this
  exact HasStrictFDerivAt.fun_sum fun i _ ↦ h i

/-- The Jacobian of `nodeSums E` at distinct nonzero nodes is invertible: a kernel vector `w` gives
`∑ i, c_i ^ E w_i c_i ^ j = 0` for `j < K`, and the Vandermonde weights vanish. -/
lemma nodeSumsDeriv_injective {E : ℕ} (hE : E ≠ 0) {K : ℕ} {c : Fin K → ℝ} (hc : Function.Injective c)
    (hc0 : ∀ i, c i ≠ 0) : Function.Injective (nodeSumsDeriv E c) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hmom : ∀ j : ℕ, j < K → ∑ i, c i ^ E * w i * c i ^ j = 0 := fun j hj ↦ by
    have h := congr_fun hw ⟨j, hj⟩
    simp only [nodeSumsDeriv, ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at h
    have hk : ((E + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsplit : ∑ i, c i ^ E * w i * c i ^ j =
        (∑ i, ((E + j + 1 : ℕ) : ℝ) * c i ^ (E + j) * w i) / ((E + j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
      ring
    rw [hsplit, h, zero_div]
  -- Vandermonde at the distinct nodes `c i`, viewed in `ℂ`.
  have hvinj : Function.Injective fun i ↦ (c i : ℂ) := fun a b h ↦ hc (Complex.ofReal_injective h)
  have hzero : ∀ i, ((c i ^ E * w i : ℝ) : ℂ) = 0 := fun i ↦ by
    have := weights_eq_zero (s := Finset.univ.image fun i ↦ (c i : ℂ))
      (c := Function.extend (fun i ↦ (c i : ℂ)) (fun i ↦ ((c i ^ E * w i : ℝ) : ℂ)) 0) (N := K)
      (Finset.card_image_le.trans (by simp)) (fun j hj ↦ ?_)
      (Finset.mem_image_of_mem (fun i ↦ (c i : ℂ)) (Finset.mem_univ i))
    · rwa [hvinj.extend_apply] at this
    · rw [Finset.sum_image fun a _ b _ h ↦ hvinj h]
      simp only [hvinj.extend_apply]
      exact_mod_cast hmom j hj
  refine funext fun i ↦ ?_
  have h := Complex.ofReal_eq_zero.1 (hzero i)
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hc0 i))

/-- A local inverse of `nodeSums E` at distinct nonzero nodes `c`, with a strict derivative at `nodeSums E c`. -/
lemma exists_local_inverse_nodes {E : ℕ} (hE : E ≠ 0) {K : ℕ} {c : Fin K → ℝ} (hc : Function.Injective c)
    (hc0 : ∀ i, c i ≠ 0) :
    ∃ g : (Fin K → ℝ) → (Fin K → ℝ), ∃ L : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ),
      g (nodeSums E c) = c ∧ (∀ᶠ w in 𝓝 (nodeSums E c), nodeSums E (g w) = w) ∧
        HasStrictFDerivAt g L (nodeSums E c) := by
  let e : (Fin K → ℝ) ≃L[ℝ] (Fin K → ℝ) :=
    (LinearEquiv.ofInjectiveEndo (nodeSumsDeriv E c : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ))
      (nodeSumsDeriv_injective hE hc hc0)).toContinuousLinearEquiv
  have hF : HasStrictFDerivAt (nodeSums E) (e : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) c :=
    hasStrictFDerivAt_nodeSums E c
  exact ⟨hF.localInverse (nodeSums E) e c, _, hF.localInverse_apply_image, hF.eventually_right_inverse,
    hF.to_localInverse⟩

/-! ## Tails and nodes -/

/-- The tail `∑_{n} x (n + N) ^ k` of the sequence beyond index `N`. -/
noncomputable def tailSum (x : ℕ → ℝ) (k N : ℕ) : ℝ :=
  ∑' n, x (n + N) ^ k

/-- Eventually `|x n| < δ`, from summability of the `E`-th powers. -/
lemma eventually_abs_lt {E : ℕ} (hE : Even E) {x : ℕ → ℝ} (hs : Summable fun n ↦ x n ^ E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, |x n| < δ := by
  have h := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hδ E))
  filter_upwards [h] with n hn
  have hn' : |x n| ^ E < δ ^ E := by simpa [hE.pow_abs] using hn
  exact lt_of_pow_lt_pow_left₀ E hδ.le hn'

/-- Summability of `x ^ k` for `k ≥ E`, from summability of `x ^ E`. -/
lemma summable_pow_of_le {E : ℕ} (hE : Even E) {x : ℕ → ℝ} (hs : Summable fun n ↦ x n ^ E) {k : ℕ} (hk : E ≤ k) :
    Summable fun n ↦ x n ^ k := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ x n ^ E) hs ?_
  filter_upwards [eventually_abs_lt hE hs one_pos] with n hn
  have h0 : 0 ≤ |x n| := abs_nonneg _
  rw [Real.norm_eq_abs, abs_pow, ← hE.pow_abs]
  calc |x n| ^ k = |x n| ^ E * |x n| ^ (k - E) := by rw [← pow_add]; congr 1; omega
    _ ≤ |x n| ^ E * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 hn.le) (pow_nonneg h0 _)
    _ = |x n| ^ E := mul_one _

/-- The tail of `x ^ k` is at most `δ` times the tail of `x ^ E`, once `|x n| < δ ≤ 1` beyond `N`. -/
lemma abs_tailSum_le {E k N : ℕ} {x : ℕ → ℝ} (hE : Even E) (hs : Summable fun n ↦ x n ^ E) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hN : ∀ n, |x (n + N)| < δ) (hk : E < k) :
    |tailSum x k N| ≤ δ * tailSum x E N := by
  have hsE : Summable fun n ↦ x (n + N) ^ E := (summable_nat_add_iff N).2 hs
  have hbound : ∀ n, |x (n + N) ^ k| ≤ δ * x (n + N) ^ E := fun n ↦ by
    have h0 : 0 ≤ |x (n + N)| := abs_nonneg _
    have hEq : x (n + N) ^ E = |x (n + N)| ^ E := (hE.pow_abs _).symm
    have h1 : |x (n + N)| ^ (k - E) ≤ |x (n + N)| := pow_le_of_le_one h0 (by linarith [hN n]) (by omega)
    rw [abs_pow, hEq, show |x (n + N)| ^ k = |x (n + N)| ^ E * |x (n + N)| ^ (k - E) by
      rw [← pow_add]; congr 1; omega, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (h1.trans (hN n).le) (pow_nonneg h0 _)
  have hsk : Summable fun n ↦ |x (n + N) ^ k| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hbound (hsE.mul_left δ)
  have hsk' : Summable fun n ↦ ‖x (n + N) ^ k‖ := by simpa using hsk
  calc |tailSum x k N| ≤ ∑' n, |x (n + N) ^ k| := by
        unfold tailSum
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsk'
    _ ≤ ∑' n, δ * x (n + N) ^ E := Summable.tsum_le_tsum hbound hsk (hsE.mul_left δ)
    _ = δ * tailSum x E N := by unfold tailSum; rw [tsum_mul_left]

/-- `K` distinct nonzero values of `x`, each taken at an index, when `x` has infinitely many nonzero terms. -/
lemma exists_nodes {E : ℕ} (hE : Even E) {x : ℕ → ℝ} (hs : Summable fun n ↦ x n ^ E)
    (hinf : {n | x n ≠ 0}.Infinite) (K : ℕ) :
    ∃ i : Fin K → ℕ, Function.Injective (fun k ↦ x (i k)) ∧ ∀ k, x (i k) ≠ 0 := by
  -- The values of `x` on its support are infinite: a finite value set would make the support finite,
  -- since each nonzero value is taken at finitely many indices.
  have hV : (x '' {n | x n ≠ 0}).Infinite := by
    intro hfin
    apply hinf
    have hfib : ∀ v ∈ x '' {n | x n ≠ 0}, {n | x n = v}.Finite := by
      rintro v ⟨m, hm0, rfl⟩
      have hpos : 0 < x m ^ E := hE.pow_pos hm0
      refine (eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos))).subset fun n hn ↦ ?_
      have hn' : x n = x m := hn
      simp only [Set.mem_ofPred_eq, not_lt, hn']
      exact le_rfl
    exact (hfin.biUnion hfib).subset fun n hn ↦ Set.mem_biUnion (Set.mem_image_of_mem x hn) rfl
  let e := hV.natEmbedding
  have hidx : ∀ k : ℕ, ∃ n, x n ≠ 0 ∧ x n = (e k : ℝ) := fun k ↦ (e k).2
  choose idx hidx0 hidx using hidx
  refine ⟨fun k : Fin K ↦ idx k.val, fun a b h ↦ ?_, fun k ↦ hidx0 k.val⟩
  have h2 : (e a.val : ℝ) = (e b.val : ℝ) := by rw [← hidx a.val, ← hidx b.val]; exact h
  exact Fin.ext (e.injective (Subtype.ext h2))

/-- The core of Lemma 12, for nodes `c` at indices `i` with `x (i k) = c k`. -/
lemma exists_finite_of_nodes {E : ℕ} (hE : Even E) (hE2 : 2 ≤ E) (K : ℕ) {x : ℕ → ℝ}
    (hs : Summable fun n ↦ x n ^ E) (hinf : {n | x n ≠ 0}.Infinite) {c : Fin K → ℝ} {i : Fin K → ℕ}
    (hxc : ∀ k, x (i k) = c k) (hcinj : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) :
    ∃ X : Multiset ℝ, (∀ a ∈ X, a ≠ 0) ∧ (∀ j ∈ Finset.Icc 1 K, (X.map (· ^ (E + j))).sum = seqSum x (E + j)) ∧
      (X.map (· ^ E)).sum < seqSum x E := by
  have hE0 : E ≠ 0 := by omega
  have hiinj : Function.Injective i := fun a b h ↦ hcinj (by rw [← hxc a, ← hxc b, h])
  -- The removed indices `F` lie below `N0`; the kept head is `range N \ F`, the tail is `n + N`.
  set F : Finset ℕ := Finset.univ.image i with hF
  set N0 : ℕ := F.sup id + 1 with hN0
  obtain ⟨g, L, hg_c, hg_inv, hg_der⟩ := exists_local_inverse_nodes hE0 hcinj hc0
  -- `w ↦ ∑ (g w k) ^ E` has a strict derivative at the nodes, so it is Lipschitz on a neighbourhood.
  have hcd : ContDiff ℝ 1 (sumPow E : (Fin K → ℝ) → ℝ) := by unfold sumPow; fun_prop
  have hψ : HasStrictFDerivAt (sumPow E : (Fin K → ℝ) → ℝ) (fderiv ℝ (sumPow E : (Fin K → ℝ) → ℝ) c)
      (g (nodeSums E c)) := by
    rw [hg_c]
    exact (hcd.contDiffAt).hasStrictFDerivAt_fderiv one_ne_zero
  have hφ := hψ.comp (nodeSums E c) hg_der
  obtain ⟨Lφ, s, hs_nhds, hLip⟩ := hφ.exists_lipschitzOnWith
  -- the local inverse has nonzero coordinates near the nodes
  have hgne : ∀ᶠ w in 𝓝 (nodeSums E c), ∀ k, g w k ≠ 0 := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hgc : Tendsto g (𝓝 (nodeSums E c)) (𝓝 (g (nodeSums E c))) := hg_der.continuousAt
    rw [hg_c] at hgc
    exact (((continuous_apply k).tendsto c).comp hgc).eventually_ne (hc0 k)
  -- the tails `w N = nodeSums E c + (tail_{E+j+1} N)_j` tend to the nodes
  obtain ⟨δ, hδ0, hδ1, hLδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (Lφ : ℝ) * δ < 1 :=
    ⟨1 / ((Lφ : ℝ) + 2), by positivity, (div_le_one (by positivity)).2 (by linarith [NNReal.coe_nonneg Lφ]),
      by rw [mul_one_div, div_lt_one (by positivity)]; linarith⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_abs_lt hE hs (δ := δ) hδ0)
  let w : ℕ → (Fin K → ℝ) := fun N j ↦ nodeSums E c j + tailSum x (E + j + 1) N
  have hw : Tendsto w atTop (𝓝 (nodeSums E c)) := by
    have hv : Tendsto (fun N ↦ fun j : Fin K ↦ tailSum x (E + j + 1) N) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun j ↦ ?_
      exact tendsto_sum_nat_add fun m ↦ x m ^ (E + j + 1)
    have h := (tendsto_const_nhds (x := nodeSums E c)).add hv
    rw [add_zero] at h
    exact h
  have hgood : ∀ᶠ N in atTop, w N ∈ s ∧ (∀ k, g (w N) k ≠ 0) ∧ nodeSums E (g (w N)) = w N :=
    (hw.eventually hs_nhds).and ((hw.eventually hgne).and (hw.eventually hg_inv))
  obtain ⟨N, ⟨hwN, hnz, hinvN⟩, hNge⟩ := (hgood.and (eventually_ge_atTop (N0 ⊔ M))).exists
  have hNM : M ≤ N := le_trans (le_sup_right) hNge
  have hNN0 : N0 ≤ N := le_trans le_sup_left hNge
  -- the moved points: their total displacement is at most `δ` times the tail of `E`-th powers
  have hTnn : 0 ≤ tailSum x E N := by
    unfold tailSum
    exact tsum_nonneg fun n ↦ hE.pow_nonneg _
  have hTpos : 0 < tailSum x E N := by
    obtain ⟨m, hm, hmN⟩ := hinf.exists_gt N
    have hm0 : x m ≠ 0 := hm
    have hpos : 0 < x ((m - N) + N) ^ E := by
      rw [Nat.sub_add_cancel hmN.le]
      exact hE.pow_pos hm0
    unfold tailSum
    exact Summable.tsum_pos ((summable_nat_add_iff N).2 hs) (fun n ↦ hE.pow_nonneg _) (m - N) hpos
  have hwdist : dist (w N) (nodeSums E c) ≤ δ * tailSum x E N := by
    rw [dist_pi_le_iff (mul_nonneg hδ0.le hTnn)]
    intro j
    rw [Real.dist_eq]
    simp only [w, add_sub_cancel_left]
    exact abs_tailSum_le hE hs hδ1 (fun n ↦ hM (n + N) (by omega)) (by omega)
  have hlip : dist (sumPow E (g (w N))) (sumPow E c) ≤ (Lφ : ℝ) * dist (w N) (nodeSums E c) := by
    have := hLip.dist_le_mul (w N) hwN (nodeSums E c) (mem_of_mem_nhds hs_nhds)
    rwa [hg_c] at this
  have hkey : |sumPow E (g (w N)) - sumPow E c| < tailSum x E N := by
    rw [← Real.dist_eq]
    calc dist (sumPow E (g (w N))) (sumPow E c)
        ≤ (Lφ : ℝ) * dist (w N) (nodeSums E c) := hlip
      _ ≤ (Lφ : ℝ) * (δ * tailSum x E N) := mul_le_mul_of_nonneg_left hwdist (NNReal.coe_nonneg _)
      _ = ((Lφ : ℝ) * δ) * tailSum x E N := by ring
      _ < 1 * tailSum x E N := mul_lt_mul_of_pos_right hLδ hTpos
      _ = tailSum x E N := one_mul _
  -- the sum splits into the head (indices below `N` outside `F`) and the tail
  have hsplit : ∀ k, E ≤ k → seqSum x k = ∑ l, c l ^ k + ∑ n ∈ Finset.range N \ F, x n ^ k + tailSum x k N := by
    intro k hk
    have hsum : Summable fun n ↦ x n ^ k := summable_pow_of_le hE hs hk
    have hFsub : F ⊆ Finset.range N := by
      intro n hn
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hn
      rw [Finset.mem_range]
      have : i j ≤ F.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem i (Finset.mem_univ j))
      omega
    have hFsum : ∑ n ∈ F, x n ^ k = ∑ l, c l ^ k := by
      rw [hF, Finset.sum_image fun a _ b _ h ↦ hiinj h]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hxc l]
    rw [seqSum, ← hsum.sum_add_tsum_nat_add N, ← Finset.sum_sdiff hFsub (f := fun n ↦ x n ^ k), hFsum, tailSum]
    ring
  -- the kept points: the moved points `u = g (w N)` and the head `x n` for `n < N`, `n ∉ F`, `x n ≠ 0`
  set u := g (w N) with hu
  set Hd : Multiset ℝ := ((Finset.range N \ F).filter fun n ↦ x n ≠ 0).val.map x with hHd
  have hpow : ∀ k : ℕ, k ≠ 0 → ((Finset.univ.val.map u + Hd).map (· ^ k)).sum =
      ∑ l, u l ^ k + ∑ n ∈ Finset.range N \ F, x n ^ k := by
    intro k hk
    simp only [Multiset.map_add, Multiset.sum_add, hHd, Multiset.map_map, Function.comp_def]
    congr 1
    exact Finset.sum_filter_of_ne fun n _ hfn hx0 ↦ hfn (by simp [hx0, zero_pow hk])
  -- the moved points match the tails: `∑ u_l ^ k = ∑ c_l ^ k + tail_k` for `E < k ≤ E + K`
  have hmoment : ∀ k, E < k → k ≤ E + K → ∑ l, u l ^ k = ∑ l, c l ^ k + tailSum x k N := by
    intro k hk1 hk2
    have hj : E + (k - E - 1) + 1 = k := by omega
    have h := congrFun hinvN ⟨k - E - 1, by omega⟩
    simp only [nodeSums, w, hj] at h
    exact h
  refine ⟨Finset.univ.val.map u + Hd, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.1 ha with ha | ha
    · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ha
      exact hnz l
    · obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 ha
      have hn' : n ∈ (Finset.range N \ F).filter (fun n ↦ x n ≠ 0) := hn
      exact (Finset.mem_filter.1 hn').2
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [hpow (E + j) (by omega), hsplit (E + j) (by omega), hmoment (E + j) (by omega) (by omega)]
    ring
  · rw [hpow E (by omega), hsplit E le_rfl]
    have h := abs_lt.1 hkey
    unfold sumPow at h
    linarith [h.2]

/-- **Lemma 12**: an infinite configuration has a finite one with the same power sums in the degrees `E+1..E+K` and a
smaller `p_E`. -/
lemma exists_finite_of_infinite {E : ℕ} (hE : Even E) (hE2 : 2 ≤ E) (K : ℕ) {x : ℕ → ℝ}
    (hs : Summable fun n ↦ x n ^ E) (hinf : {n | x n ≠ 0}.Infinite) :
    ∃ X : Multiset ℝ, (∀ a ∈ X, a ≠ 0) ∧ (∀ j ∈ Finset.Icc 1 K, (X.map (· ^ (E + j))).sum = seqSum x (E + j)) ∧
      (X.map (· ^ E)).sum < seqSum x E := by
  obtain ⟨i, hci, hi0⟩ := exists_nodes hE hs hinf K
  exact exists_finite_of_nodes hE hE2 K hs hinf (c := fun k ↦ x (i k)) (i := i) (fun k ↦ rfl) hci hi0

end Hayman274.Net
