module

public import Hayman274.Reduction

@[expose] public section

/-!
# The net of `T / f`: definitions (net proof, sections 1 and 2)

`NetData` is `Φ = A e^{-Q} / B` with the common factors of `T` and `p` already cancelled. `Φ - 1` vanishes to order
`M` at `0`. A region is a component of `free`, the points of the open upper half plane where `Φ` is not real.

The neighbourhood of `0` and the neighbourhood of `∞` are both described by *tubes*
`{z | ‖z‖ ∈ I, lo ‖z‖ < arg z < hi ‖z‖}`:

* `InnerSectors`: the `M` sectors at `0`. This replaces the conformal coordinate of Lemma 1 at `0`, so the domain of the
  crossing arguments is a plain half annulus.
* `EndSystem`: the ends at `∞`, properties (E1)-(E5).
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate

/-- `Φ = A e^{-Q} / B`, real, with `A`, `B` coprime, `B` real-rooted and `Φ - 1` of order `M` at `0`. -/
structure NetData where
  A : ℝ[X]
  B : ℝ[X]
  Q : ℝ[X]
  M : ℕ
  coprime : IsCoprime A B
  splits : B.Splits
  A0 : A.eval 0 = 1
  B0 : B.eval 0 = 1
  Q0 : Q.eval 0 = 0
  M_pos : 0 < M
  order : analyticOrderAt (fun z : ℂ ↦ aeval z A * exp (-aeval z Q) / aeval z B - 1) 0 = M

/-- The number of real directions along which `|e^Q p| → ∞`, with the convention `2` for `Q` constant. -/
noncomputable def delta (Q : ℝ[X]) : ℕ :=
  if Q.natDegree = 0 then 2
  else (if 0 < Q.leadingCoeff then 1 else 0) + (if 0 < Q.leadingCoeff * (-1) ^ Q.natDegree then 1 else 0)

/-- The points of the tube over the radii `I` between the angles `lo` and `hi`. -/
def tube (I : Set ℝ) (lo hi : ℝ → ℝ) : Set ℂ := {z | ‖z‖ ∈ I ∧ lo ‖z‖ < z.arg ∧ z.arg < hi ‖z‖}

/-- A well formed tube: continuous walls `0 ≤ lo < hi ≤ π`. -/
structure TubeOK (I : Set ℝ) (lo hi : ℝ → ℝ) : Prop where
  cont_lo : ContinuousOn lo I
  cont_hi : ContinuousOn hi I
  nonneg : ∀ r ∈ I, 0 ≤ lo r
  lt : ∀ r ∈ I, lo r < hi r
  le_pi : ∀ r ∈ I, hi r ≤ π

/-- The point of radius `r` and angle `θ`. -/
noncomputable def polar (r θ : ℝ) : ℂ := r * exp (θ * I)

lemma norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [polar, norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr]

lemma arg_polar {r θ : ℝ} (hr : 0 < r) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : (polar r θ).arg = θ := by
  rw [polar, exp_mul_I, arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], h1⟩]

lemma im_polar (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  rw [polar, im_ofReal_mul, exp_ofReal_mul_I_im]

lemma polar_norm_arg (z : ℂ) : polar ‖z‖ z.arg = z := norm_mul_exp_arg_mul_I z

/-- The middle of the tube at radius `r`. -/
lemma polar_mem_tube {I : Set ℝ} {lo hi : ℝ → ℝ} (h : TubeOK I lo hi) {r : ℝ} (hr : r ∈ I) (hr0 : 0 < r) {θ : ℝ}
    (h1 : lo r < θ) (h2 : θ < hi r) : polar r θ ∈ tube I lo hi := by
  have h0 : 0 ≤ θ := (h.nonneg r hr).trans h1.le
  have hpi : θ ≤ π := h2.le.trans (h.le_pi r hr)
  rw [tube, mem_ofPred_eq, norm_polar hr0.le, arg_polar hr0 h0 hpi]
  exact ⟨hr, h1, h2⟩

lemma im_pos_of_mem_tube {I : Set ℝ} {lo hi : ℝ → ℝ} (h : TubeOK I lo hi) {z : ℂ} (hz : z ∈ tube I lo hi) :
    0 < z.im := by
  obtain ⟨hr, h1, h2⟩ := hz
  have h0 : 0 < z.arg := (h.nonneg _ hr).trans_lt h1
  have hpi : z.arg < π := h2.trans_le (h.le_pi _ hr)
  have hz0 : z ≠ 0 := fun e ↦ by rw [e, arg_zero] at h0; exact lt_irrefl _ h0
  have := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [← polar_norm_arg z, im_polar]
  exact mul_pos (norm_pos_iff.2 hz0) this

namespace NetData

variable (N : NetData)

/-- `Φ = T / f`. At a pole Lean's value is `0`; poles are described by `aeval z N.B = 0`. -/
noncomputable def Φ (z : ℂ) : ℂ := aeval z N.A * exp (-aeval z N.Q) / aeval z N.B

/-- The degree of `Q`. -/
noncomputable def d : ℕ := N.Q.natDegree

/-- The complement of the net in the open upper half plane. -/
def free : Set ℂ := {z | 0 < z.im ∧ (N.Φ z).im ≠ 0}

/-- A region: a connected component of `free`. -/
def IsRegion (Ω : Set ℂ) : Prop := ∃ z ∈ N.free, Ω = connectedComponentIn N.free z

lemma conj_aeval (p : ℝ[X]) (z : ℂ) : aeval (conj z) p = conj (aeval z p) :=
  aeval_algHom_apply conjAe.toAlgHom z p

lemma Φ_conj (z : ℂ) : N.Φ (conj z) = conj (N.Φ z) := by
  simp [Φ, conj_aeval, map_div₀, ← exp_conj]

/-- `Φ` is real on the real axis. -/
lemma Φ_ofReal_im (x : ℝ) : (N.Φ x).im = 0 := by
  have h := N.Φ_conj x
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

/-- Poles are real. -/
lemma im_eq_zero_of_pole {z : ℂ} (h : aeval z N.B = 0) : z.im = 0 := by
  have hB : N.B ≠ 0 := fun e ↦ by simpa [e] using N.B0
  have hm : z ∈ (N.B.map (algebraMap ℝ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hB), IsRoot, eval_map_algebraMap]
    exact h
  rw [N.splits.roots_map] at hm
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hm
  exact ofReal_im x

lemma pole_ne_zero {z : ℂ} (h : aeval z N.A = 0) : aeval z N.B ≠ 0 := by
  obtain ⟨a, b, hab⟩ := N.coprime
  intro hb
  have := congrArg (aeval z) hab
  simp [h, hb] at this

lemma continuousAt_Φ {z : ℂ} (hz : aeval z N.B ≠ 0) : ContinuousAt N.Φ z :=
  (((N.A.continuous_aeval).mul (N.Q.continuous_aeval.neg.cexp)).continuousAt).div
    N.B.continuous_aeval.continuousAt hz

lemma differentiableAt_Φ {z : ℂ} (hz : aeval z N.B ≠ 0) : DifferentiableAt ℂ N.Φ z :=
  (((N.A.differentiable_aeval _).mul (N.Q.differentiable_aeval _).neg.cexp)).div (N.B.differentiable_aeval _) hz

lemma differentiableAt_Φ_of_im_pos {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ N.Φ z :=
  N.differentiableAt_Φ fun h ↦ hz.ne' (N.im_eq_zero_of_pole h)

lemma isOpen_free : IsOpen N.free := by
  have h : ContinuousOn N.Φ {z | 0 < z.im} := fun z hz ↦
    (N.differentiableAt_Φ_of_im_pos hz).continuousAt.continuousWithinAt
  exact (continuous_im.comp_continuousOn h).isOpen_inter_preimage (isOpen_lt continuous_const continuous_im)
    isOpen_compl_singleton

variable {N} {Ω Ω' : Set ℂ}

lemma IsRegion.subset (h : N.IsRegion Ω) : Ω ⊆ N.free := by
  obtain ⟨z, -, rfl⟩ := h
  exact connectedComponentIn_subset _ _

lemma IsRegion.isOpen (h : N.IsRegion Ω) : IsOpen Ω := by
  obtain ⟨z, -, rfl⟩ := h
  exact N.isOpen_free.connectedComponentIn

lemma IsRegion.nonempty (h : N.IsRegion Ω) : Ω.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, mem_connectedComponentIn hz⟩

lemma IsRegion.isPreconnected (h : N.IsRegion Ω) : IsPreconnected Ω := by
  obtain ⟨z, -, rfl⟩ := h
  exact isPreconnected_connectedComponentIn

/-- A preconnected subset of `free` that meets a region lies in it. -/
lemma IsRegion.subset_of_inter (h : N.IsRegion Ω) {S : Set ℂ} (hS : IsPreconnected S) (hSf : S ⊆ N.free)
    (hne : (S ∩ Ω).Nonempty) : S ⊆ Ω := by
  obtain ⟨z, -, rfl⟩ := h
  obtain ⟨w, hwS, hw⟩ := hne
  rw [connectedComponentIn_eq hw]
  exact hS.subset_connectedComponentIn hwS hSf

lemma IsRegion.eq_of_inter (h : N.IsRegion Ω) (h' : N.IsRegion Ω') (hne : (Ω ∩ Ω').Nonempty) : Ω = Ω' :=
  (h'.subset_of_inter h.isPreconnected h.subset hne).antisymm
    (h.subset_of_inter h'.isPreconnected h'.subset (inter_comm Ω Ω' ▸ hne))

/-- `Im Φ` does not change sign on a region. -/
lemma IsRegion.im_mul_im_pos (h : N.IsRegion Ω) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    0 < (N.Φ z).im * (N.Φ w).im := by
  have hc : ContinuousOn (fun u ↦ (N.Φ u).im) Ω := fun u hu ↦
    (continuous_im.continuousAt.comp
      (N.differentiableAt_Φ_of_im_pos (h.subset hu).1).continuousAt).continuousWithinAt
  have hno : ∀ u ∈ Ω, (N.Φ u).im ≠ 0 := fun u hu ↦ (h.subset hu).2
  have key : ∀ a ∈ Ω, ∀ b ∈ Ω, (N.Φ a).im < 0 → 0 < (N.Φ b).im → False := fun a ha b hb h1 h2 ↦ by
    obtain ⟨u, hu, hu0⟩ := h.isPreconnected.intermediate_value ha hb hc ⟨h1.le, h2.le⟩
    exact hno u hu hu0
  rcases (hno z hz).lt_or_gt with hz' | hz' <;> rcases (hno w hw).lt_or_gt with hw' | hw'
  · exact mul_pos_of_neg_of_neg hz' hw'
  · exact (key z hz w hw hz' hw').elim
  · exact (key w hw z hz hw' hz').elim
  · exact mul_pos hz' hw'

end NetData

/-! ## The sectors at `0` -/

/-- The `M` sectors of `free` near `0`, numbered from the positive real axis, as tubes over `(0, ρ₀)`. -/
structure InnerSectors (N : NetData) where
  ρ₀ : ℝ
  ρ₀_pos : 0 < ρ₀
  lo : Fin N.M → ℝ → ℝ
  hi : Fin N.M → ℝ → ℝ
  ok : ∀ i, TubeOK (Ioo 0 ρ₀) (lo i) (hi i)
  /-- No zero and no pole of `Φ` near `0`. -/
  regular : ∀ z : ℂ, ‖z‖ ≤ ρ₀ → aeval z N.A ≠ 0 ∧ aeval z N.B ≠ 0
  ordered : ∀ i j, i < j → ∀ r ∈ Ioo 0 ρ₀, hi i r ≤ lo j r
  free : ∀ i, tube (Ioo 0 ρ₀) (lo i) (hi i) ⊆ N.free
  cover : ∀ z ∈ N.free, ‖z‖ < ρ₀ → ∃ i, z ∈ tube (Ioo 0 ρ₀) (lo i) (hi i)
  /-- `Im Φ` alternates in sign from one sector to the next. -/
  alternate : ∀ i j : Fin N.M, j.val = i.val + 1 → ∀ z ∈ tube (Ioo 0 ρ₀) (lo i) (hi i),
    ∀ w ∈ tube (Ioo 0 ρ₀) (lo j) (hi j), (N.Φ z).im * (N.Φ w).im < 0

namespace InnerSectors

variable {N : NetData} (S : InnerSectors N)

/-- The `i`-th sector. -/
def set (i : Fin N.M) : Set ℂ := tube (Ioo 0 S.ρ₀) (S.lo i) (S.hi i)

/-- The angle of the middle of sector `i` at radius `r`. -/
noncomputable def mid (i : Fin N.M) (r : ℝ) : ℝ := (S.lo i r + S.hi i r) / 2

/-- The point in the middle of sector `i` at radius `r`. -/
noncomputable def point (i : Fin N.M) (r : ℝ) : ℂ := polar r (S.mid i r)

/-- The region containing sector `i`. -/
noncomputable def region (i : Fin N.M) : Set ℂ := connectedComponentIn N.free (S.point i (S.ρ₀ / 2))

end InnerSectors

/-! ## The ends at `∞` -/

/-- An end system for `N`, properties (E1)-(E5) of section 2. `R₀` exceeds all zeros and poles. -/
structure EndSystem (N : NetData) where
  R₀ : ℝ
  R₂ : ℝ
  R₀_pos : 0 < R₀
  R₀_le : R₀ ≤ R₂
  bound : ∀ z : ℂ, aeval z N.A = 0 ∨ aeval z N.B = 0 → ‖z‖ < R₀
  ι : Type
  [finite : Finite ι]
  lo : ι → ℝ → ℝ
  hi : ι → ℝ → ℝ
  index : ι → ℕ
  /-- (E1) -/
  ok : ∀ σ, TubeOK (Ioi R₂) (lo σ) (hi σ)
  disjoint : Pairwise fun σ τ ↦ Disjoint (tube (Ioi R₂) (lo σ) (hi σ)) (tube (Ioi R₂) (lo τ) (hi τ))
  free : ∀ σ, tube (Ioi R₂) (lo σ) (hi σ) ⊆ N.free
  /-- (E2) -/
  cover : ∀ Ω, N.IsRegion Ω → (∃ z ∈ Ω, ‖z‖ ≤ R₀) → ∀ z ∈ Ω, R₂ < ‖z‖ → ∃ σ, z ∈ tube (Ioi R₂) (lo σ) (hi σ)
  index_le : ∀ σ, index σ ≤ N.d
  /-- (E3), (E5): zero type -/
  tendsto_zero : ∀ σ, (N.d = 0 ∨ 0 < N.Q.leadingCoeff * (-1) ^ index σ) →
    Tendsto N.Φ (Bornology.cobounded ℂ ⊓ 𝓟 (tube (Ioi R₂) (lo σ) (hi σ))) (𝓝 0)
  /-- (E3), (E5): pole type -/
  tendsto_top : ∀ σ, ¬(N.d = 0 ∨ 0 < N.Q.leadingCoeff * (-1) ^ index σ) →
    Tendsto (fun z ↦ ‖N.Φ z‖) (Bornology.cobounded ℂ ⊓ 𝓟 (tube (Ioi R₂) (lo σ) (hi σ))) atTop
  /-- (E4) -/
  index_mono : ∀ σ τ, (∀ r ∈ Ioi R₂, hi σ r ≤ lo τ r) → index σ ≤ index τ

namespace EndSystem

attribute [instance] EndSystem.finite

variable {N : NetData} (E : EndSystem N)

/-- The end `σ`. -/
def set (σ : E.ι) : Set ℂ := tube (Ioi E.R₂) (E.lo σ) (E.hi σ)

/-- Ends on which `Φ → 0`; on the others `Φ → ∞`. -/
def ZeroType (σ : E.ι) : Prop := N.d = 0 ∨ 0 < N.Q.leadingCoeff * (-1) ^ E.index σ

end EndSystem

end Hayman274.Net
