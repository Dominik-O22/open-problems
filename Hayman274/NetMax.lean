module

public import Hayman274.NetTube

@[expose] public section

/-!
# The maximum principle on regions (net proof, Lemmas 2 and 5)

Lemma 5 contains what Lemma 8 uses of Lemma 2, so Lemma 2 has no statement of its own.

Apply the maximum modulus principle to `exp (∓ i Φ)` (or with `1 / Φ`) on `Ω ∩ ball 0 R`. Its frontier lies in the real
axis, in the net, or on the circle, where `Φ` is small by (E2) and (E3).
-/

namespace Hayman274.Net

open Complex Set Filter Topology Polynomial
open scoped ComplexConjugate

variable {N : NetData} {Ω : Set ℂ}

/-- `Φ` is real at the boundary points of a region. -/
lemma NetData.IsRegion.im_Φ_eq_zero (hΩ : N.IsRegion Ω) {w : ℂ} (hw : w ∈ closure Ω) (hwΩ : w ∉ Ω) :
    (N.Φ w).im = 0 := by
  have him : 0 ≤ w.im :=
    closure_minimal (fun z hz ↦ (hΩ.subset hz).1.le) (isClosed_le continuous_const continuous_im) hw
  rcases him.eq_or_lt with h | h
  · have : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
    rw [this]
    exact N.Φ_ofReal_im _
  by_contra hne
  have hfree : w ∈ N.free := ⟨h, hne⟩
  obtain ⟨u, hu, huΩ⟩ := mem_closure_iff.1 hw _ N.isOpen_free.connectedComponentIn (mem_connectedComponentIn hfree)
  have : connectedComponentIn N.free w = Ω :=
    NetData.IsRegion.eq_of_inter ⟨w, hfree, rfl⟩ hΩ ⟨u, hu, huΩ⟩
  exact hwΩ (this ▸ mem_connectedComponentIn hfree)

/-- The common part of Lemmas 2 and 5: a function holomorphic on a region, continuous up to its boundary, real there
and tending to `0` at `∞` cannot have an imaginary part of one strict sign inside. -/
lemma false_of_maximum_principle (hΩ : N.IsRegion Ω) {f : ℂ → ℂ} {c : ℝ}
    (hf : ∀ z ∈ Ω, DifferentiableAt ℂ f z) (hfc : ∀ z ∈ closure Ω, ContinuousAt f z)
    (hpos : ∀ z ∈ Ω, 0 < c * (f z).im) (hbd : ∀ z ∈ closure Ω, z ∉ Ω → (f z).im = 0)
    (hinf : ∀ ε > 0, ∀ᶠ z in Bornology.cobounded ℂ, z ∈ Ω → ‖f z‖ < ε) : False := by
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  have hc : c ≠ 0 := fun h ↦ by simpa [h] using hpos z₀ hz₀
  set ε := c * (f z₀).im / (2 * |c|) with hε
  have hε0 : 0 < ε := div_pos (hpos z₀ hz₀) (mul_pos two_pos (abs_pos.2 hc))
  obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (hinf ε hε0)
  set R := max r ‖z₀‖ + 1 with hR
  set U := Ω ∩ Metric.ball 0 R with hU
  set g : ℂ → ℂ := fun z ↦ exp (-I * c * f z) with hg
  have hnorm (z : ℂ) : ‖g z‖ = Real.exp (c * (f z).im) := by
    rw [hg]
    dsimp only
    rw [norm_exp]
    simp
  have hsub : closure U ⊆ closure Ω := closure_mono inter_subset_left
  have hd : DiffContOnCl ℂ g U := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact (((hf z hz.1).const_mul _).cexp).differentiableWithinAt
    · exact ((continuousAt_const.mul (hfc z (hsub hz))).cexp).continuousWithinAt
  have hfr : ∀ w ∈ frontier U, ‖g w‖ ≤ Real.exp (|c| * ε) := by
    intro w hw
    have hUo : IsOpen U := hΩ.isOpen.inter Metric.isOpen_ball
    rw [hUo.frontier_eq] at hw
    have hwΩ := hsub hw.1
    have hwR : ‖w‖ ≤ R := by
      have := closure_mono (inter_subset_right (s := Ω)) hw.1
      exact mem_closedBall_zero_iff.1 (Metric.closure_ball_subset_closedBall this)
    rw [hnorm, Real.exp_le_exp]
    rcases hwR.lt_or_eq with hlt | heq
    · rw [hbd w hwΩ fun h ↦ hw.2 ⟨h, mem_ball_zero_iff.2 hlt⟩, mul_zero]
      positivity
    · -- On the circle `f` is small.
      have hwr : r < ‖w‖ := by
        rw [heq, hR]
        exact (le_max_left _ _).trans_lt (lt_add_one _)
      have hsmall : ‖f w‖ ≤ ε := by
        have ho : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hmem : w ∈ closure (Ω ∩ {z : ℂ | r < ‖z‖}) := by
          rw [inter_comm]
          exact ho.inter_closure ⟨hwr, hwΩ⟩
        refine le_on_closure (s := Ω ∩ {z : ℂ | r < ‖z‖}) (f := fun z ↦ ‖f z‖) (g := fun _ ↦ ε)
          (fun z (hz : z ∈ Ω ∧ r < ‖z‖) ↦ (hr hz.2.le hz.1).le)
          (fun z hz ↦ ?_) continuousOn_const hmem
        exact (hfc z (closure_mono inter_subset_left hz)).norm.continuousWithinAt
      calc c * (f w).im ≤ |c * (f w).im| := le_abs_self _
        _ = |c| * |(f w).im| := abs_mul _ _
        _ ≤ |c| * ε := by gcongr; exact (abs_im_le_norm _).trans hsmall
  have hz₀U : z₀ ∈ U := ⟨hz₀, mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball.subset inter_subset_right) hd hfr
    (subset_closure hz₀U)
  rw [hnorm, Real.exp_le_exp, hε] at h
  have : |c| * (c * (f z₀).im / (2 * |c|)) = c * (f z₀).im / 2 := by
    field_simp
  linarith [hpos z₀ hz₀]

/-- If `f → 0` on every end contained in a region that meets `{‖z‖ ≤ R₀}`, then `f → 0` on the region. -/
lemma eventually_norm_lt_of_ends (E : EndSystem N) (hΩ : N.IsRegion Ω) (hmeet : ∃ z ∈ Ω, ‖z‖ ≤ E.R₀) {f : ℂ → ℂ}
    (h : ∀ σ, E.set σ ⊆ Ω → Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 (E.set σ)) (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ z in Bornology.cobounded ℂ, z ∈ Ω → ‖f z‖ < ε := by
  intro ε hε
  have hends : ∀ᶠ z in Bornology.cobounded ℂ, ∀ σ, E.set σ ⊆ Ω → z ∈ E.set σ → ‖f z‖ < ε := by
    refine eventually_all.2 fun σ ↦ ?_
    by_cases hσ : E.set σ ⊆ Ω
    · have := (tendsto_zero_iff_norm_tendsto_zero.1 (h σ hσ)).eventually_lt_const hε
      rw [eventually_inf_principal] at this
      exact this.mono fun z hz _ ↦ hz
    · exact .of_forall fun z h' ↦ (hσ h').elim
  filter_upwards [hends, eventually_cobounded_le_norm (E.R₂ + 1)] with z hz hzR hzΩ
  obtain ⟨σ, hσ⟩ := E.cover Ω hΩ hmeet z hzΩ (by linarith)
  have hpre : IsPreconnected (E.set σ) :=
    isPreconnected_tube (E.ok σ) isPreconnected_Ioi (Ioi_subset_Ioi (E.R₀_pos.le.trans E.R₀_le))
  exact hz σ (hΩ.subset_of_inter hpre (E.free σ) ⟨z, hσ, hzΩ⟩) hσ

/-- **Lemma 5(a)**: a region meeting `{‖z‖ ≤ R₀}` without a pole on its boundary contains an end of pole type. -/
lemma exists_poleType_end (E : EndSystem N) (hΩ : N.IsRegion Ω) (hmeet : ∃ z ∈ Ω, ‖z‖ ≤ E.R₀)
    (hnp : ∀ p ∈ closure Ω, aeval p N.B ≠ 0) : ∃ σ, ¬E.ZeroType σ ∧ E.set σ ⊆ Ω := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  refine false_of_maximum_principle hΩ (f := N.Φ) (c := (N.Φ z₀).im)
    (fun z hz ↦ N.differentiableAt_Φ (hnp z (subset_closure hz))) (fun z hz ↦ N.continuousAt_Φ (hnp z hz))
    (fun z hz ↦ hΩ.im_mul_im_pos hz₀ hz) (fun z hz h ↦ hΩ.im_Φ_eq_zero hz h)
    (eventually_norm_lt_of_ends E hΩ hmeet fun σ hσ ↦ E.tendsto_zero σ ?_)
  by_contra h
  exact hcon σ h hσ

/-- **Lemma 5(b)**: a region meeting `{‖z‖ ≤ R₀}` without a zero on its boundary contains an end of zero type. -/
lemma exists_zeroType_end (E : EndSystem N) (hΩ : N.IsRegion Ω) (hmeet : ∃ z ∈ Ω, ‖z‖ ≤ E.R₀)
    (hnz : ∀ z ∈ closure Ω, aeval z N.A ≠ 0) : ∃ σ, E.ZeroType σ ∧ E.set σ ⊆ Ω := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  -- The same argument for `1 / Φ`, which is also right at the poles.
  have hinv : (fun z ↦ (N.Φ z)⁻¹) = fun z ↦ aeval z N.B / (aeval z N.A * exp (-aeval z N.Q)) :=
    funext fun z ↦ inv_div _ _
  have hden (z : ℂ) (hz : z ∈ closure Ω) : aeval z N.A * exp (-aeval z N.Q) ≠ 0 :=
    mul_ne_zero (hnz z hz) (exp_ne_zero _)
  have hdiff (z : ℂ) (hz : z ∈ closure Ω) : DifferentiableAt ℂ (fun z ↦ (N.Φ z)⁻¹) z := by
    rw [hinv]
    exact (N.B.differentiable_aeval _).div
      ((N.A.differentiable_aeval _).mul (N.Q.differentiable_aeval _).neg.cexp) (hden z hz)
  have him (z : ℂ) : ((N.Φ z)⁻¹).im = -(N.Φ z).im / normSq (N.Φ z) := inv_im _
  refine false_of_maximum_principle hΩ (f := fun z ↦ (N.Φ z)⁻¹) (c := -(N.Φ z₀).im)
    (fun z hz ↦ hdiff z (subset_closure hz)) (fun z hz ↦ (hdiff z hz).continuousAt) (fun z hz ↦ ?_)
    (fun z hz h ↦ by rw [him, hΩ.im_Φ_eq_zero hz h, neg_zero, zero_div])
    (eventually_norm_lt_of_ends E hΩ hmeet fun σ hσ ↦ ?_)
  · have h1 := hΩ.im_mul_im_pos hz₀ hz
    have h2 : 0 < normSq (N.Φ z) := normSq_pos.2 fun e ↦ (hΩ.subset hz).2 (by rw [e, zero_im])
    rw [him, neg_div, neg_mul_neg, ← mul_div_assoc]
    exact div_pos h1 h2
  · have htop := E.tendsto_top σ fun h ↦ hcon σ h hσ
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_inv]
    exact htop.inv_tendsto_atTop

end Hayman274.Net
