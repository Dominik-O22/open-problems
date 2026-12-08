module

public import Mathlib

@[expose] public section

/-!
# Crossing lemma (net proof, Lemma 6)

Two paths in the closed unit disc whose end points `e^{iα}, e^{iγ}` and `e^{iβ}, e^{iε}` interlace on the circle meet
(`crossing_disc`). The form used by the net proof is for the closed half annulus `halfAnnulus ρ R`
(`crossing_halfAnnulus`), with boundary points described by `OnBoundary`.

Proof. No Brouwer or Jordan theorem is needed. If `F s t = γ₁ s - γ₂ t` never vanishes then it has a continuous
logarithm on the simply connected parameter plane. Along each side of the parameter square one of the two points is a
fixed point `a` of the circle, so `F / a` or `-F / a` lies in the slit plane and the imaginary part of the logarithm
changes by a difference of principal arguments. The four changes add up to `-2π`, not `0`.

Mathlib has no Brouwer fixed point theorem. Proved versions of Maehara's lemma (left to right against bottom to top)
exist elsewhere, but the net proof needs four arbitrary interlaced boundary points.
-/

namespace Hayman274.Net

open Complex Set
open scoped Real

/-- The principal argument of `1 - e^{iu}` for `0 < u < 2π`. -/
lemma arg_one_sub_exp {u : ℝ} (h0 : 0 < u) (h1 : u < 2 * π) : arg (1 - exp (u * I)) = (u - π) / 2 := by
  have hs : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h : 1 - exp (u * I) =
      ((2 * Real.sin (u / 2) : ℝ) : ℂ) * (cos ((u - π) / 2 : ℝ) + sin ((u - π) / 2 : ℝ) * I) := by
    have hc : Real.cos ((u - π) / 2) = Real.sin (u / 2) := by
      rw [← Real.cos_pi_div_two_sub (u / 2), ← Real.cos_neg]; ring_nf
    have hs' : Real.sin ((u - π) / 2) = -Real.cos (u / 2) := by
      rw [← Real.sin_pi_div_two_sub (u / 2), ← Real.sin_neg]; ring_nf
    have hcu : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at this
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hsu : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [← ofReal_cos, ← ofReal_sin, hc, hs', exp_mul_I, ← ofReal_cos, ← ofReal_sin, hcu, hsu]
    push_cast
    ring
  rw [h, arg_mul_cos_add_sin_mul_I (by positivity)]
  constructor <;> linarith [Real.pi_pos]

/-- A point of the closed unit disc other than `1`, subtracted from `1`, lies in the slit plane. -/
lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ 1) : 1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hre : z.re ≤ 1 := (re_le_norm z).trans hz
  rcases hre.lt_or_eq with hlt | heq
  · left; simpa using hlt
  · right
    intro him
    have : z.im = 0 := by simpa using him
    exact h (Complex.ext heq this)

/-- Along a path on which `exp ∘ G = k • (1 - w)` with `w` in the unit disc, the imaginary part of `G` changes by the
change of the principal argument of `1 - w`. -/
lemma im_sub_im_eq_arg_sub_arg {G w : ℝ → ℂ} {k : ℂ} (hk : k ≠ 0) (hG : Continuous G) (hw : Continuous w)
    (hw1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, exp (G t) = k * (1 - w t))
    (hne : ∀ t, exp (G t) ≠ 0) :
    (G 1).im - (G 0).im = arg (1 - w 1) - arg (1 - w 0) := by
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 - w t ∈ slitPlane := fun t ht ↦
    one_sub_mem_slitPlane (hw1 t ht) fun h1 ↦ hne t (by rw [h t ht, h1, sub_self, mul_zero])
  set D : ℝ → ℂ := fun t ↦ G t - log (1 - w t) - log k with hD
  have hDc : ContinuousOn D (Icc 0 1) :=
    (hG.continuousOn.sub ((continuous_const.sub hw).continuousOn.clog hslit)).sub continuousOn_const
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, exp (D t) = 1 := fun t ht ↦ by
    have h1 := slitPlane_ne_zero (hslit t ht)
    rw [hD]
    dsimp only
    rw [exp_sub, exp_sub, exp_log h1, exp_log hk, h t ht]
    field_simp
  -- `D` takes values in the discrete set `2πiℤ`, so it is constant.
  have hconst : D 1 = D 0 := by
    have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (D t).im = n * (2 * π) := fun t ht ↦ by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hexp t ht)
      exact ⟨n, by rw [hn]; simp⟩
    have hre : ∀ t ∈ Icc (0 : ℝ) 1, (D t).re = 0 := fun t ht ↦ by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hexp t ht)
      rw [hn]; simp
    have hcos : ∀ t ∈ Icc (0 : ℝ) 1, (D t).im = (D 0).im := by
      intro t ht
      by_contra hne'
      have hpi := Real.pi_pos
      obtain ⟨n, hn⟩ := hint t ht
      obtain ⟨m, hm⟩ := hint 0 (left_mem_Icc.2 zero_le_one)
      have hnm : n ≠ m := fun e ↦ hne' (by rw [hn, hm, e])
      have hcont : ContinuousOn (fun s ↦ (D s).im) (Icc 0 t) :=
        continuous_im.comp_continuousOn (hDc.mono (Icc_subset_Icc_right ht.2))
      -- A value strictly between two consecutive multiples of `2π` would be taken.
      have hmid : ∃ s ∈ Icc (0 : ℝ) t, (D s).im = (D 0).im + (if m < n then π else -π) := by
        split_ifs with hlt
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          exact intermediate_value_Icc ht.1 hcont ⟨by linarith, by rw [hm, hn]; nlinarith⟩
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast lt_of_le_of_ne (not_lt.1 hlt) hnm
          exact intermediate_value_Icc' ht.1 hcont ⟨by rw [hm, hn]; nlinarith, by linarith⟩
      obtain ⟨s, hs, hsv⟩ := hmid
      obtain ⟨l, hl⟩ := hint s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hl, hm] at hsv
      have h2 : (2 * (l - m) : ℝ) = if m < n then 1 else -1 := by
        refine mul_right_cancel₀ hpi.ne' ?_
        split_ifs at hsv ⊢ <;> linarith
      split_ifs at h2 <;> norm_cast at h2 <;> omega
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact Complex.ext (by rw [hre 1 h1, hre 0 h0]) (hcos 1 h1)
  have := congrArg Complex.im hconst
  simp only [hD, sub_im, log_im] at this
  linarith

/-- **Crossing lemma in the disc**: paths in the closed unit disc from `e^{iα}` to `e^{iγ}` and from `e^{iβ}` to
`e^{iε}`, with `α < β < γ < ε < α + 2π`, meet. -/
theorem crossing_disc {α β γ ε : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < ε) (h4 : ε < α + 2 * π)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 1) (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ 1)
    (hf0 : f 0 = exp (α * I)) (hfe : f 1 = exp (γ * I))
    (hg0 : g 0 = exp (β * I)) (hge : g 1 = exp (ε * I)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, f s = g t := by
  by_contra hcon
  push Not at hcon
  set c : ℝ → ℝ := fun t ↦ projIcc (0 : ℝ) 1 zero_le_one t with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hc0 : c 0 = 0 := by simp [hc]
  have hc1 : c 1 = 1 := by simp [hc]
  set F : ℝ × ℝ → ℂ := fun p ↦ f (c p.1) - g (c p.2) with hF
  have hF0 (p) : F p ≠ 0 := sub_ne_zero.2 (hcon _ (hcm _) _ (hcm _))
  have hFc : Continuous F := (hf.comp (hcc.comp continuous_fst)).sub (hg.comp (hcc.comp continuous_snd))
  obtain ⟨G, hGc, hG⟩ := exists_continuousOn_eqOn_exp_comp (U := (univ : Set (ℝ × ℝ)))
    ((Homeomorph.Set.univ (ℝ × ℝ)).toHomotopyEquiv.simplyConnectedSpace)
    isOpen_univ hFc.continuousOn (by rintro ⟨p, -, hp⟩; exact hF0 p hp)
  rw [continuousOn_univ] at hGc
  have hG' (p) : exp (G p) = F p := hG (mem_univ p)
  have hGne (p) : exp (G p) ≠ 0 := exp_ne_zero _
  have hu (a : ℝ) : exp (a * I) ≠ 0 := exp_ne_zero _
  have hn (a : ℝ) : ‖exp (a * I)‖ = 1 := norm_exp_ofReal_mul_I a
  -- One side of the parameter square: `exp ∘ H = ±(a - h)` with `a = e^{iθ}` and `h` a path in the disc.
  have side (θ : ℝ) (k : ℂ) (hk : k ≠ 0) (H : ℝ → ℂ) (hH : Continuous H) (h : ℝ → ℂ) (hh : Continuous h)
      (hh1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ 1)
      (he : ∀ t, exp (H t) = k * (1 - h (c t) / exp (θ * I))) :
      (H 1).im - (H 0).im = arg (1 - h 1 / exp (θ * I)) - arg (1 - h 0 / exp (θ * I)) := by
    have := im_sub_im_eq_arg_sub_arg (G := H) (w := fun t ↦ h (c t) / exp (θ * I)) hk hH
      ((hh.comp hcc).div_const _) (fun t _ ↦ by rw [norm_div, hn, div_one]; exact hh1 _ (hcm t))
      (fun t _ ↦ he t) (fun t ↦ exp_ne_zero _)
    simpa only [hc0, hc1] using this
  -- Bottom `t = 0`, right `s = 1`, top `t = 1`, left `s = 0`.
  have hb := side β (-exp (β * I)) (neg_ne_zero.2 (hu β)) (fun s ↦ G (s, 0)) (by fun_prop) f hf hf1 fun s ↦ by
    rw [hG']; simp only [hF, hc0, hg0]; field_simp; ring
  have hr := side γ (exp (γ * I)) (hu γ) (fun t ↦ G (1, t)) (by fun_prop) g hg hg1 fun t ↦ by
    rw [hG']; simp only [hF, hc1, hfe]; field_simp
  have ht := side ε (-exp (ε * I)) (neg_ne_zero.2 (hu ε)) (fun s ↦ G (s, 1)) (by fun_prop) f hf hf1 fun s ↦ by
    rw [hG']; simp only [hF, hc1, hge]; field_simp; ring
  have hl := side α (exp (α * I)) (hu α) (fun t ↦ G (0, t)) (by fun_prop) g hg hg1 fun t ↦ by
    rw [hG']; simp only [hF, hc0, hf0]; field_simp
  -- The eight corner values.
  have hq (a b : ℝ) : exp (a * I) / exp (b * I) = exp (((a - b : ℝ) : ℂ) * I) := by
    rw [← exp_sub]; push_cast; ring_nf
  have harg (a b : ℝ) (h0 : a < b) (h1 : b < a + 2 * π) :
      arg (1 - exp (b * I) / exp (a * I)) = (b - a - π) / 2 := by
    rw [hq, arg_one_sub_exp (by linarith) (by linarith)]
  have harg' (a b : ℝ) (h0 : a < b) (h1 : b < a + 2 * π) :
      arg (1 - exp (a * I) / exp (b * I)) = -((b - a - π) / 2) := by
    have hconj : 1 - exp (a * I) / exp (b * I) = (starRingEnd ℂ) (1 - exp (((b - a : ℝ) : ℂ) * I)) := by
      rw [hq, map_sub, map_one, ← exp_conj, map_mul, conj_ofReal, conj_I]
      push_cast; ring_nf
    have hval := arg_one_sub_exp (u := b - a) (by linarith) (by linarith)
    rw [hconj, arg_conj, hval, ite_eq_right]
    intro h; linarith [Real.pi_pos]
  have hper : exp (α * I) = exp (((α + 2 * π : ℝ) : ℂ) * I) := by
    rw [show (((α + 2 * π : ℝ) : ℂ) * I) = α * I + 2 * π * I by push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
  rw [hf0, hfe, harg' α β h1 (by linarith), harg β γ h2 (by linarith)] at hb
  rw [hg0, hge, harg' β γ h2 (by linarith), harg γ ε h3 (by linarith)] at hr
  have e1 : arg (1 - exp (γ * I) / exp (ε * I)) = -((ε - γ - π) / 2) := harg' γ ε h3 (by linarith)
  have e2 : arg (1 - exp (α * I) / exp (ε * I)) = (α + 2 * π - ε - π) / 2 := by
    rw [hper]; exact harg ε (α + 2 * π) h4 (by linarith)
  have e3 : arg (1 - exp (β * I) / exp (α * I)) = (β - α - π) / 2 := harg α β h1 (by linarith)
  have e4 : arg (1 - exp (ε * I) / exp (α * I)) = -((α + 2 * π - ε - π) / 2) := by
    rw [hper]; exact harg' ε (α + 2 * π) h4 (by linarith)
  rw [hf0, hfe, e1, e2] at ht
  rw [hg0, hge, e3, e4] at hl
  linarith [Real.pi_pos]

/-! ## The square -/

/-- The point `i^k (1 + s i)` of the boundary of the square `[-1, 1]²`. Going counterclockwise, the parameter
`2k + s` increases. -/
def squarePt (k : ℕ) (s : ℝ) : ℂ := I ^ k * (1 + s * I)

lemma squarePt_zero (s : ℝ) : squarePt 0 s = ⟨1, s⟩ := by apply Complex.ext <;> simp [squarePt]

lemma squarePt_one (s : ℝ) : squarePt 1 s = ⟨-s, 1⟩ := by apply Complex.ext <;> simp [squarePt]

lemma squarePt_two (s : ℝ) : squarePt 2 s = ⟨-1, -s⟩ := by apply Complex.ext <;> simp [squarePt, I_sq]

lemma squarePt_three (s : ℝ) : squarePt 3 s = ⟨s, -1⟩ := by
  have h : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  apply Complex.ext <;> simp [squarePt, h]

/-- The angle of `squarePt k s`. -/
noncomputable def squareAngle (k : ℕ) (s : ℝ) : ℝ := k * (π / 2) + Real.arctan s

/-- The sup norm, whose unit ball is the square. -/
def supNorm (z : ℂ) : ℝ := max |z.re| |z.im|

/-- The radial map taking the square onto the disc. -/
noncomputable def toDisc (z : ℂ) : ℂ := (supNorm z / ‖z‖ : ℝ) * z

lemma supNorm_nonneg (z : ℂ) : 0 ≤ supNorm z := le_max_of_le_left (abs_nonneg _)

lemma supNorm_eq_zero {z : ℂ} : supNorm z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, supNorm]⟩
  have h1 : |z.re| ≤ 0 := h ▸ le_max_left _ _
  have h2 : |z.im| ≤ 0 := h ▸ le_max_right _ _
  exact Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)

lemma supNorm_ofReal_mul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : supNorm (a * z) = a * supNorm z := by
  simp only [supNorm, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg ha]
  rw [mul_max_of_nonneg _ _ ha]

lemma norm_toDisc (z : ℂ) : ‖toDisc z‖ = supNorm z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [toDisc, supNorm]
  rw [toDisc, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (supNorm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

lemma continuous_toDisc : Continuous toDisc := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hs : Continuous supNorm := by unfold supNorm; fun_prop
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, show toDisc 0 = 0 by simp [toDisc], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_toDisc]
    have h0 : supNorm 0 = 0 := supNorm_eq_zero.2 rfl
    exact h0 ▸ hs.tendsto 0
  · exact (continuous_ofReal.continuousAt.comp
      (hs.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz))).mul continuousAt_id

lemma toDisc_injective : Function.Injective toDisc := by
  intro z w h
  have hsup : supNorm z = supNorm w := by rw [← norm_toDisc, ← norm_toDisc, h]
  rcases eq_or_ne z 0 with rfl | hz
  · exact (supNorm_eq_zero.1 (by rw [← hsup, supNorm_eq_zero])).symm
  have hw : w ≠ 0 := fun e ↦ hz (supNorm_eq_zero.1 (by rw [hsup, e, supNorm_eq_zero]))
  have hs : supNorm z ≠ 0 := fun e ↦ hz (supNorm_eq_zero.1 e)
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  set a : ℝ := ‖w‖ / ‖z‖ with ha
  have hwz : w = a * z := by
    rw [toDisc, toDisc, ← hsup] at h
    have hs' : (supNorm z : ℂ) ≠ 0 := by exact_mod_cast hs
    have hnz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnz
    have hnw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hnw
    rw [ha]
    push_cast at h ⊢
    field_simp at h ⊢
    linear_combination -h
  have ha1 : a = 1 := by
    have := supNorm_ofReal_mul (a := a) (by positivity) z
    rw [← hwz, ← hsup] at this
    exact mul_right_cancel₀ hs (by rw [one_mul]; exact this.symm)
  rw [hwz, ha1, ofReal_one, one_mul]

lemma toDisc_squarePt (k : ℕ) {s : ℝ} (hs : |s| ≤ 1) : toDisc (squarePt k s) = exp (squareAngle k s * I) := by
  have hI : exp ((k * (π / 2) : ℝ) * I) = I ^ k := by
    rw [show (((k * (π / 2) : ℝ)) : ℂ) * I = k * (π / 2 * I) by push_cast; ring, exp_nat_mul, exp_pi_div_two_mul_I]
  have hsup : supNorm (squarePt k s) = 1 := by
    have h1 : supNorm (1 + s * I) = 1 := by simp [supNorm, hs]
    have hrot (z : ℂ) : supNorm (I * z) = supNorm z := by simp [supNorm, max_comm]
    rw [squarePt]
    induction k with
    | zero => simpa using h1
    | succ n ih =>
      have hIn : exp ((n * (π / 2) : ℝ) * I) = I ^ n := by
        rw [show (((n * (π / 2) : ℝ)) : ℂ) * I = n * (π / 2 * I) by push_cast; ring, exp_nat_mul,
          exp_pi_div_two_mul_I]
      rw [pow_succ', mul_assoc, hrot]
      exact ih hIn
  have hnorm : ‖squarePt k s‖ = Real.sqrt (1 + s ^ 2) := by
    rw [squarePt, norm_mul, norm_pow, norm_I, one_pow, one_mul, Complex.norm_def, normSq_apply]
    simp [sq]
  have harc : exp (Real.arctan s * I) = ((1 / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * (1 + s * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast; ring
  rw [toDisc, hsup, hnorm, squareAngle, ofReal_add, add_mul, exp_add, hI, harc, squarePt]
  ring

lemma squareAngle_lt {k l : ℕ} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h : 2 * (k : ℝ) + s < 2 * l + t) :
    squareAngle k s < squareAngle l t := by
  rw [abs_le] at hs ht
  have hmono := Real.arctan_strictMono
  have h4 : Real.arctan 1 = π / 4 := Real.arctan_one
  have h4' : Real.arctan (-1) = -(π / 4) := by rw [Real.arctan_neg, h4]
  have hpi := Real.pi_pos
  unfold squareAngle
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    have hs1 : Real.arctan s ≤ π / 4 := h4 ▸ hmono.monotone hs.2
    have ht1 : -(π / 4) ≤ Real.arctan t := h4' ▸ hmono.monotone ht.1
    rcases hkl'.lt_or_eq with hlt | heq
    · have : (k : ℝ) + 2 ≤ l := by exact_mod_cast (show k + 2 ≤ l by exact_mod_cast hlt)
      nlinarith
    · -- Adjacent sides: equality would force the common corner.
      rcases hs.2.lt_or_eq with h1 | h1
      · have : Real.arctan s < π / 4 := h4 ▸ hmono h1
        nlinarith
      · have : -1 < t := by linarith
        have : -(π / 4) < Real.arctan t := h4' ▸ hmono this
        nlinarith
  · linarith [hmono (show s < t by linarith)]
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hkl
    linarith

/-! ## The half annulus -/

/-- The closed half annulus in the upper half plane. -/
def halfAnnulus (ρ R : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- The half annulus as the square: the angle runs right to left, the radius bottom to top. -/
noncomputable def toSquare (ρ R : ℝ) (z : ℂ) : ℂ :=
  ⟨1 - 2 * Real.arccos (z.re / ‖z‖) / π, 2 * (‖z‖ - ρ) / (R - ρ) - 1⟩

/-- `z` is the boundary point of `halfAnnulus ρ R` with boundary parameter `2k + s`. Counterclockwise: `k = 0` is the
positive real segment, `k = 1` the outer arc, `k = 2` the negative real segment, `k = 3` the inner arc. -/
structure OnBoundary (ρ R : ℝ) (z : ℂ) (k : ℕ) (s : ℝ) : Prop where
  abs_le : |s| ≤ 1
  eq : toSquare ρ R z = squarePt k s

section Boundary

variable {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
include hρ hρR

lemma onBoundary_pos {r : ℝ} (h1 : ρ ≤ r) (h2 : r ≤ R) : OnBoundary ρ R r 0 (2 * (r - ρ) / (R - ρ) - 1) := by
  have hr : 0 < r := hρ.trans_le h1
  have hd : 0 < R - ρ := sub_pos.2 hρR
  have h0 : 0 ≤ 2 * (r - ρ) / (R - ρ) := div_nonneg (by linarith) hd.le
  have h3 : 2 * (r - ρ) / (R - ρ) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [squarePt_zero]
  apply Complex.ext <;> simp [toSquare, abs_of_pos hr, hr.ne']

lemma onBoundary_neg {r : ℝ} (h1 : ρ ≤ r) (h2 : r ≤ R) :
    OnBoundary ρ R (-r : ℝ) 2 (1 - 2 * (r - ρ) / (R - ρ)) := by
  have hr : 0 < r := hρ.trans_le h1
  have hd : 0 < R - ρ := sub_pos.2 hρR
  have h0 : 0 ≤ 2 * (r - ρ) / (R - ρ) := div_nonneg (by linarith) hd.le
  have h3 : 2 * (r - ρ) / (R - ρ) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have harc : Real.arccos (-r / r) = π := by rw [neg_div, div_self hr.ne', Real.arccos_neg_one]
  have hpi := Real.pi_pos.ne'
  rw [squarePt_two]
  apply Complex.ext
  · simp only [toSquare, ofReal_re, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr, harc]
    field_simp; norm_num
  · simp only [toSquare, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr]; ring

omit hρR in
private lemma arccos_polar {r θ : ℝ} (hr : ρ ≤ r) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ‖(r : ℂ) * exp (θ * I)‖ = r ∧ Real.arccos (((r : ℂ) * exp (θ * I)).re / ‖(r : ℂ) * exp (θ * I)‖) = θ := by
  have hr0 : 0 < r := hρ.trans_le hr
  have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
    rw [norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr0.le]
  refine ⟨hn, ?_⟩
  rw [hn, re_ofReal_mul, exp_ofReal_mul_I_re, mul_div_cancel_left₀ _ hr0.ne', Real.arccos_cos h0 h1]

lemma onBoundary_outer {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    OnBoundary ρ R (R * exp (θ * I)) 1 (2 * θ / π - 1) := by
  have hpi := Real.pi_pos
  have hd : R - ρ ≠ 0 := (sub_pos.2 hρR).ne'
  have h2 : 0 ≤ 2 * θ / π := by positivity
  have h3 : 2 * θ / π ≤ 2 := by rw [div_le_iff₀ hpi]; linarith
  obtain ⟨hn, harc⟩ := arccos_polar hρ hρR.le h0 h1
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [squarePt_one]
  apply Complex.ext
  · simp only [toSquare, harc]; ring
  · simp only [toSquare, hn]; field_simp; ring

omit hρR in
lemma onBoundary_inner {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    OnBoundary ρ R (ρ * exp (θ * I)) 3 (1 - 2 * θ / π) := by
  have hpi := Real.pi_pos
  have h2 : 0 ≤ 2 * θ / π := by positivity
  have h3 : 2 * θ / π ≤ 2 := by rw [div_le_iff₀ hpi]; linarith
  obtain ⟨hn, harc⟩ := arccos_polar hρ le_rfl h0 h1
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [squarePt_three]
  apply Complex.ext
  · simp only [toSquare, harc]
  · simp only [toSquare, hn, sub_self, mul_zero, zero_div, zero_sub]

omit hρR in
lemma continuousOn_toSquare : ContinuousOn (toSquare ρ R) (halfAnnulus ρ R) := by
  have hne : ∀ z ∈ halfAnnulus ρ R, ‖z‖ ≠ 0 := fun z hz ↦ (hρ.trans_le hz.2.1).ne'
  have harc : ContinuousOn (fun z : ℂ ↦ Real.arccos (z.re / ‖z‖)) (halfAnnulus ρ R) :=
    Real.continuous_arccos.comp_continuousOn
      (continuous_re.continuousOn.div continuous_norm.continuousOn hne)
  have : ContinuousOn (fun z ↦ equivRealProdCLM.symm
      (1 - 2 * Real.arccos (z.re / ‖z‖) / π, 2 * (‖z‖ - ρ) / (R - ρ) - 1)) (halfAnnulus ρ R) :=
    equivRealProdCLM.symm.continuous.comp_continuousOn
      (((continuousOn_const.sub ((continuousOn_const.mul harc).div_const _))).prodMk (by fun_prop))
  exact this

lemma injOn_toSquare : InjOn (toSquare ρ R) (halfAnnulus ρ R) := by
  intro z hz w hw h
  have hpi := Real.pi_pos.ne'
  have hd : R - ρ ≠ 0 := (sub_pos.2 hρR).ne'
  have hr := congrArg Complex.im h
  have ha := congrArg Complex.re h
  simp only [toSquare] at hr ha
  have hn : ‖z‖ = ‖w‖ := by field_simp at hr; linarith
  have harc : Real.arccos (z.re / ‖z‖) = Real.arccos (w.re / ‖w‖) := by field_simp at ha; linarith
  have hn0 : 0 < ‖z‖ := hρ.trans_le hz.2.1
  have key (u : ℂ) : u.re / ‖u‖ ∈ Icc (-1 : ℝ) 1 := by
    have h := abs_re_le_norm u
    rw [abs_le] at h
    rcases (norm_nonneg u).lt_or_eq with h0 | h0
    · exact ⟨by rw [le_div_iff₀ h0]; linarith, by rw [div_le_one h0]; exact h.2⟩
    · rw [← h0, div_zero]; exact ⟨by norm_num, by norm_num⟩
  have hre : z.re = w.re := by
    have := Real.arccos_injOn (key z) (key w) harc
    rw [← hn] at this
    exact (div_left_inj₀ hn0.ne').1 this
  refine Complex.ext hre ?_
  have hsq : z.im ^ 2 = w.im ^ 2 := by
    have h1 := Complex.sq_norm z
    have h2 := Complex.sq_norm w
    rw [normSq_apply] at h1 h2
    rw [hn] at h1
    rw [hre] at h1
    nlinarith
  exact (sq_eq_sq₀ hz.1 hw.1).1 hsq

omit hρ hρR in
lemma supNorm_toSquare_le (hρR : ρ < R) {z : ℂ} (hz : z ∈ halfAnnulus ρ R) : supNorm (toSquare ρ R z) ≤ 1 := by
  have hpi := Real.pi_pos
  have hd : 0 < R - ρ := sub_pos.2 hρR
  have h1 : 0 ≤ 2 * Real.arccos (z.re / ‖z‖) / π := by
    have := Real.arccos_nonneg (z.re / ‖z‖); positivity
  have h2 : 2 * Real.arccos (z.re / ‖z‖) / π ≤ 2 := by
    rw [div_le_iff₀ hpi]; linarith [Real.arccos_le_pi (z.re / ‖z‖)]
  have h3 : 0 ≤ 2 * (‖z‖ - ρ) / (R - ρ) := div_nonneg (by linarith [hz.2.1]) hd.le
  have h4 : 2 * (‖z‖ - ρ) / (R - ρ) ≤ 2 := by rw [div_le_iff₀ hd]; linarith [hz.2.2]
  exact max_le (abs_le.2 ⟨by simp only [toSquare]; linarith, by simp only [toSquare]; linarith⟩)
    (abs_le.2 ⟨by simp only [toSquare]; linarith, by simp only [toSquare]; linarith⟩)

/-- **Crossing lemma in the half annulus**: if the boundary points `a, b, c, e` come in this counterclockwise order,
then a path-connected set joining `a` to `c` meets one joining `b` to `e`. -/
theorem crossing_halfAnnulus {a b c e : ℂ} {ka kb kc ke : ℕ} {sa sb sc se : ℝ}
    (ha : OnBoundary ρ R a ka sa) (hb : OnBoundary ρ R b kb sb)
    (hc : OnBoundary ρ R c kc sc) (he : OnBoundary ρ R e ke se)
    (hab : 2 * (ka : ℝ) + sa < 2 * kb + sb) (hbc : 2 * (kb : ℝ) + sb < 2 * kc + sc)
    (hce : 2 * (kc : ℝ) + sc < 2 * ke + se) (hea : 2 * (ke : ℝ) + se < 2 * ka + sa + 8)
    {U V : Set ℂ} (hU : U ⊆ halfAnnulus ρ R) (hV : V ⊆ halfAnnulus ρ R)
    (hac : JoinedIn U a c) (hbe : JoinedIn V b e) : (U ∩ V).Nonempty := by
  have hpi := Real.pi_pos
  -- The images of the two paths in the disc.
  have hpath {W : Set ℂ} (hW : W ⊆ halfAnnulus ρ R) {x y : ℂ} (h : JoinedIn W x y) :
      ∃ f : ℝ → ℂ, Continuous f ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 1) ∧ f 0 = toDisc (toSquare ρ R x) ∧
        f 1 = toDisc (toSquare ρ R y) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ W, f t = toDisc (toSquare ρ R w) := by
    set γ := h.somePath
    have hmem (t : ℝ) : γ.extend t ∈ W := by
      obtain ⟨u, hu⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
      exact hu ▸ h.somePath_mem u
    refine ⟨fun t ↦ toDisc (toSquare ρ R (γ.extend t)), ?_, fun t _ ↦ ?_, ?_, ?_, fun t _ ↦ ⟨_, hmem t, rfl⟩⟩
    · exact continuous_toDisc.comp
        ((continuousOn_toSquare hρ).comp_continuous γ.continuous_extend fun t ↦ hW (hmem t))
    · rw [norm_toDisc]; exact supNorm_toSquare_le hρR (hW (hmem t))
    · simp
    · simp
  obtain ⟨f, hf, hf1, hf0, hfe, hfm⟩ := hpath hU hac
  obtain ⟨g, hg, hg1, hg0, hge, hgm⟩ := hpath hV hbe
  have hang {z : ℂ} {k : ℕ} {s : ℝ} (h : OnBoundary ρ R z k s) :
      toDisc (toSquare ρ R z) = exp (squareAngle k s * I) := by rw [h.eq, toDisc_squarePt k h.abs_le]
  have h4 : squareAngle ke se < squareAngle ka sa + 2 * π := by
    have h := squareAngle_lt (k := ke) (l := ka + 4) he.abs_le ha.abs_le (by push_cast; linarith)
    have e : squareAngle (ka + 4) sa = squareAngle ka sa + 2 * π := by unfold squareAngle; push_cast; ring
    rwa [e] at h
  obtain ⟨s, hs, t, ht, hst⟩ := crossing_disc (squareAngle_lt ha.abs_le hb.abs_le hab)
    (squareAngle_lt hb.abs_le hc.abs_le hbc) (squareAngle_lt hc.abs_le he.abs_le hce) h4 hf hg hf1 hg1
    (hf0.trans (hang ha)) (hfe.trans (hang hc)) (hg0.trans (hang hb)) (hge.trans (hang he))
  obtain ⟨u, hu, hfu⟩ := hfm s hs
  obtain ⟨v, hv, hgv⟩ := hgm t ht
  have huv : u = v := injOn_toSquare hρ hρR (hU hu) (hV hv) (toDisc_injective (by rw [← hfu, ← hgv, hst]))
  exact ⟨u, hu, huv ▸ hv⟩

end Boundary

end Hayman274.Net
