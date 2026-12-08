module

public import Hayman274.NetDefs

@[expose] public section

/-!
# Walls in polar coordinates

All the sectors and ends are built the same way. On every circle of radius `r ∈ I` an angle function `f r` increases
strictly on `[a, b]`. The angle where it takes the value `τ` is continuous in `r` (`continuousOn_wall`), so the set
where `σ < f < τ` is a tube (`mem_tube_wall`). No implicit function theorem is needed.

`exists_sectors` applies this to `z ^ n * h z` near `0`. It gives (1c) directly, and Lemma 3 after `z ↦ 1 / z`.
-/

namespace Hayman274.Net

open Complex Set Filter Topology
open scoped Real

lemma TubeOK.comp {I J : Set ℝ} {lo hi g : ℝ → ℝ} (h : TubeOK I lo hi) (hg : ContinuousOn g J) (hm : MapsTo g J I) :
    TubeOK J (lo ∘ g) (hi ∘ g) :=
  ⟨h.cont_lo.comp hg hm, h.cont_hi.comp hg hm, fun _ hr ↦ h.nonneg _ (hm hr), fun _ hr ↦ h.lt _ (hm hr),
    fun _ hr ↦ h.le_pi _ (hm hr)⟩

/-! ## Levels of the sine -/

/-- Between the `m`-th and the next multiple of `π` the sine has the sign `(-1) ^ m`. -/
lemma zpow_mul_sin_pos {m : ℤ} {x : ℝ} (hx : x ∈ Ioo (m * π) ((m + 1) * π)) : 0 < (-1) ^ m * Real.sin x := by
  rw [← Real.sin_sub_int_mul_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])

lemma sin_ne_zero_of_mem_Ioo {m : ℤ} {x : ℝ} (hx : x ∈ Ioo (m * π) ((m + 1) * π)) : Real.sin x ≠ 0 :=
  right_ne_zero_of_mul (zpow_mul_sin_pos hx).ne'

lemma exists_int_mem_Ioo_of_sin_ne_zero {x : ℝ} (hx : Real.sin x ≠ 0) : ∃ m : ℤ, x ∈ Ioo (m * π) ((m + 1) * π) := by
  refine ⟨⌊x / π⌋, lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)) fun h ↦ hx ?_,
    (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)⟩
  rw [← h, Real.sin_int_mul_pi]

/-! ## Walls -/

/-- An angle function on `I × [a, b]`: continuous in each variable and strictly increasing in the angle. -/
structure IsAngle (I : Set ℝ) (a b : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ b
  le_pi : b ≤ π
  cont_angle : ∀ r ∈ I, ContinuousOn (f r) (Icc a b)
  cont_radius : ∀ θ ∈ Icc a b, ContinuousOn (fun r ↦ f r θ) I
  mono : ∀ r ∈ I, StrictMonoOn (f r) (Icc a b)

/-- The value `τ` is taken on every circle. -/
def Reaches (I : Set ℝ) (a b : ℝ) (f : ℝ → ℝ → ℝ) (τ : ℝ) : Prop := ∀ r ∈ I, τ ∈ Icc (f r a) (f r b)

/-- The angle in `[a, b]` at which `f r` takes the value `τ`. -/
noncomputable def wall (f : ℝ → ℝ → ℝ) (a b τ r : ℝ) : ℝ := Function.invFunOn (f r) (Icc a b) τ

namespace IsAngle

variable {I : Set ℝ} {a b σ τ r : ℝ} {f : ℝ → ℝ → ℝ} (h : IsAngle I a b f)

include h

lemma wall_spec (hτ : Reaches I a b f τ) (hr : r ∈ I) : wall f a b τ r ∈ Icc a b ∧ f r (wall f a b τ r) = τ := by
  have hex : ∃ θ ∈ Icc a b, f r θ = τ := intermediate_value_Icc h.le (h.cont_angle r hr) (hτ r hr)
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- The wall depends continuously on the radius, also where it sits at `a` or `b`. -/
lemma continuousOn_wall (hτ : Reaches I a b f τ) : ContinuousOn (wall f a b τ) I := by
  intro r₀ hr₀
  have h₀ := h.wall_spec hτ hr₀
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rcases lt_or_ge c a with hca | hca
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hca.trans_le (h.wall_spec hτ hr).1.1
    · have hcm : c ∈ Icc a b := ⟨hca, hc.le.trans h₀.1.2⟩
      have hlt : f r₀ c < τ := h₀.2 ▸ h.mono r₀ hr₀ hcm h₀.1 hc
      filter_upwards [self_mem_nhdsWithin, (h.cont_radius c hcm r₀ hr₀).eventually_lt_const hlt] with r hr hfr
      have hw := h.wall_spec hτ hr
      exact ((h.mono r hr).lt_iff_lt hcm hw.1).1 (hw.2.symm ▸ hfr)
  · rcases lt_or_ge b c with hbc | hbc
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (h.wall_spec hτ hr).1.2.trans_lt hbc
    · have hcm : c ∈ Icc a b := ⟨h₀.1.1.trans hc.le, hbc⟩
      have hlt : τ < f r₀ c := h₀.2 ▸ h.mono r₀ hr₀ h₀.1 hcm hc
      filter_upwards [self_mem_nhdsWithin, (h.cont_radius c hcm r₀ hr₀).eventually_const_lt hlt] with r hr hfr
      have hw := h.wall_spec hτ hr
      exact ((h.mono r hr).lt_iff_lt hw.1 hcm).1 (hw.2.symm ▸ hfr)

lemma wall_le_wall (hσ : Reaches I a b f σ) (hτ : Reaches I a b f τ) (hστ : σ ≤ τ) (hr : r ∈ I) :
    wall f a b σ r ≤ wall f a b τ r := by
  have h1 := h.wall_spec hσ hr
  have h2 := h.wall_spec hτ hr
  exact ((h.mono r hr).le_iff_le h1.1 h2.1).1 (by rwa [h1.2, h2.2])

lemma tubeOK_wall (hσ : Reaches I a b f σ) (hτ : Reaches I a b f τ) (hστ : σ < τ) :
    TubeOK I (wall f a b σ) (wall f a b τ) where
  cont_lo := h.continuousOn_wall hσ
  cont_hi := h.continuousOn_wall hτ
  nonneg _ hr := h.nonneg.trans (h.wall_spec hσ hr).1.1
  lt r hr := by
    have h1 := h.wall_spec hσ hr
    have h2 := h.wall_spec hτ hr
    exact ((h.mono r hr).lt_iff_lt h1.1 h2.1).1 (by rwa [h1.2, h2.2])
  le_pi _ hr := (h.wall_spec hτ hr).1.2.trans h.le_pi

/-- The tube between two walls is where `f` lies between their values. -/
lemma mem_tube_wall (hσ : Reaches I a b f σ) (hτ : Reaches I a b f τ) {z : ℂ} :
    z ∈ tube I (wall f a b σ) (wall f a b τ) ↔ ‖z‖ ∈ I ∧ z.arg ∈ Icc a b ∧ f ‖z‖ z.arg ∈ Ioo σ τ := by
  refine and_congr_right fun hr ↦ ?_
  have h1 := h.wall_spec hσ hr
  have h2 := h.wall_spec hτ hr
  constructor
  · rintro ⟨hlo, hhi⟩
    have hz : z.arg ∈ Icc a b := ⟨h1.1.1.trans hlo.le, hhi.le.trans h2.1.2⟩
    exact ⟨hz, h1.2 ▸ h.mono _ hr h1.1 hz hlo, h2.2 ▸ h.mono _ hr hz h2.1 hhi⟩
  · rintro ⟨hz, hlo, hhi⟩
    exact ⟨((h.mono _ hr).lt_iff_lt h1.1 hz).1 (h1.2.symm ▸ hlo),
      ((h.mono _ hr).lt_iff_lt hz h2.1).1 (h2.2.symm ▸ hhi)⟩

end IsAngle

/-! ## The sectors of `z ^ n * h z` at `0` -/

lemma hasDerivAt_polar (r θ : ℝ) : HasDerivAt (polar r) (polar r θ * I) θ := by
  have e : polar r θ * I = r * (exp (θ * I) * (1 * I)) := by rw [polar]; ring
  rw [e]
  exact (((hasDerivAt_id (θ : ℂ)).mul_const I).cexp.const_mul (r : ℂ)).comp_ofReal

@[fun_prop]
lemma continuous_polar : Continuous fun p : ℝ × ℝ ↦ polar p.1 p.2 := by unfold polar; fun_prop

@[simp] lemma polar_zero (r : ℝ) : polar r 0 = r := by simp [polar]

@[simp] lemma polar_pi (r : ℝ) : polar r π = (-r : ℝ) := by simp [polar]

lemma im_pow_mul (n : ℕ) (z w : ℂ) :
    (z ^ n * w).im = ‖z‖ ^ n * ‖w‖ * Real.sin (n * z.arg + w.arg) := by
  have : z ^ n * w = ((‖z‖ ^ n * ‖w‖ : ℝ) : ℂ) * exp ((n * z.arg + w.arg : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, ← norm_mul_exp_arg_mul_I w]
    push_cast
    rw [add_mul, exp_add, mul_assoc (n : ℂ), exp_nat_mul]
    ring
  rw [this, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The `n` sectors of `z ^ n * h z` in the upper half plane near `0`, for `h` analytic with `h 0 = 1` and real on the
real axis. `w i` is the `i`-th wall, `Im (z ^ n * h z)` has the sign `(-1) ^ i` between `w i` and `w (i + 1)`, and these
tubes cover every point where it does not vanish. -/
lemma exists_sectors {n : ℕ} (hn : 0 < n) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 1)
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0) :
    ∃ ρ > 0, ∃ w : ℕ → ℝ → ℝ,
      (∀ i < n, TubeOK (Ioo 0 ρ) (w i) (w (i + 1))) ∧
      (∀ i j, i ≤ j → j ≤ n → ∀ r ∈ Ioo 0 ρ, w i r ≤ w j r) ∧
      (∀ i < n, ∀ z ∈ tube (Ioo 0 ρ) (w i) (w (i + 1)), 0 < (-1) ^ i * (z ^ n * h z).im) ∧
      ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → (z ^ n * h z).im ≠ 0 → ∃ i < n, z ∈ tube (Ioo 0 ρ) (w i) (w (i + 1)) := by
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ h z ∧ ‖h z - 1‖ < 1 / 2 ∧ ‖z * deriv h z / h z‖ < 1 := by
    refine hh.eventually_analyticAt.and (.and ?_ ?_)
    · have : ContinuousAt (fun z ↦ ‖h z - 1‖) 0 := (hh.continuousAt.sub continuousAt_const).norm
      exact this.eventually_lt_const (by simp [h0])
    · have : ContinuousAt (fun z ↦ ‖z * deriv h z / h z‖) 0 :=
        ((continuousAt_id.mul hh.deriv.continuousAt).div hh.continuousAt (by simp [h0])).norm
      exact this.eventually_lt_const (by simp)
  obtain ⟨ρ₁, hρ₁, H1⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨ρ₂, hρ₂, H2⟩ := Metric.eventually_nhds_iff.1 hreal
  set ρ := min ρ₁ ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  -- On every circle of radius `r < ρ` the three estimates hold.
  have H : ∀ r ∈ Ioo 0 ρ, ∀ θ, AnalyticAt ℂ h (polar r θ) ∧ ‖h (polar r θ) - 1‖ < 1 / 2 ∧
      ‖polar r θ * deriv h (polar r θ) / h (polar r θ)‖ < 1 := fun r hr θ ↦ by
    refine H1 ?_
    rw [dist_zero_right, norm_polar hr.1.le]
    exact hr.2.trans_le (min_le_left _ _)
  have hpos : ∀ z : ℂ, ‖h z - 1‖ < 1 / 2 → 0 < (h z).re := fun z hz ↦ by
    have := (abs_le.1 (abs_re_le_norm (h z - 1))).1
    rw [sub_re, one_re] at this
    linarith
  have hslit : ∀ r ∈ Ioo 0 ρ, ∀ θ, h (polar r θ) ∈ slitPlane := fun r hr θ ↦ .inl (hpos _ (H r hr θ).2.1)
  set f : ℝ → ℝ → ℝ := fun r θ ↦ n * θ + (h (polar r θ)).arg with hf
  have hderiv : ∀ r ∈ Ioo 0 ρ, ∀ θ, HasDerivAt (f r)
      (n + (polar r θ * deriv h (polar r θ) / h (polar r θ)).re) θ := fun r hr θ ↦ by
    have hcomp : HasDerivAt (fun t ↦ h (polar r t)) (deriv h (polar r θ) * (polar r θ * I)) θ :=
      (H r hr θ).1.differentiableAt.hasDerivAt.comp θ (hasDerivAt_polar r θ)
    have harg := imCLM.hasFDerivAt.comp_hasDerivAt θ (hcomp.clog_real (hslit r hr θ))
    have : imCLM (deriv h (polar r θ) * (polar r θ * I) / h (polar r θ))
        = (polar r θ * deriv h (polar r θ) / h (polar r θ)).re := by
      rw [imCLM_apply, show deriv h (polar r θ) * (polar r θ * I) / h (polar r θ)
        = polar r θ * deriv h (polar r θ) / h (polar r θ) * I by ring, mul_I_im]
    rw [this] at harg
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) n θ := by simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    refine (hlin.add harg).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [hf, log_im]
  have hmono : ∀ r ∈ Ioo 0 ρ, StrictMono (f r) := fun r hr ↦ by
    refine strictMono_of_deriv_pos fun θ ↦ ?_
    rw [(hderiv r hr θ).deriv]
    have h1 := (abs_le.1 (abs_re_le_norm (polar r θ * deriv h (polar r θ) / h (polar r θ)))).1
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(H r hr θ).2.2]
  have hA : IsAngle (Ioo 0 ρ) 0 π f := by
    refine ⟨le_rfl, Real.pi_pos.le, le_rfl, fun r hr θ _ ↦ (hderiv r hr θ).continuousAt.continuousWithinAt,
      fun θ _ r hr ↦ ?_, fun r hr ↦ (hmono r hr).strictMonoOn _⟩
    have hc : ContinuousAt (fun s ↦ h (polar s θ)) r :=
      (H r hr θ).1.continuousAt.comp (f := fun s ↦ polar s θ) (by fun_prop)
    have harg := (continuousAt_arg (hslit r hr θ)).comp (f := fun s ↦ h (polar s θ)) hc
    exact (continuousAt_const.add harg).continuousWithinAt
  -- At the two ends of the half circle `h` is real and positive.
  have harg : ∀ x : ℝ, |x| < ρ → ‖h x - 1‖ < 1 / 2 → (h x).arg = 0 := fun x hx hx1 ↦
    arg_eq_zero_iff.2 ⟨(hpos _ hx1).le, H2 (by simpa using hx.trans_le (min_le_right _ _))⟩
  have hf0 : ∀ r ∈ Ioo 0 ρ, f r 0 = 0 := fun r hr ↦ by
    have := harg r (by rw [abs_of_pos hr.1]; exact hr.2) (by simpa using (H r hr 0).2.1)
    simp [hf, this]
  have hfπ : ∀ r ∈ Ioo 0 ρ, f r π = n * π := fun r hr ↦ by
    have := harg (-r) (by rw [abs_neg, abs_of_pos hr.1]; exact hr.2) (by simpa only [polar_pi] using (H r hr π).2.1)
    simp only [hf, polar_pi, this, add_zero]
  have hreach : ∀ i ≤ n, Reaches (Ioo 0 ρ) 0 π f (i * π) := fun i hi r hr ↦ by
    rw [hf0 r hr, hfπ r hr]
    exact ⟨by positivity, by gcongr⟩
  have hval : ∀ z : ℂ, (z ^ n * h z).im = ‖z‖ ^ n * ‖h z‖ * Real.sin (f ‖z‖ z.arg) := fun z ↦ by
    simp only [hf, polar_norm_arg, im_pow_mul]
  refine ⟨ρ, hρ, fun i ↦ wall f 0 π (i * π), fun i hi ↦ ?_, fun i j hij hj r hr ↦ ?_, fun i hi z hz ↦ ?_,
    fun z hz him hne ↦ ?_⟩
  · exact hA.tubeOK_wall (hreach i hi.le) (hreach _ hi) (by gcongr; simp)
  · exact hA.wall_le_wall (hreach i (hij.trans hj)) (hreach j hj) (by gcongr) hr
  · obtain ⟨hr, -, hfz⟩ := (hA.mem_tube_wall (hreach i hi.le) (hreach _ hi)).1 hz
    have hzh : ‖h z - 1‖ < 1 / 2 := by simpa only [polar_norm_arg] using (H _ hr z.arg).2.1
    have hh0 : h z ≠ 0 := fun e ↦ by have := hpos _ hzh; simp [e] at this
    have hsin := zpow_mul_sin_pos (m := i) (x := f ‖z‖ z.arg) (by simpa using hfz)
    rw [zpow_natCast] at hsin
    rw [hval, mul_left_comm]
    exact mul_pos (mul_pos (pow_pos hr.1 _) (norm_pos_iff.2 hh0)) hsin
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun e ↦ by simp [e] at him
    have hr : ‖z‖ ∈ Ioo 0 ρ := ⟨hz0, hz⟩
    have harg0 : 0 < z.arg := (arg_nonneg_iff.2 him.le).lt_of_ne' fun e ↦ him.ne' (arg_eq_zero_iff.1 e).2
    have hargπ : z.arg < π := arg_lt_pi_iff.2 (.inr him.ne')
    obtain ⟨m, hm⟩ := exists_int_mem_Ioo_of_sin_ne_zero (right_ne_zero_of_mul (hval z ▸ hne))
    have h1 : 0 < f ‖z‖ z.arg := hf0 _ hr ▸ hmono _ hr harg0
    have h2 : f ‖z‖ z.arg < n * π := hfπ _ hr ▸ hmono _ hr hargπ
    have hm0 : 0 ≤ m := by
      have : (0 : ℝ) < m + 1 := pos_of_mul_pos_left (h1.trans hm.2) Real.pi_pos.le
      have : 0 < m + 1 := by exact_mod_cast this
      lia
    have hmn : m < n := by exact_mod_cast lt_of_mul_lt_mul_right (hm.1.trans h2) Real.pi_pos.le
    lift m to ℕ using hm0
    have hmn' : m < n := by exact_mod_cast hmn
    exact ⟨m, hmn', (hA.mem_tube_wall (hreach m hmn'.le) (hreach _ hmn')).2
      ⟨hr, ⟨harg0.le, hargπ.le⟩, by simpa using hm⟩⟩

end Hayman274.Net
