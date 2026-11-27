import MindFormal.Example.A705SupportChoices.FiveDrift
import MindFormal.Tools.A705SupportChoices.FiveBarrier
import MindFormal.Tools.A595Carried.ConvolutionRestart

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: soundness of a checked phase on the actual sharp path of a five-mind member,
for its activities and traces. On a path with every innovation within `pw`, every link within
`Wmax` and every activity at most one through the horizon, and the phase's input received,
bands at the phase's entry give the activity box and the time-resolved convolution mixture
throughout, the trace box throughout, and the second-order trace bands at its end. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The activity, trace, compared value, and compared value less its innovation. -/
def xA (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ := mindActivity (G.state t) i
def rT (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ := mindTrace (G.state t) i ()
def vV (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ := mindValue (G.state t) i 0 ()
def vT (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ :=
  mindValue (G.state t) i 0 () - G.driver t.toNNReal (.inr (.inr (.inl (i, 0, ()))))

/-- The carried quantities lie in the bands `S` at time `t`. -/
def BandsAt (G : SharpPath 3 2 Unit Unit) (S : Bands) (t : ℝ) : Prop :=
  ∀ i, ((S.ml i : ℝ) ≤ G.targetConv i t ∧ G.targetConv i t ≤ S.mh i) ∧
    ((S.rl i : ℝ) ≤ rT G i t ∧ rT G i t ≤ S.rh i) ∧ ((S.wl i : ℝ) ≤ vT G i t ∧ vT G i t ≤ S.wh i)

/-- The good path through the horizon `H`: the member's drift, every innovation within `pw`,
every link within `Wmax`, every activity at most one. -/
structure Good (G : SharpPath 3 2 Unit Unit) (H : ℝ) : Prop where
  data : G.data = fiveDrift
  noise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ (pw : ℝ)
  links : ∀ t ∈ Icc 0 H, ∀ i j, |mindRelation (G.state t) i j| ≤ (Wmax : ℝ)
  act : ∀ t ∈ Icc 0 H, ∀ i, xA G i t ≤ 1

variable {G : SharpPath 3 2 Unit Unit} {H : ℝ} {S S' : Bands} {P : Phase}

theorem check_a (hc : P.Check S S') : (0 : ℝ) ≤ P.a := by exact_mod_cast hc.1
theorem check_ab (hc : P.Check S S') : (P.a : ℝ) ≤ P.b := by exact_mod_cast hc.2.1

/-- Step 1: the targets lie in the phase's band. -/
theorem phase_targets (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) :
    ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, (P.Tl i : ℝ) ≤ G.target i s ∧ G.target i s ≤ P.Th i := by
  intro s hs i
  have hs0 : s ∈ Icc 0 H := ⟨(check_a hc).trans hs.1, hs.2.le.trans hbH⟩
  unfold SharpPath.target
  rw [hg.data]
  exact five_target_band P hc.2.2.1 (G.input s) (G.pulse s) (G.state s) (hu s hs) (G.pulse_mem s)
    (hg.links s hs0) (fun k ↦ ⟨(G.physical s).1 k, hg.act s hs0 k⟩) i

/-- Step 2: the convolution between the exponential mixtures at every time of the phase. -/
theorem phase_conv (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      Real.exp (-10 * (t - P.a)) * S.ml i + (1 - Real.exp (-10 * (t - P.a))) * P.Tl i ≤ G.targetConv i t ∧
      G.targetConv i t ≤ Real.exp (-10 * (t - P.a)) * S.mh i + (1 - Real.exp (-10 * (t - P.a))) * P.Th i := by
  intro σ hσ i
  have ha0 := check_a hc
  have hT := phase_targets hg hc hbH hu
  have hν : G.data.activity.ν = 10 := by rw [hg.data]; exact five_nu
  have hσ0 : 0 ≤ σ := ha0.trans hσ.1
  have hTi := G.target_integrable i hσ0
  have hT1 : IntervalIntegrable (G.target i) volume 0 P.a :=
    hTi.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le hσ0]; exact Icc_subset_Icc le_rfl hσ.1)
  have hT2 : IntervalIntegrable (G.target i) volume P.a (P.a + (σ - P.a)) := by
    rw [add_sub_cancel]
    exact hTi.mono_set (by rw [uIcc_of_le hσ.1, uIcc_of_le hσ0]; exact Icc_subset_Icc ha0 le_rfl)
  have hrest := A595Carried.expConv_restart (ν := G.data.activity.ν)
    (x := mindActivity (G.state 0) i) (G.target i) hT1 hT2
  rw [add_sub_cancel] at hrest
  have hint : IntervalIntegrable (fun w ↦ G.target i (P.a + w)) volume 0 (σ - P.a) := by
    have := hT2.comp_add_left (P.a : ℝ)
    simpa only [sub_self, add_sub_cancel_left] using this
  have hb := expConv_band (x₀ := G.targetConv i P.a) G.data.activity.ν_pos
    (sub_nonneg.mpr hσ.1) hint
    (fun w hw ↦ (hT (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩ i).1)
    (fun w hw ↦ (hT (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩ i).2)
  have hm := (hS i).1
  have hconv : G.targetConv i σ = expConv G.data.activity.ν (G.targetConv i P.a)
      (fun w ↦ G.target i (P.a + w)) (σ - P.a) := hrest
  rw [hconv]
  rw [hν] at hb ⊢
  have he0 : 0 ≤ Real.exp (-10 * (σ - P.a)) := (Real.exp_pos _).le
  constructor <;> nlinarith [hb.1, hb.2, hm.1, hm.2]

theorem exp_window {t a b : ℝ} (k : ℝ) (hk : 0 ≤ k) (ht : t ∈ Icc a b) :
    Real.exp (-k * (b - a)) ≤ Real.exp (-k * (t - a)) ∧ Real.exp (-k * (t - a)) ≤ 1 := by
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  · exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])

theorem cast_exp_lo {k : ℚ} (hk : 0 ≤ k) {D : ℚ} (hD : 0 ≤ D) :
    ((eLo (k * D) : ℚ) : ℝ) ≤ Real.exp (-(k : ℝ) * D) := by
  have := eLo_le (mul_nonneg hk hD)
  push_cast at this; rwa [neg_mul]

theorem cast_exp_hi {k : ℚ} (hk : 0 ≤ k) {D : ℚ} (hD : 0 ≤ D) :
    Real.exp (-(k : ℝ) * D) ≤ ((eHi (k * D) : ℚ) : ℝ) := by
  have := le_eHi (mul_nonneg hk hD)
  push_cast at this; rwa [neg_mul]

theorem check_D (hc : P.Check S S') : (0 : ℚ) ≤ P.D := by
  unfold Phase.D; linarith [hc.2.1]

theorem Enl_le (hc : P.Check S S') : ((P.Enl : ℚ) : ℝ) ≤ Real.exp (-10 * ((P.b : ℝ) - P.a)) := by
  have := cast_exp_lo (k := nuQ) (by norm_num [nuQ]) (check_D hc)
  simp only [Phase.Enl, Phase.D, nuQ] at this ⊢
  push_cast at this ⊢; exact this

theorem le_Enh (hc : P.Check S S') : Real.exp (-10 * ((P.b : ℝ) - P.a)) ≤ ((P.Enh : ℚ) : ℝ) := by
  have := cast_exp_hi (k := nuQ) (by norm_num [nuQ]) (check_D hc)
  simp only [Phase.Enh, Phase.D, nuQ] at this ⊢
  push_cast at this ⊢; exact this

theorem Ell_le (hc : P.Check S S') : ((P.Ell : ℚ) : ℝ) ≤ Real.exp (-20 * ((P.b : ℝ) - P.a)) := by
  have := cast_exp_lo (k := laQ) (by norm_num [laQ]) (check_D hc)
  simp only [Phase.Ell, Phase.D, laQ] at this ⊢
  push_cast at this ⊢; exact this

theorem le_Elh (hc : P.Check S S') : Real.exp (-20 * ((P.b : ℝ) - P.a)) ≤ ((P.Elh : ℚ) : ℝ) := by
  have := cast_exp_hi (k := laQ) (by norm_num [laQ]) (check_D hc)
  simp only [Phase.Elh, Phase.D, laQ] at this ⊢
  push_cast at this ⊢; exact this

/-- Step 3: the activity box. -/
theorem phase_act (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.X0 S i : ℚ) : ℝ) ≤ xA G i t ∧ xA G i t ≤ P.XH S i := by
  intro t ht i
  have hm := phase_conv hg hc hbH hu hS t ht i
  have ht0 : t ∈ Icc 0 H := ⟨(check_a hc).trans ht.1, ht.2.trans hbH⟩
  have hnear := abs_le.mp (G.activity_near_targetConv i (t1 := H) (ϖ := (pw : ℝ))
    (fun s hs ↦ hg.noise s hs _) t ht0)
  have hE := exp_window 10 (by norm_num) ht
  have hEn := Enl_le hc
  have hlo := mix_lo (E := Real.exp (-10 * (t - P.a))) (m := (S.ml i : ℝ)) (T := (P.Tl i : ℝ))
    (Real.exp_pos _).le hE.2 (hEn.trans hE.1) hE.2 le_rfl le_rfl
  have hhi := mix_hi (E := Real.exp (-10 * (t - P.a))) (m := (S.mh i : ℝ)) (T := (P.Th i : ℝ))
    (Real.exp_pos _).le hE.2 (hEn.trans hE.1) hE.2 le_rfl le_rfl
  have hx0 : 0 ≤ xA G i t := (G.physical t).1 i
  unfold xA at hx0 ⊢
  simp only [Phase.X0, Phase.XL, Phase.XH, mix]
  push_cast
  simp only [one_mul, sub_self, zero_mul, add_zero] at hlo hhi
  constructor
  · refine max_le ?_ hx0
    have : min ((P.Enl : ℝ) * S.ml i + (1 - P.Enl) * P.Tl i) (S.ml i) =
        min (S.ml i : ℝ) ((P.Enl : ℝ) * S.ml i + (1 - P.Enl) * P.Tl i) := min_comm _ _
    linarith [hm.1, hnear.1]
  · have : max ((P.Enl : ℝ) * S.mh i + (1 - P.Enl) * P.Th i) (S.mh i) =
        max (S.mh i : ℝ) ((P.Enl : ℝ) * S.mh i + (1 - P.Enl) * P.Th i) := max_comm _ _
    linarith [hm.2, hnear.2]

/-- Step 4: the trace box. -/
theorem phase_trace_box (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.RL S i : ℚ) : ℝ) ≤ rT G i t ∧ rT G i t ≤ P.RH S i := by
  intro t ht i
  have hx := phase_act hg hc hbH hu hS
  have ha0 := check_a hc
  constructor
  · apply trace_lower_of G ha0 ht.1 i ()
    · have : ((P.RL S i : ℚ) : ℝ) ≤ S.rl i := by
        simp only [Phase.RL]; push_cast; exact min_le_left _ _
      exact this.trans (hS i).2.1.1
    · intro s hs
      have := (hx s ⟨hs.1, hs.2.trans ht.2⟩ i).1
      simp only [Phase.RL]; push_cast
      exact (min_le_right _ _).trans this
  · apply trace_upper_of G ha0 ht.1 i ()
    · have : (S.rh i : ℝ) ≤ ((P.RH S i : ℚ) : ℝ) := by
        simp only [Phase.RH]; push_cast; exact le_max_left _ _
      exact (hS i).2.1.2.trans this
    · intro s hs
      have := (hx s ⟨hs.1, hs.2.trans ht.2⟩ i).2
      simp only [Phase.RH]; push_cast
      exact this.trans (le_max_right _ _)

/-- Step 5: the second-order trace bands at the phase's end. -/
theorem phase_trace_end (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) (i : Fin 3) :
    ((P.nrl S i : ℚ) : ℝ) ≤ rT G i P.b ∧ rT G i P.b ≤ P.nrh S i := by
  have hm := phase_conv hg hc hbH hu hS
  have ha0 := check_a hc
  have hab := check_ab hc
  have hrate : G.data.rate () = 20 := by rw [hg.data]; exact five_rate ()
  have hxc : ContinuousOn (fun s ↦ xA G i s) (Icc (P.a : ℝ) P.b) :=
    ((continuous_apply _).comp G.state.continuous).continuousOn
  have hrc : ContinuousOn (fun s ↦ rT G i s) (Icc (P.a : ℝ) P.b) :=
    ((continuous_apply _).comp G.state.continuous).continuousOn
  have hinc : ∀ s ∈ Icc (P.a : ℝ) P.b, rT G i P.b - rT G i s = ∫ w in s..P.b, 20 * (xA G i w - rT G i w) := by
    intro s hs
    have := trace_increment G i () (ha0.trans hs.1) hs.2
    rw [hrate] at this
    exact this
  have hnear (s : ℝ) (hs : s ∈ Icc (P.a : ℝ) P.b) :=
    abs_le.mp (G.activity_near_targetConv i (t1 := H) (ϖ := (pw : ℝ))
      (fun w hw ↦ hg.noise w hw _) s ⟨ha0.trans hs.1, hs.2.trans hbH⟩)
  have hup := trace2_upper (ν := 10) (l := 20) (m := S.mh i) (T := P.Th i) (r0 := S.rh i)
    (p := 2 * pw) (by norm_num) (by norm_num) hab (fun s ↦ xA G i s) (fun s ↦ rT G i s) hxc hrc hinc
    (fun s hs ↦ by
      unfold trDrv; have := (hm s hs i).2; have := (hnear s hs).2
      unfold xA; linarith)
    (hS i).2.1.2
  have hlow := trace2_upper (ν := 10) (l := 20) (m := -S.ml i) (T := -P.Tl i) (r0 := -S.rl i)
    (p := 2 * pw) (by norm_num) (by norm_num) hab (fun s ↦ -xA G i s) (fun s ↦ -rT G i s) hxc.neg hrc.neg
    (fun s hs ↦ by
      have := hinc s hs
      rw [show (fun w ↦ 20 * (-xA G i w - -rT G i w)) = fun w ↦ -(20 * (xA G i w - rT G i w)) by
        funext w; ring, intervalIntegral.integral_neg]
      linarith)
    (fun s hs ↦ by
      unfold trDrv; have := (hm s hs i).1; have := (hnear s hs).1
      unfold xA; linarith)
    (by linarith [(hS i).2.1.1])
  have hEl := Ell_le hc
  have hEh := le_Elh hc
  have hNl := Enl_le hc
  have hNh := le_Enh hc
  have hk (c : ℝ) {lo hi E : ℝ} (h1 : lo ≤ E) (h2 : E ≤ hi) := mul_between (c := c) h1 h2
  unfold trBar at hup hlow
  set El := Real.exp (-20 * ((P.b : ℝ) - P.a))
  set En := Real.exp (-10 * ((P.b : ℝ) - P.a))
  have hr0 : 0 ≤ rT G i P.b := (G.physical _).2 i ()
  constructor
  · simp only [Phase.nrl]
    push_cast
    refine max_le hr0 ?_
    have h1 := hk ((S.rl i : ℝ) - (P.Tl i - 2 * pw) - 2 * (S.ml i - P.Tl i)) hEl hEh
    have h2 := hk (2 * ((S.ml i : ℝ) - P.Tl i)) hNl hNh
    have e : -(El * -(S.rl i : ℝ) + (1 - El) * (-(P.Tl i : ℝ) + 2 * pw) +
        (-(S.ml i : ℝ) - -(P.Tl i)) * (20 / (20 - 10)) * (En - El)) =
        ((P.Tl i : ℝ) - 2 * pw) + ((S.rl i : ℝ) - (P.Tl i - 2 * pw) - 2 * (S.ml i - P.Tl i)) * El +
        (2 * ((S.ml i : ℝ) - P.Tl i)) * En := by ring
    rw [mul_comm _ (P.Ell : ℝ), mul_comm _ (P.Elh : ℝ), mul_comm _ (P.Enl : ℝ), mul_comm _ (P.Enh : ℝ)]
    rw [mul_comm _ El, mul_comm _ En] at e
    rw [mul_comm _ (P.Ell : ℝ), mul_comm _ (P.Elh : ℝ)] at h1
    rw [mul_comm _ (P.Enl : ℝ), mul_comm _ (P.Enh : ℝ)] at h2
    linarith [h1.1, h2.1]
  · simp only [Phase.nrh]
    push_cast
    have h1 := hk ((S.rh i : ℝ) - (P.Th i + 2 * pw) - 2 * (S.mh i - P.Th i)) hEl hEh
    have h2 := hk (2 * ((S.mh i : ℝ) - P.Th i)) hNl hNh
    have e : El * (S.rh i : ℝ) + (1 - El) * ((P.Th i : ℝ) + 2 * pw) +
        ((S.mh i : ℝ) - P.Th i) * (20 / (20 - 10)) * (En - El) =
        ((P.Th i : ℝ) + 2 * pw) + ((S.rh i : ℝ) - (P.Th i + 2 * pw) - 2 * (S.mh i - P.Th i)) * El +
        (2 * ((S.mh i : ℝ) - P.Th i)) * En := by ring
    rw [mul_comm _ (P.Ell : ℝ), mul_comm _ (P.Elh : ℝ)] at h1
    rw [mul_comm _ (P.Enl : ℝ), mul_comm _ (P.Enh : ℝ)] at h2
    rw [mul_comm _ El, mul_comm _ En] at e
    rw [mul_comm _ (P.Ell : ℝ), mul_comm _ (P.Elh : ℝ), mul_comm _ (P.Enl : ℝ), mul_comm _ (P.Enh : ℝ)]
    linarith [h1.2, h2.2]

/-- The end bands of the convolution. -/
theorem phase_conv_end (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) (i : Fin 3) :
    ((P.nml S i : ℚ) : ℝ) ≤ G.targetConv i P.b ∧ G.targetConv i P.b ≤ P.nmh S i := by
  have hm := phase_conv hg hc hbH hu hS P.b ⟨check_ab hc, le_rfl⟩ i
  have hE1 : Real.exp (-10 * ((P.b : ℝ) - P.a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [check_ab hc])
  have hlo := mix_lo (E := Real.exp (-10 * ((P.b : ℝ) - P.a))) (m := (S.ml i : ℝ)) (T := (P.Tl i : ℝ))
    (Real.exp_pos _).le hE1 (Enl_le hc) (le_Enh hc) le_rfl le_rfl
  have hhi := mix_hi (E := Real.exp (-10 * ((P.b : ℝ) - P.a))) (m := (S.mh i : ℝ)) (T := (P.Th i : ℝ))
    (Real.exp_pos _).le hE1 (Enl_le hc) (le_Enh hc) le_rfl le_rfl
  simp only [Phase.nml, Phase.nmh, mix]
  push_cast
  exact ⟨hlo.trans hm.1, hm.2.trans hhi⟩

end
end MindFormal.A705SupportChoices
