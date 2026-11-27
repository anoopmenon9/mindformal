import MindFormal.Example.A705SupportChoices.FiveValues

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: the relaxation carrying of a value, the continuous induction keeping every
value in its box through a phase, and the soundness of a checked phase. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

variable {G : SharpPath 3 2 Unit Unit} {H : ℝ} {S S' : Bands} {P : Phase}

theorem relaxInf_cast (al ah g : ℚ) :
    (((if 0 ≤ g then g / al else g / ah : ℚ)) : ℝ) = relaxInf (al : ℝ) (ah : ℝ) (g : ℝ) := by
  unfold relaxInf
  by_cases h : (0 : ℚ) ≤ g
  · have h' : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h
    simp [h, h']

theorem relaxInf_neg_cast (al ah g : ℚ) :
    (((if 0 ≤ g then g / ah else g / al : ℚ)) : ℝ) = -relaxInf (al : ℝ) (ah : ℝ) (-(g : ℝ)) := by
  unfold relaxInf
  rcases lt_trichotomy g 0 with h | h | h
  · have h1 : ¬ (0 : ℚ) ≤ g := not_le.mpr h
    have h2 : (0 : ℝ) ≤ -(g : ℝ) := by have : (g : ℝ) < 0 := by exact_mod_cast h
                                       linarith
    simp only [h1, h2, ite_false, ite_true]; push_cast; ring
  · subst h; simp
  · have h1 : (0 : ℚ) ≤ g := h.le
    have h2 : ¬ (0 : ℝ) ≤ -(g : ℝ) := by have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast h
                                         linarith
    simp only [h1, h2, ite_false, ite_true]; push_cast; ring

/-- The relaxation carrying of the relaxing content's value up to a time `σ` of the phase. -/
theorem value_relax (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a)
    (i : Fin 3) (hpos : 0 < P.RL S i - P.CDH S i) (hal : 0 < P.al S i) (halh : P.al S i ≤ P.ah S i)
    {σ : ℝ} (hσ : σ ∈ Icc (P.a : ℝ) P.b)
    (hQ : ∀ s ∈ Ico (P.a : ℝ) σ, ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j) :
    vT G i σ ≤ relaxBar P.a (P.al S i) (P.ah S i) (P.gh S i) (S.wh i) σ ∧
      -vT G i σ ≤ relaxBar P.a (P.al S i) (P.ah S i) (-(P.gl S i : ℝ)) (-(S.wl i : ℝ)) σ := by
  have ha0 := check_a hc
  have hσ0 : 0 ≤ σ := ha0.trans hσ.1
  have hal' : (0 : ℝ) < ((P.al S i : ℚ) : ℝ) := by exact_mod_cast hal
  have halh' : ((P.al S i : ℚ) : ℝ) ≤ ((P.ah S i : ℚ) : ℝ) := by exact_mod_cast halh
  have hboxes : ∀ s ∈ Ioo (P.a : ℝ) σ, BoxAt G S P s := fun s hs ↦
    boxAt_of hg hc hbH hu hS ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ s ⟨hs.1.le, hs.2⟩)
  have hsH (s : ℝ) (hs : s ∈ Ioo (P.a : ℝ) σ) : s ∈ Icc 0 H :=
    ⟨ha0.trans hs.1.le, hs.2.le.trans (hσ.2.trans hbH)⟩
  have hyc := vT_continuousOn (G := G) i ha0 hσ.1
  have hFi := vDrift_integrable (G := G) i ha0 hσ.1
  have hinc : ∀ s ∈ Icc (P.a : ℝ) σ, vT G i σ - vT G i s = ∫ w in s..σ, vDrift G i w :=
    fun s hs ↦ vT_increment i (ha0.trans hs.1) hs.2
  constructor
  · exact relax_upper hσ.1 hal' halh' (vT G i) (vDrift G i) hyc hFi hinc
      (fun s hs ↦ ⟨vAlpha G i s, vForce G i s, (alpha_mem hc (hboxes s hs) i hpos).1,
        (alpha_mem hc (hboxes s hs) i hpos).2,
        (force_mem hg hc (hboxes s hs) (hsH s hs) i hpos).2, vDrift_relax hg i s⟩)
      (hS i).2.2.2
  · refine relax_upper hσ.1 hal' halh' (fun s ↦ -vT G i s) (fun s ↦ -vDrift G i s) hyc.neg hFi.neg
      (fun s hs ↦ by rw [intervalIntegral.integral_neg]; linarith [hinc s hs])
      (fun s hs ↦ ⟨vAlpha G i s, -vForce G i s, (alpha_mem hc (hboxes s hs) i hpos).1,
        (alpha_mem hc (hboxes s hs) i hpos).2,
        by linarith [(force_mem hg hc (hboxes s hs) (hsH s hs) i hpos).1],
        by rw [vDrift_relax hg i s]; ring⟩)
      (by linarith [(hS i).2.2.1])

/-- The value check, unfolded. -/
theorem valueOK_relax (hc : P.Check S S') (i : Fin 3) (h : P.relax = i.val) :
    0 < P.RL S i - P.CDH S i ∧ 0 < P.al S i ∧ P.al S i ≤ P.ah S i ∧
      P.Vl i < P.boxLoX S i ∧ P.boxHiX S i < P.Vh i := by
  have := hc.2.2.2.2.1 i
  unfold Phase.ValueOK at this
  rw [ite_eq_left h] at this
  exact this

theorem valueOK_euler (hc : P.Check S S') (i : Fin 3) (h : ¬ P.relax = i.val) :
    P.Vl i < P.boxLoE S i ∧ P.boxHiE S i < P.Vh i := by
  have := hc.2.2.2.2.1 i
  unfold Phase.ValueOK at this
  rw [ite_eq_right h] at this
  exact this

theorem small_lin {c d t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ d) :
    min 0 (c * d) ≤ c * t ∧ c * t ≤ max 0 (c * d) := by
  rcases le_total 0 c with h | h
  · exact ⟨(min_le_left _ _).trans (mul_nonneg h ht0), (mul_le_mul_of_nonneg_left htd h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left htd h),
      (mul_nonpos_of_nonpos_of_nonneg h ht0).trans (le_max_left _ _)⟩

/-- The strict value box at a time `σ` of the phase, from the boxes before it. -/
theorem value_step (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a)
    {σ : ℝ} (hσ : σ ∈ Icc (P.a : ℝ) P.b)
    (hQ : ∀ s ∈ Ico (P.a : ℝ) σ, ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j) (i : Fin 3) :
    ((P.Vl i : ℚ) : ℝ) < vT G i σ ∧ vT G i σ < P.Vh i := by
  have ha0 := check_a hc
  have hab := check_ab hc
  have hD : (σ - P.a) ≤ ((P.D : ℚ) : ℝ) := by simp only [Phase.D]; push_cast; linarith [hσ.2]
  have hd0 : 0 ≤ σ - P.a := sub_nonneg.mpr hσ.1
  by_cases hr : P.relax = i.val
  · obtain ⟨hpos, hal, halh, hlo, hhi⟩ := valueOK_relax hc i hr
    have h := value_relax hg hc hbH hu hS i hpos hal halh hσ hQ
    have hal' : (0 : ℝ) < ((P.al S i : ℚ) : ℝ) := by exact_mod_cast hal
    have halh' : ((P.al S i : ℚ) : ℝ) ≤ ((P.ah S i : ℚ) : ℝ) := by exact_mod_cast halh
    have hb1 := relaxBar_between (U0 := (S.wh i : ℝ)) (gh := (P.gh S i : ℝ)) hal' halh' hσ.1
    have hb2 := relaxBar_between (U0 := -(S.wl i : ℝ)) (gh := -(P.gl S i : ℝ)) hal' halh' hσ.1
    have eU : ((P.Uinf S i : ℚ) : ℝ) = relaxInf (P.al S i : ℝ) (P.ah S i) (P.gh S i) := relaxInf_cast _ _ _
    have eL : ((P.Linf S i : ℚ) : ℝ) = -relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ)) :=
      relaxInf_neg_cast _ _ _
    have hlo' : ((P.Vl i : ℚ) : ℝ) < min (S.wl i : ℝ) (P.Linf S i) := by
      have : ((P.Vl i : ℚ) : ℝ) < ((P.boxLoX S i : ℚ) : ℝ) := by exact_mod_cast hlo
      simpa [Phase.boxLoX] using this
    have hhi' : max (S.wh i : ℝ) (P.Uinf S i) < ((P.Vh i : ℚ) : ℝ) := by
      have : ((P.boxHiX S i : ℚ) : ℝ) < ((P.Vh i : ℚ) : ℝ) := by exact_mod_cast hhi
      simpa [Phase.boxHiX] using this
    rw [eU] at hhi'
    rw [eL] at hlo'
    constructor
    · have : -vT G i σ ≤ max (-(S.wl i : ℝ)) (relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ))) :=
        h.2.trans hb2
      have hm : min (S.wl i : ℝ) (-relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ))) =
          -max (-(S.wl i : ℝ)) (relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ))) := by
        rw [← min_neg_neg]; simp
      rw [hm] at hlo'
      linarith
    · linarith [h.1.trans hb1]
  · obtain ⟨hlo, hhi⟩ := valueOK_euler hc i hr
    have h := value_euler hg hc hbH hu hS i hσ hQ
    have hr0a := (hS i).2.1
    have hrσ := phase_trace_box hg hc hbH hu hS σ hσ i
    have hRL0 := RL_nonneg hc i
    have hq : ((P.q2lo S i : ℚ) : ℝ) ≤ (rT G i σ ^ 2 - rT G i P.a ^ 2) / 2 ∧
        (rT G i σ ^ 2 - rT G i P.a ^ 2) / 2 ≤ ((P.q2hi S i : ℚ) : ℝ) := by
      have hrl0 : (0 : ℝ) ≤ S.rl i := by exact_mod_cast hc.2.2.2.1 i
      simp only [Phase.q2lo, Phase.q2hi]; push_cast
      constructor <;> nlinarith [hrσ.1, hrσ.2, hr0a.1, hr0a.2]
    have hvq := mul_between (c := ((P.vc i : ℚ) : ℝ)) hq.1 hq.2
    have hl1 := small_lin (c := ((P.FL S i - P.err S i : ℚ) : ℝ)) hd0 hD
    have hl2 := small_lin (c := ((P.FH S i + P.err S i : ℚ) : ℝ)) hd0 hD
    have hη : (0 : ℝ) ≤ ((etaQ : ℚ) : ℝ) := by norm_num [etaQ]
    have hlo' : ((P.Vl i : ℚ) : ℝ) < ((P.boxLoE S i : ℚ) : ℝ) := by exact_mod_cast hlo
    have hhi' : ((P.boxHiE S i : ℚ) : ℝ) < ((P.Vh i : ℚ) : ℝ) := by exact_mod_cast hhi
    simp only [Phase.boxLoE, Phase.boxHiE] at hlo' hhi'
    push_cast at hlo' hhi' hl1 hl2 h hvq
    constructor
    · nlinarith [h.1, hl1.1, hvq.1]
    · nlinarith [h.2, hl2.2, hvq.2]

/-- The continuous induction: every compared value stays in its box through the phase. -/
theorem phase_value_box (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j t ∧ vV G j t < P.VH j := by
  have ha0 := check_a hc
  let Q : ℝ → Prop := fun s ↦ ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j
  have hvc (j : Fin 3) : Continuous fun s ↦ vV G j s := (continuous_apply (vc3 j)).comp G.state.continuous
  have hQo : IsOpen {s | Q s} := by
    have : {s | Q s} = ⋂ j : Fin 3, ({s | ((P.VL j : ℚ) : ℝ) < vV G j s} ∩ {s | vV G j s < P.VH j}) := by
      ext s; simp [Q]
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦
      (isOpen_lt continuous_const (hvc j)).inter (isOpen_lt (hvc j) continuous_const)
  have hQc : IsClosed {s | ¬ Q s} := by
    have := hQo.isClosed_compl
    rwa [Set.compl_ofPred] at this
  apply bootstrap_Icc Q hQc
  intro σ hσ hQ j
  have h := value_step hg hc hbH hu hS hσ hQ j
  have hξ := abs_le.mp (hg.noise σ ⟨ha0.trans hσ.1, hσ.2.trans hbH⟩ (vc3 j))
  unfold vT at h
  unfold vV
  simp only [Phase.VL, Phase.VH]
  push_cast
  constructor <;> linarith [h.1, h.2, hξ.1, hξ.2]

/-- The end bands of the compared values. -/
theorem phase_value_end (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) (i : Fin 3) :
    ((P.nwl S i : ℚ) : ℝ) ≤ vT G i P.b ∧ vT G i P.b ≤ P.nwh S i := by
  have hbox := phase_value_box hg hc hbH hu hS
  have hab := check_ab hc
  have hQ : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j :=
    fun s hs ↦ hbox s ⟨hs.1, hs.2.le⟩
  have hbI : (P.b : ℝ) ∈ Icc (P.a : ℝ) P.b := ⟨hab, le_rfl⟩
  have hD0 := check_D hc
  have hDr : ((P.b : ℝ) - P.a) = ((P.D : ℚ) : ℝ) := by simp [Phase.D]
  by_cases hr : P.relax = i.val
  · obtain ⟨hpos, hal, halh, -, -⟩ := valueOK_relax hc i hr
    have h := value_relax hg hc hbH hu hS i hpos hal halh hbI hQ
    simp only [Phase.nwl, Phase.nwh, ite_eq_left hr]
    have eU : ((P.Uinf S i : ℚ) : ℝ) = relaxInf (P.al S i : ℝ) (P.ah S i) (P.gh S i) := relaxInf_cast _ _ _
    have eL : ((P.Linf S i : ℚ) : ℝ) = -relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ)) :=
      relaxInf_neg_cast _ _ _
    have hal0 : (0 : ℚ) ≤ P.al S i := hal.le
    have hah0 : (0 : ℚ) ≤ P.ah S i := hal.le.trans halh
    have hlo1 := cast_exp_lo hal0 hD0
    have hhi1 := cast_exp_hi hal0 hD0
    have hlo2 := cast_exp_lo hah0 hD0
    have hhi2 := cast_exp_hi hah0 hD0
    rw [← hDr] at hlo1 hhi1 hlo2 hhi2
    unfold relaxBar relaxRate at h
    constructor
    · -- lower end
      have h2 := h.2
      simp only [Phase.endLoX]
      push_cast
      rw [eL]
      set R := relaxInf (P.al S i : ℝ) (P.ah S i) (-(P.gl S i : ℝ))
      by_cases hc1 : (P.Linf S i) ≤ S.wl i
      · rw [ite_eq_left hc1]
        have hc1' : (-R) ≤ (S.wl i : ℝ) := by rw [← eL]; exact_mod_cast hc1
        split_ifs at h2 with hc2
        · -- R ≤ -wl means wl ≤ -R, so wl = -R
          have : (S.wl i : ℝ) = -R := by linarith
          rw [this]; nlinarith [Real.exp_pos (-(P.al S i : ℝ) * ((P.b : ℝ) - P.a))]
        · have hneg : 0 ≤ (S.wl i : ℝ) - -R := by linarith
          have := mul_le_mul_of_nonneg_left hlo2 hneg
          nlinarith
      · rw [ite_eq_right hc1]
        have hc1' : (S.wl i : ℝ) < -R := by
          rw [← eL]; exact_mod_cast not_le.mp hc1
        split_ifs at h2 with hc2
        · have hneg : (S.wl i : ℝ) - -R ≤ 0 := by linarith
          have := mul_le_mul_of_nonpos_left hhi1 hneg
          nlinarith
        · exfalso; exact hc2 (by linarith)
    · -- upper end
      have h1 := h.1
      simp only [Phase.endHiX]
      push_cast
      rw [eU]
      set R := relaxInf (P.al S i : ℝ) (P.ah S i) (P.gh S i)
      by_cases hc1 : (P.Uinf S i) ≤ S.wh i
      · rw [ite_eq_left hc1]
        have hc1' : R ≤ (S.wh i : ℝ) := by rw [← eU]; exact_mod_cast hc1
        rw [ite_eq_left hc1'] at h1
        have := mul_le_mul_of_nonneg_left hhi1 (by linarith : (0 : ℝ) ≤ (S.wh i : ℝ) - R)
        nlinarith
      · rw [ite_eq_right hc1]
        have hc1' : ¬ R ≤ (S.wh i : ℝ) := by rw [← eU]; exact_mod_cast hc1
        rw [ite_eq_right hc1'] at h1
        have := mul_le_mul_of_nonpos_left hlo2 (by linarith [not_le.mp hc1'] : (S.wh i : ℝ) - R ≤ 0)
        nlinarith
  · have h := value_euler hg hc hbH hu hS i hbI hQ
    simp only [Phase.nwl, Phase.nwh, ite_eq_right hr, Phase.endLoE, Phase.endHiE]
    have he := phase_trace_end hg hc hbH hu hS i
    have hr0a := (hS i).2.1
    have hrl0 : (0 : ℝ) ≤ S.rl i := by exact_mod_cast hc.2.2.2.1 i
    have hnrl0 : (0 : ℝ) ≤ ((P.nrl S i : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ P.nrl S i := le_max_left _ _
      exact_mod_cast this
    have hq : ((P.e2lo S i : ℚ) : ℝ) ≤ (rT G i P.b ^ 2 - rT G i P.a ^ 2) / 2 ∧
        (rT G i P.b ^ 2 - rT G i P.a ^ 2) / 2 ≤ ((P.e2hi S i : ℚ) : ℝ) := by
      simp only [Phase.e2lo, Phase.e2hi]; push_cast
      constructor <;> nlinarith [he.1, he.2, hr0a.1, hr0a.2]
    have hvq := mul_between (c := ((P.vc i : ℚ) : ℝ)) hq.1 hq.2
    have hη : (0 : ℝ) ≤ ((etaQ : ℚ) : ℝ) := by norm_num [etaQ]
    rw [hDr] at h
    push_cast at h hvq ⊢
    constructor
    · nlinarith [h.1, hvq.1]
    · nlinarith [h.2, hvq.2]

/-- SOUNDNESS OF A CHECKED PHASE. On a good path with the phase's input received, bands at
its entry give: the computed bands at its end; through the phase, each activity in its box,
each trace in its box, each compared value strictly in its box; and the convolution between
its exponential mixtures at every time. -/
theorem phase_sound (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a) :
    BandsAt G S' P.b ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.X0 S i : ℚ) : ℝ) ≤ xA G i t ∧ xA G i t ≤ P.XH S i) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.VL i : ℚ) : ℝ) < vV G i t ∧ vV G i t < P.VH i) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      Real.exp (-10 * (t - P.a)) * S.ml i + (1 - Real.exp (-10 * (t - P.a))) * P.Tl i ≤ G.targetConv i t ∧
      G.targetConv i t ≤ Real.exp (-10 * (t - P.a)) * S.mh i + (1 - Real.exp (-10 * (t - P.a))) * P.Th i) := by
  refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, phase_act hg hc hbH hu hS, phase_value_box hg hc hbH hu hS,
    phase_conv hg hc hbH hu hS⟩
  · have h := phase_conv_end hg hc hbH hu hS i
    have hc' := (hc.2.2.2.2.2 i)
    have h1 : ((S'.ml i : ℚ) : ℝ) ≤ ((P.nml S i : ℚ) : ℝ) := by exact_mod_cast hc'.1
    have h2 : ((P.nmh S i : ℚ) : ℝ) ≤ ((S'.mh i : ℚ) : ℝ) := by exact_mod_cast hc'.2.1
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := phase_trace_end hg hc hbH hu hS i
    have hc' := (hc.2.2.2.2.2 i)
    have h1 : ((S'.rl i : ℚ) : ℝ) ≤ ((P.nrl S i : ℚ) : ℝ) := by exact_mod_cast hc'.2.2.1
    have h2 : ((P.nrh S i : ℚ) : ℝ) ≤ ((S'.rh i : ℚ) : ℝ) := by exact_mod_cast hc'.2.2.2.1
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := phase_value_end hg hc hbH hu hS i
    have hc' := (hc.2.2.2.2.2 i)
    have h1 : ((S'.wl i : ℚ) : ℝ) ≤ ((P.nwl S i : ℚ) : ℝ) := by exact_mod_cast hc'.2.2.2.2.1
    have h2 : ((P.nwh S i : ℚ) : ℝ) ≤ ((S'.wh i : ℚ) : ℝ) := by exact_mod_cast hc'.2.2.2.2.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩

end
end MindFormal.A705SupportChoices
