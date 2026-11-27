import MindFormal.Run.A908NativePairs.ResponsiveCompare
import MindFormal.Run.A908NativePairs.NativeWindow
import MindFormal.Tools.CompanionNoisePilot.Bootstrap
set_option linter.style.header false

/-! 04.30.4 on actual native runs. Y=O=x with α=1/10, ι=ω=1/5, ρ=θ=1,
zero world input. At zero the actual IV search selects the receiver (it
qualifies and out-scores the qualified cue); through h=1/10000<ρ its pulse
is one and the cue's zero. Every original innovation below 1/100000 keeps
the complete state within 1/1000 of its start. Two such runs with the same
original innovations, differing only in the receiver's initial value, have
strictly larger surprise and gain in the high run throughout, yet end with
the link W₀₁ lower by at least h/50. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- Y=O=x, awareness 1/10, attention and action bars 1/5, every content an output. -/
def respReads : PhysicalNativeReads 2 1 Unit where
  attention := ⟨fun z ↦ z.val.1, by fun_prop⟩
  output := ⟨fun z ↦ z.val.1, by fun_prop⟩
  outputs _ := true
  awarenessBar := 1 / 10
  attentionBar := 1 / 5
  actionBar := 1 / 5

/-- One actual run of the responsive family from the start with receiver value v. -/
structure RespSetup (G : PhysicalGlobalData 2 1 Unit Unit) (v : ℝ) : Prop where
  data : G.data = respData
  input : ∀ t, G.input t = 0
  reads : G.reads = respReads
  focus_pause : G.pause true = 1
  action_pause : G.pause false = 1
  start : G.state 0 = respStart v
  v_ge : 1 ≤ v
  v_le : v ≤ 2

/-- The examination horizon h and the original-innovation size b. -/
abbrev respH : ℝ := 1 / 10000
abbrev respB : ℝ := 1 / 100000

variable {G : PhysicalGlobalData 2 1 Unit Unit} {v : ℝ}

theorem RespSetup.first_event (S : RespSetup G v) {H : ℝ} (hH : 0 ≤ H) :
    ((G.native H true).search 0).event = some (0, 0) := by
  apply native_first_at_zero G hH 0
  · rw [S.reads]
    change 0 ≤ min (mindActivity (G.state 0) 0 - 1 / 10) (mindActivity (G.state 0) 0 - 1 / 5)
    rw [S.start]; norm_num [respStart, mindActivity]
  · intro j hj _
    rw [S.reads]
    change mindActivity (G.state 0) j < mindActivity (G.state 0) 0
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    rw [S.start]; norm_num [respStart, mindActivity]

/-- Through h<ρ the receiver is attended and the cue is not. -/
theorem RespSetup.pulse (S : RespSetup G v) {t : ℝ} (ht : t ∈ Icc 0 respH) :
    G.pulse t = respPulse := by
  have hS := native_single_window (G.native t true) (S.first_event ht.1) ht.1
    (by rw [S.focus_pause]; have := ht.2; norm_num [respH] at this; linarith)
  funext a
  rw [physicalGlobal_native_focus_field G t t ⟨ht.1, le_rfl⟩ a]
  fin_cases a
  · simpa [respPulse] using hS.1
  · simpa [respPulse] using hS.2 1 (by decide)

/-- The box: every original innovation below b keeps the complete state
within 1/1000 of its start through h. -/
theorem RespSetup.near (S : RespSetup G v)
    (hnoise : ∀ t ∈ Icc 0 respH, ∀ c, |G.driver t.toNNReal c| ≤ respB) :
    ∀ t ∈ Icc 0 respH, ‖G.state t - respStart v‖ ≤ 1 / 1000 := by
  set f : ℝ → ℝ := fun t ↦ ‖G.state t - respStart v‖ with hf
  have hfc : Continuous f := (G.state.continuous.sub continuous_const).norm
  have improve : ∀ t ∈ Icc 0 respH, (∀ s ∈ Icc 0 t, f s ≤ 1 / 1000) → f t ≤ 1 / 3000 := by
    intro t ht hprev
    have hcoarse (s : ℝ) (hs : s ∈ Icc 0 t) : RespCoarse (G.state s) :=
      resp_coarse_of_near S.v_ge S.v_le (hprev s hs)
    have hpos : ∀ i, ∀ s ∈ Icc 0 t, 0 < mindActivity (G.state s) i := by
      intro i s hs
      have h := abs_le.mp (resp_coord_near (hprev s hs) (.inr (.inl i)))
      have hs0 : 1 / 4 ≤ respStart v (.inr (.inl i)) := by
        simp only [respStart]; split_ifs <;> norm_num
      simp only [mindActivity]; linarith
    rw [hf]; dsimp only
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro c
    have hinc := increment_of_positive G ht.1 hpos c (K := 3) (b := respB)
      (fun s hs ↦ by
        rw [S.data, S.input s]
        exact resp_drift_coarse (hcoarse s hs) (fun a ↦ G.pulse_mem s a) c)
      (hnoise t ht c)
    rw [S.start] at hinc
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have := ht.2
    simp only [respH, respB] at this hinc
    linarith
  have hlt := strict_bootstrap f hfc.continuousOn
    (by simp only [hf, S.start, sub_self, norm_zero]; norm_num)
    (fun t ht hprev ↦ (improve t ht hprev).trans_lt (by norm_num))
  exact fun t ht ↦ (improve t ht (fun s hs ↦ (hlt s ⟨hs.1, hs.2.trans ht.2⟩).le)).trans
    (by norm_num)

/-- The paired responsive examination on two actual runs with the same
original innovations: identical relations, activities and traces at the
start, receiver value 2 (high) or 1 (low). -/
theorem resp_pair (RH RL : PhysicalGlobalData 2 1 Unit Unit) (SH : RespSetup RH 2)
    (SL : RespSetup RL 1) (hdrv : ∀ t, RH.driver t = RL.driver t)
    (hnoise : ∀ t ∈ Icc 0 respH, ∀ c, |RL.driver t.toNNReal c| ≤ respB) :
    ((RH.native respH true).search 0).event = some (0, 0) ∧
    ((RL.native respH true).search 0).event = some (0, 0) ∧
    (∀ t ∈ Icc 0 respH, RH.pulse t = respPulse ∧ RL.pulse t = respPulse ∧
      (|respDelta (RL.state t)| < |respDelta (RH.state t)|) ∧
      respData.gain (fun a b ↦ |assembledResidual respData (RL.input t) (RL.state t) a b|) <
        respData.gain (fun a b ↦ |assembledResidual respData (RH.input t) (RH.state t) a b|)) ∧
    mindRelation (RH.state respH) 0 1 - mindRelation (RL.state respH) 0 1 ≤ -(respH / 50) := by
  have hnH : ∀ t ∈ Icc 0 respH, ∀ c, |RH.driver t.toNNReal c| ≤ respB := by
    intro t ht c; rw [hdrv]; exact hnoise t ht c
  have nearH := SH.near hnH
  have nearL := SL.near hnoise
  have hh : (0 : ℝ) ≤ respH := by norm_num
  refine ⟨SH.first_event hh, SL.first_event hh, fun t ht ↦ ?_, ?_⟩
  · have hc := resp_pair_compare (nearH t ht) (nearL t ht)
    refine ⟨SH.pulse ht, SL.pulse ht, hc.1, ?_⟩
    rw [SH.input t, SL.input t, resp_gain_eq, resp_gain_eq]
    exact hc.2.1
  · have hposH : ∀ i, ∀ s ∈ Icc 0 respH, 0 < mindActivity (RH.state s) i := by
      intro i s hs
      have h := abs_le.mp (resp_coord_near (nearH s hs) (.inr (.inl i)))
      have hs0 : 1 / 4 ≤ respStart 2 (.inr (.inl i)) := by
        simp only [respStart]; split_ifs <;> norm_num
      simp only [mindActivity]; linarith
    have hposL : ∀ i, ∀ s ∈ Icc 0 respH, 0 < mindActivity (RL.state s) i := by
      intro i s hs
      have h := abs_le.mp (resp_coord_near (nearL s hs) (.inr (.inl i)))
      have hs0 : 1 / 4 ≤ respStart 1 (.inr (.inl i)) := by
        simp only [respStart]; split_ifs <;> norm_num
      simp only [mindActivity]; linarith
    have eH := coordinate_of_positive RH hh hposH (.inl (0, 1))
    have eL := coordinate_of_positive RL hh hposL (.inl (0, 1))
    rw [SH.start] at eH
    rw [SL.start] at eL
    have iH := physicalGlobal_drift_coordinate_integrable RH (.inl (0, 1)) le_rfl hh
    have iL := physicalGlobal_drift_coordinate_integrable RL (.inl (0, 1)) le_rfl hh
    have hmono : ∫ s in (0 : ℝ)..respH,
        (assembledDrift RH.data (RH.input s) (RH.pulse s) (RH.state s) (.inl (0, 1)) -
          assembledDrift RL.data (RL.input s) (RL.pulse s) (RL.state s) (.inl (0, 1))) ≤
        ∫ _ in (0 : ℝ)..respH, -(1 / 50 : ℝ) := by
      apply intervalIntegral.integral_mono_on hh (iH.sub iL) intervalIntegrable_const
      intro s hs
      rw [SH.data, SL.data, SH.input s, SL.input s, SH.pulse hs, SL.pulse hs]
      exact (resp_pair_compare (nearH s hs) (nearL s hs)).2.2
    rw [intervalIntegral.integral_sub iH iL, intervalIntegral.integral_const] at hmono
    simp only [mindRelation]
    rw [eH, eL, hdrv]
    simp only [respStart, smul_eq_mul, sub_zero] at hmono ⊢
    norm_num at hmono ⊢
    linarith

end
end MindFormal.A908NativePairs
