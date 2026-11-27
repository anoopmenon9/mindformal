import MindFormal.Example.ResponsiveSearch.LossGain
import MindFormal.Example.ResponsiveSearch.Probability
import MindFormal.Example.ResponsiveSearch.Continuation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Actual native reach loss at the source's useful-to-competing switch. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Short useful delivery cannot produce awareness before it is removed.
Afterward the convolution barrier retains the original entering state. -/
theorem loss_miss (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ)
    (hd : R.data = (mind χ).drift) (hs : R.state 0 = (start (4/5)).val)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000)
    (hupper : ∀ t ∈ Icc (0:ℝ) 1, R.target 0 t ≤ 628/1000)
    (hafter : ∀ t ∈ Icc (1/4:ℝ) 1, R.target 0 t ≤ 1/100) :
    ∀ t ∈ Icc (0:ℝ) 1, mindActivity (R.state t) 0 < 1/5 := by
  have hν : R.data.activity.ν = 1 := by
    rw [hd]; norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hx0 : mindActivity (R.state 0) 0 = (1/50:ℝ) := by
    rw [hs]; norm_num [start,mindActivity]
  let m := expConv 1 (1/50) (R.target 0)
  have hm : ∀ t, R.targetConv 0 t = m t := by
    intro t; simp only [PhysicalGlobalData.targetConv,hν,hx0,m]
  have hpre (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) : m t < 158/1000 := by
    have hh := expConv_mono (ν := 1) (x₀ := 1/50) (x₀' := 1/50)
      (T := R.target 0) (T' := fun _ ↦ 628/1000) (by norm_num) ht.1 le_rfl
      (R.target_integrable 0 ht.1) intervalIntegrable_const
      (fun s hs' ↦ hupper s ⟨hs'.1,by linarith [hs'.2,ht.2]⟩)
    rw [convolution_constant] at hh
    have he := Real.exp_le_exp.mpr (show -(1/4:ℝ) ≤ -t by linarith [ht.2])
    dsimp only [m]
    linarith [exp_quarter_bounds.1]
  obtain ⟨hac,hinc⟩ := expConv_integral (ν := 1) (x₀ := 1/50)
    (by norm_num : (0:ℝ) ≤ 1) (R.target_integrable 0 (by norm_num))
  have hmc : ContinuousOn m (Icc (0:ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hac.continuousOn
  intro t ht
  have hc := (abs_le.mp (R.activity_near_targetConv 0 (fun s hs ↦ hn s hs _) t ht)).2
  rw [hm] at hc
  by_cases htime : t ≤ 1/4
  · linarith [hpre t ⟨ht.1,htime⟩]
  · have hqt : (1/4:ℝ) ≤ t := (not_le.mp htime).le
    have hsub : Icc (1/4:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) ht.2
    have hi : IntervalIntegrable (fun s ↦ R.target 0 s-m s) volume (1/4) t :=
      ((R.target_integrable 0 ht.1).mono_set (by
        rw [uIcc_of_le ht.1,uIcc_of_le hqt]
        exact Icc_subset_Icc (by norm_num) le_rfl)).sub
          ((hmc.mono hsub).intervalIntegrable_of_Icc hqt)
    have hh := barrier_upper_le (b := 0) hqt (fun s ↦ m s-158/1000)
      (fun s ↦ R.target 0 s-m s) (fun _ ↦ 0) (fun _ ↦ 0)
      ((hmc.mono hsub).sub continuousOn_const) hi intervalIntegrable_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) (by
        intro a ha _
        have hh := hinc a t (by linarith [ha.1]) ha.2 ht.2
        simp only [one_mul] at hh
        dsimp only [m]
        linarith) (by
        intro s hs' hw
        have hh := hafter s ⟨hs'.1,hs'.2.trans ht.2⟩
        linarith) (by linarith [hpre (1/4) ⟨by norm_num,le_rfl⟩])
    norm_num at hh
    linarith

set_option maxHeartbeats 800000 in
-- The proof keeps the full native history and both writer banks in one certificate.
/-- All mechanisms continue, the actual first act triggers the switch, the
first loss of positive reserve is exactly one quarter, and gain decreases there. -/
theorem loss_outcomes (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment χ hχ (1/4) (4/5) G hG
      (delayedWorld χ G (1/4) true (fun _ ↦ false) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧ ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧
      E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
      E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (E.supportHistory ω).input t = presentation (if t < 1/4 then 1 else 2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (1/5 < (E.supportHistory ω).target 0 t ↔ t < 1/4)) ∧
      ω ∉ hit E ∧
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 2) ((E.supportHistory ω).state (1/4)) t b|) <
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 1) ((E.supportHistory ω).state (1/4)) t b|) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
          ((E.supportHistory ω).state t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
        |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) := by
  let E := experiment χ hχ (1/4) (4/5) G hG
    (delayedWorld χ G (1/4) true (fun _ ↦ false) measurable_const)
  obtain ⟨good,hm,hp,hg⟩ := finite_event χ hχ (1/4) (4/5) le_rfl G hG
    (fun b ↦ delayedSelect (1/4) true b) (fun b ↦ delayedSelect_measurable (1/4) true b)
    (fun _ ↦ false) measurable_const
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨hgood,hcert⟩ := hg ω hω
  let R := E.supportHistory ω
  have hs : R.state 0 = (start (4/5)).val := actual_start χ hχ _ _ G hG _ ω
  have hd : R.data = (mind χ).drift := rfl
  have hb : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5) (R.state t) :=
    fun t ht ↦ (hcert t ht).1
  have hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000 :=
    fun t ht c ↦ ((hcert t ht).2 c).le
  have hi (t : ℝ) (ht : 0 ≤ t) :
      R.input t = presentation (if t < 1/4 then 1 else 2) := by
    have hh := delayed_input χ hχ G hG (1/4) (by norm_num) true
      (fun _ ↦ false) measurable_const ω hgood t ht
    by_cases h : t < 1/4
    · simpa only [not_le.mpr h,ite_false,Bool.false_eq_true,ite_true,h] using hh
    · simpa only [le_of_not_gt h,ite_true,Bool.false_eq_true,ite_false,h] using hh
  have hu : ∀ t ∈ Icc (0:ℝ) 1, R.input t ∈ inputRange := by
    intro t ht; rw [hi t ht.1]; exact presentation_mem _
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      R.target 0 t ≤ 628/1000 ∧
      (t < 1/4 → 457/785 ≤ R.target 0 t) ∧
      (1/4 ≤ t → R.target 0 t ≤ 1/100) := by
    obtain ⟨hx,hr,hW,_⟩ := box_coefficients (4/5) _ (hb t ht)
    have htarg : R.target 0 t = normalizedTarget 1 (1/20)
        (assembledInputs (mind χ).drift (R.input t) (R.pulse t) (R.state t)) 0 := by
      simp only [PhysicalGlobalData.target,hd,mind,EquationInstance.drift,
        RationalMind.toInstance,data,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    rw [htarg]
    refine ⟨useful_target_upper χ (1/4) _ hx hr hW _ _ (hu t ht) (R.pulse_mem t),?_,?_⟩
    · intro h
      exact useful_target χ (1/4) _ hx hr hW _ _ (hu t ht) (R.pulse_mem t) 0
        (by rw [hi t ht.1]; simp only [ite_eq_left h]; norm_num [presentation])
    · intro h
      exact zero_target χ (1/4) _ hx hr hW _ _ (hu t ht) (R.pulse_mem t) 0
        (by rw [hi t ht.1]; simp only [ite_eq_right (not_lt.mpr h)]; norm_num [presentation])
  refine ⟨hgood,first_act χ hχ G hG _ ω 1,first_focus χ hχ G hG _ ω 1,
    fun t ht ↦ hi t ht.1,?_,?_,actual_loss_gain R χ (1/4) hd hs hb hn hu,hb,hn⟩
  · intro t ht
    by_cases h : t < 1/4
    · exact ⟨fun _ ↦ h,fun _ ↦ by linarith [(hbound t ht).2.1 h]⟩
    · exact ⟨fun hh ↦ False.elim (by linarith [(hbound t ht).2.2 (not_lt.mp h)]),
        fun hh ↦ False.elim (h hh)⟩
  · rw [hit_iff]
    rintro ⟨t,ht,hx⟩
    exact (not_le.mpr (loss_miss R χ hd hs hn (fun t ht ↦ (hbound t ht).1)
      (fun t ht ↦ (hbound t ⟨by linarith [ht.1],ht.2⟩).2.2 ht.1) t ht)) hx

end
end MindFormal.ResponsiveSearch
