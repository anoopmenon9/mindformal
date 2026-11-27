import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionRestart
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem questionCue_ne_off (b : Bool) (k : Contents)
    (hk : k = rival ∨ k = promptOne ∨ k = promptTwo) : k≠questionCue b := by
  rcases hk with rfl | rfl | rfl <;> cases b <;>
    norm_num [questionCue,cue,source,rival,promptOne,promptTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "q" => questionCue sourceQuery

theorem question_prefix_enclosure
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (H : ℝ) (hH : H ∈ Ico delay 100) :
    ∀ t ∈ Icc delay H,
      (ℛ).x t q < 8/25 ∧
      ∀ i, background i → i≠q → questionRaw s hs G hG use sourceQuery high ω t i < 0 := by
  let I := Option {i : Contents // background i ∧ i≠q}
  let f : I → ℝ → ℝ := fun c t ↦ match c with
    | none => (ℛ).x t q-8/25
    | some i => questionRaw s hs G hG use sourceQuery high ω t i
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hbnum : 17*innovationAllowance < (1/1000 : ℝ) := by
    norm_num [innovationAllowance,epsilon]
  have hinitSmall (i : Contents) (hi : background i) : (ℛ).x delay i ≤ 16*innovationAllowance := by
    have hh := delay_background_entry s hs G hG use sourceQuery high ω hω hb i hi
    linarith [allowance_pos]
  have hh := strict_enclosure_from f (by
    intro c
    cases c with
    | none =>
      change Continuous (fun t ↦ (ℛ).x t q-8/25)
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    | some i => exact questionRaw_continuous s hs G hG use sourceQuery high ω i)
    (by
      intro c
      cases c with
      | none =>
        change (ℛ).x delay q-8/25 < 0
        linarith [hinitSmall q (questionCue_background sourceQuery)]
      | some i =>
        exact question_off_background_raw s hs G hG use sourceQuery high ω hω hb delay
          ⟨le_rfl,(by norm_num [delay,questionLength,epsilon])⟩ i i.property.1 i.property.2
          (by linarith [hinitSmall cue (by norm_num [background,cue,event,original,replacement])])
          (by
            intro k hk
            apply hinitSmall
            rcases hk with rfl | rfl | rfl <;>
              norm_num [background,rival,promptOne,promptTwo,event,original,replacement]))
    (by
      intro t ht hpre c
      have ht100 : t<100 := ht.2.trans_lt hH.2
      have hsmall (u : ℝ) (hu : u ∈ Icc delay t) (k : Contents)
          (hk : background k) (hkq : k≠q) : (ℛ).x u k ≤ 16*innovationAllowance := by
        have hh := question_background_restart s hs G hG use sourceQuery high ω hω hb u
          ⟨hu.1,hu.2.trans_lt ht100⟩ (by
            intro v hv j hj hjq
            exact hpre v ⟨hv.1,hv.2.trans hu.2⟩ (some ⟨j,hj,hjq⟩)) k hk hkq
        linarith [allowance_pos]
      have hcue : (ℛ).x t cue ≤ 8/25 := by
        by_cases hcq : cue=q
        · rw [hcq]
          have hp := hpre t ⟨ht.1,le_rfl⟩ none
          change (ℛ).x t q-8/25 ≤ 0 at hp
          linarith
        · have hp := hsmall t ⟨ht.1,le_rfl⟩ cue
            (by norm_num [background,cue,event,original,replacement]) hcq
          linarith
      cases c with
      | some i =>
        exact question_off_background_raw s hs G hG use sourceQuery high ω hω hb t
          ⟨ht.1,ht100.le⟩ i i.property.1 i.property.2 hcue (by
            intro k hk
            apply hsmall t ⟨ht.1,le_rfl⟩ k
            · rcases hk with rfl | rfl | rfl <;>
                norm_num [background,rival,promptOne,promptTwo,event,original,replacement]
            · exact questionCue_ne_off sourceQuery k hk)
      | none =>
        have htarget (u : ℝ) (hu : u ∈ Ioc delay t) : (ℛ).target q u ≤ 63/200 := by
          let J := questionJ s hs G hG use sourceQuery high ω u
          have hJ : J=transformed s hs G hG use sourceQuery high ω u := by
            funext i
            exact questionJ_actual s hs G hG use sourceQuery high ω hω hb u
              ⟨hu.1.le,hu.2.trans_lt ht100⟩ i
          rw [target_read,← hJ]
          apply question_cue_target_upper J q (questionCue_background sourceQuery)
          · intro i
            exact le_max_right _ _
          · intro i hi hiq
            apply max_eq_right
            exact hpre u ⟨hu.1.le,hu.2⟩ (some ⟨i,hi,hiq⟩)
          · exact question_event_J_lower s hs G hG use sourceQuery high ω hω hb u
              ⟨hu.1.le,(hu.2.trans_lt ht100).le⟩ (hsmall u ⟨hu.1.le,hu.2⟩)
          · exact (question_query_bounds s hs G hG use sourceQuery high ω hω hb u
              ⟨hu.1.le,(hu.2.trans_lt ht100).le⟩).2
        have hx := (ℛ).activity_from_bounds q hD0 ht.1 (lo:=0) (hi:=63/200)
          (b:=2*innovationAllowance) (by norm_num) (by norm_num) (by norm_num)
          (by positivity [allowance_pos])
          (fun u hu ↦ ⟨((ℛ).target_bounds q u).1,htarget u hu⟩) (by
            intro u hu
            have htH : t ≤ horizon := ht100.le.trans (by norm_num [horizon])
            exact (abs_sub _ _).trans (by
              linarith [hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) (.inr
                (.inl q)),
                hb delay.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (ht.1.trans htH)) (.inr (.inl
                  q))]))
        have he : referenceActivity (ℛ).data.activity.ν (63/200) ((ℛ).x delay q) (t-delay) ≤
          63/200 := by
          have hz := hinitSmall q (questionCue_background sourceQuery)
          have hm : ((ℛ).x delay q-63/200)*Real.exp (-(ℛ).data.activity.ν*(t-delay)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
          unfold referenceActivity
          linarith
        change (ℛ).x t q-8/25 < 0
        have hxhi := hx.2
        change (ℛ).x t q ≤ referenceActivity (ℛ).data.activity.ν (63/200)
          ((ℛ).x delay q) (t-delay)+2*(2*innovationAllowance) at hxhi
        linarith)
  intro t ht
  have hz := hh t ht none
  change (ℛ).x t q-8/25 < 0 at hz
  exact ⟨by linarith,fun i hi hiq ↦ hh t ht (some ⟨i,hi,hiq⟩)⟩

theorem question_closed_activity_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc delay 100, (ℛ).x t q ≤ 8/25 ∧
      ∀ i, background i → i≠q → (ℛ).x t i ≤ 16*innovationAllowance := by
  have hD100 : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hc (i : Contents) : Continuous (fun t ↦ (ℛ).x t i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hz : ∀ u ∈ Ico delay 100, (ℛ).x u q ≤ 8/25 := by
    intro u hu
    exact (question_prefix_enclosure s hs G hG use sourceQuery high ω hω hb u hu u
      ⟨hu.1,le_rfl⟩).1.le
  have hcueClosed : Icc delay 100 ⊆ {u | (ℛ).x u q ≤ 8/25} := by
    have hh := closure_minimal hz (isClosed_le (hc q) continuous_const)
    rwa [closure_Ico hD100.ne] at hh
  have hsmall (i : Contents) (hi : background i) (hiq : i≠q) :
      Icc delay 100 ⊆ {u | (ℛ).x u i ≤ 16*innovationAllowance} := by
    have hp : Ico delay 100 ⊆ {u | (ℛ).x u i ≤ 16*innovationAllowance} := by
      intro u hu
      have hpre := question_prefix_enclosure s hs G hG use sourceQuery high ω hω hb u hu
      have hh := question_background_restart s hs G hG use sourceQuery high ω hω hb u hu
        (fun v hv k hk hkq ↦ (hpre v hv).2 k hk hkq |>.le) i hi hiq
      change (ℛ).x u i ≤ 16*innovationAllowance
      linarith [allowance_pos]
    have hh := closure_minimal hp (isClosed_le (hc i) continuous_const)
    rwa [closure_Ico hD100.ne] at hh
  exact fun t ht ↦ ⟨hcueClosed ht,fun i hi hiq ↦ hsmall i hi hiq ht⟩

theorem question_closed_off_raw
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i) (hiq : i ≠ q) :
    questionRaw s hs G hG use sourceQuery high ω t i < 0 := by
  have hh := question_closed_activity_bounds s hs G hG use sourceQuery high ω hω hb t ht
  have hbnum : 16*innovationAllowance < (8/25 : ℝ) := by norm_num [innovationAllowance,epsilon]
  apply question_off_background_raw s hs G hG use sourceQuery high ω hω hb t ht i hi hiq
  · by_cases hcq : cue=q
    · simpa only [hcq] using hh.1
    · exact (hh.2 cue (by norm_num [background,cue,event,original,replacement]) hcq).trans hbnum.le
  · intro k hk
    apply hh.2 k
    · rcases hk with rfl | rfl | rfl <;>
        norm_num [background,rival,promptOne,promptTwo,event,original,replacement]
    · exact questionCue_ne_off sourceQuery k hk

end
end MindFormal.RetellingSeparation.Symmetric
