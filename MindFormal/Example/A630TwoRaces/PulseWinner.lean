import MindFormal.Example.A630TwoRaces.FocusWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f} {hf100 : f ≤ 100}
  {bar : ℝ} {ω : Ω}
  (G : RacePath hB hnull hn hf hf100 bar false ω)

include G in
theorem race_pulsed_winner {F L U : ℝ} (hF : 0 < F)
    (hit : (firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () true rfl).event =
      some (F, 1)) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ 1)
    (b : Fin 3 → ℝ)
    (hb : ∀ i, normalizedTarget 1 (1 / 10)
      (fun j ↦ (![10, 8, 1] : Fin 3 → ℝ) j + f * (if j = 1 then 1 else 0)) i = b i)
    (w : Fin 3) (hw : w ≠ 2)
    (deadline : 1 / 5 ≤ twoStage 1 (raceTargets w) (b w) F U -
      raceError f false - 6 * (raceSmall : ℝ))
    (before : ∀ t ∈ Icc 0 L, ∀ i, i ≠ 2 →
      twoStage 1 (raceTargets i) (b i) F t + raceError f false +
        6 * (raceSmall : ℝ) < 1 / 5)
    (rivals : ∀ t ∈ Icc 0 U, ∀ i, i ≠ w → i ≠ 2 →
      twoStage 1 (raceTargets i) (b i) F t + raceError f false +
        6 * (raceSmall : ℝ) < 1 / 5) :
    ∃ T, L < T ∧ T ≤ U ∧
      (firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () false rfl).event =
        some (T, w) := by
  have hx (t) (ht : t ∈ Icc (0:ℝ) 1) (i) :=
    abs_le.mp (race_constant_pulse_estimate G hF hit ht raceTargets b rfl hb i)
  have ho (t) (ht : t ∈ Icc (0:ℝ) 1) (i) := abs_le.mp (race_output_offset G t ht i)
  apply prefix_first_window (raceExperiment hB hnull hn hf bar false).observed
    () false 1 ω rfl w hL hLU hU
  · intro _
    have ht : U ∈ Icc (0:ℝ) 1 := ⟨hL.trans hLU,hU⟩
    rw [race_action_guard G U ht w, ite_eq_right hw]
    have := hx U ht w
    have := ho U ht w
    linarith
  · intro t ht _ i
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (hLU.trans hU)⟩
    rw [race_action_guard G t ht1 i]
    by_cases hi : i = 2
    · simp [hi]
    · rw [ite_eq_right hi]
      have := hx t ht1 i
      have := ho t ht1 i
      have := before t ht i hi
      linarith
  · intro t ht _ i hi
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hU⟩
    rw [race_action_guard G t ht1 i]
    by_cases hp : i = 2
    · simp [hp]
    · rw [ite_eq_right hp]
      have := hx t ht1 i
      have := ho t ht1 i
      have := rivals t ht i hi hp
      linarith

include G in
theorem race_constant_quiet
    (hbar : 1 + 3 / 10 + raceError f false + raceEv < bar) :
    (1 : WithTop ℝ≥0) <
      firstQualification (raceExperiment hB hnull hn hf bar false).observed () true ω := by
  by_contra hn'
  have hle := (firstQualification_native_le _ () true 1 ω rfl le_rfl).mp (le_of_not_gt hn')
  let S := firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () true rfl
  cases hit : S.event with
  | none =>
    change firstTime S ≤ _ at hle
    simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at hle
  | some p =>
    have ha := S.attained p.1 p.2 hit
    have hfirst := firstQualification_of_event _ () true 1 ω rfl hit
    have hbound : (p.1.toNNReal : WithTop ℝ≥0) ≤
        firstQualification (raceExperiment hB hnull hn hf bar false).observed () true ω := by
      rw [hfirst]
    have ht : p.1 ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.1⟩
    have hx := (abs_le.mp (race_constant_before_focus G p.1 ht hbound p.2)).2
    have hv := (abs_le.mp (race_attention_offset G p.1 ht p.2)).2
    have hg := ha.2.2
    rw [race_focus_guard G p.1 ht p.2, le_min_iff] at hg
    have hy := hg.2
    generalize hi : p.2 = i at hx hv hy
    fin_cases i <;> norm_num [raceTargets] at hx hv hy <;>
      nlinarith [Real.exp_pos (-p.1)]

end
end MindFormal.A630TwoRaces
