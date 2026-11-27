import MindFormal.Example.A630TwoRaces.PulseWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def raceReference (switched : Bool) (t : ℝ) (i : Fin 3) : ℝ :=
  twoStage 1 (raceTargets i)
    (if switched then raceSwitchedTargets i else raceTargets i) (1 / 100) t

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f} {hf100 : f ≤ 100}
  {bar : ℝ} {switched : Bool} {ω : Ω}
  (G : RacePath hB hnull hn hf hf100 bar switched ω)

include G in
theorem race_no_focus
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      raceReference switched t i + (if i = 1 then 1 else 0) +
        raceError f switched + raceEv < bar) :
    (1 : WithTop ℝ≥0) <
      firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω := by
  by_contra hn'
  have hle := (firstQualification_native_le _ () true 1 ω rfl le_rfl).mp
    (le_of_not_gt hn')
  let S := firstSearch (raceExperiment hB hnull hn hf bar switched).observed 1 ω () true rfl
  cases hit : S.event with
  | none =>
    change firstTime S ≤ _ at hle
    simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at hle
  | some p =>
    have ha := S.attained p.1 p.2 hit
    have hfirst := firstQualification_of_event _ () true 1 ω rfl hit
    have hbound : (p.1.toNNReal : WithTop ℝ≥0) ≤
        firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω := by
      rw [hfirst]
    have ht : p.1 ∈ Icc (0 : ℝ) 1 := ⟨ha.1,ha.2.1⟩
    have hx := (abs_le.mp (race_before_focus G p.1 ht hbound p.2)).2
    have hv := (abs_le.mp (race_attention_offset G p.1 ht p.2)).2
    have hg := ha.2.2
    rw [race_focus_guard G p.1 ht p.2, le_min_iff] at hg
    have hb := bound p.1 ht p.2
    change twoStage _ _ _ _ _ + _ + _ + _ < _ at hb
    linarith [hg.2]

include G in
theorem race_unfocused_winner
    (quiet : (1 : WithTop ℝ≥0) <
      firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω)
    {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ 1)
    (w : Fin 3) (hw : w ≠ 2)
    (deadline : 1 / 5 ≤ raceReference switched U w -
      raceError f switched - 6 * (raceSmall : ℝ))
    (before : ∀ t ∈ Icc 0 L, ∀ i, i ≠ 2 →
      raceReference switched t i + raceError f switched +
        6 * (raceSmall : ℝ) < 1 / 5)
    (rivals : ∀ t ∈ Icc 0 U, ∀ i, i ≠ w → i ≠ 2 →
      raceReference switched t i + raceError f switched +
        6 * (raceSmall : ℝ) < 1 / 5) :
    ∃ T, L < T ∧ T ≤ U ∧
      (firstSearch (raceExperiment hB hnull hn hf bar switched).observed 1 ω () false rfl).event =
        some (T, w) := by
  have hx (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) := abs_le.mp
    (race_before_focus G t ht ((WithTop.coe_le_coe.mpr
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans quiet.le) i)
  have ho (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) := abs_le.mp (race_output_offset G t ht i)
  apply prefix_first_window (raceExperiment hB hnull hn hf bar switched).observed
    () false 1 ω rfl w hL hLU hU
  · intro _
    have ht : U ∈ Icc (0 : ℝ) 1 := ⟨hL.trans hLU,hU⟩
    rw [race_action_guard G U ht w, ite_eq_right hw]
    have := hx U ht w
    have := ho U ht w
    change 1 / 5 ≤ twoStage _ _ _ _ _ - _ - _ at deadline
    linarith
  · intro t ht _ i
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans (hLU.trans hU)⟩
    rw [race_action_guard G t ht1 i]
    by_cases hi : i = 2
    · simp [hi]
    · rw [ite_eq_right hi]
      have := hx t ht1 i
      have := ho t ht1 i
      have hb := before t ht i hi
      change twoStage _ _ _ _ _ + _ + _ < _ at hb
      linarith
  · intro t ht _ i hi
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hU⟩
    rw [race_action_guard G t ht1 i]
    by_cases hp : i = 2
    · simp [hp]
    · rw [ite_eq_right hp]
      have := hx t ht1 i
      have := ho t ht1 i
      have hb := rivals t ht i hi hp
      change twoStage _ _ _ _ _ + _ + _ < _ at hb
      linarith

end
end MindFormal.A630TwoRaces
