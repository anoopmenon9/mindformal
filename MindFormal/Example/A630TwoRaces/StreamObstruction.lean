import MindFormal.Example.A630TwoRaces.Probability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def raceSnapshot (switched : Bool) : MindState (Fin 3) 2 Unit Unit × (Fin 3 → ℝ) :=
  (raceInitial.val, raceInput switched 0)

theorem race_snapshot_same : raceSnapshot true = raceSnapshot false := by
  simp [raceSnapshot, raceInput]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

abbrev raceOriginal (switched : Bool) := raceExperiment hB hnull
  (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
  (by norm_num : (0 : ℝ) < 100) (21 / 20) switched

abbrev raceOriginalHead (switched : Bool) := raceHeadEvent hB hnull
  (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
  (by norm_num : (0 : ℝ) < 100) (21 / 20) switched

abbrev raceOriginalOrder (switched : Bool) := raceActFirstEvent hB hnull
  (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
  (by norm_num : (0 : ℝ) < 100) (21 / 20) switched

theorem race_constant_obstruction {ω : Ω}
    (G : RacePath hB hnull
      (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
      (by norm_num : (0 : ℝ) < 100) (by norm_num) (21 / 20) false ω) :
    ω ∉ raceOriginalHead hB hnull false ∧ ω ∉ raceOriginalOrder hB hnull false := by
  obtain ⟨F,T,_,hFU,hTL,_,hfocus,hact⟩ := race_strong_native G
  constructor
  · rw [raceHeadEvent_of_hit hB hnull hact]
    decide
  · change ¬ firstQualification _ () false ω < firstQualification _ () true ω
    rw [firstQualification_of_event _ () false 1 ω rfl hact,
      firstQualification_of_event _ () true 1 ω rfl hfocus]
    exact not_lt_of_ge (WithTop.coe_le_coe.mpr (Real.toNNReal_mono (hFU.trans hTL.le)))

theorem race_switched_obstruction {ω : Ω}
    (G : RacePath hB hnull
      (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
      (by norm_num : (0 : ℝ) < 100) (by norm_num) (21 / 20) true ω) :
    ω ∈ raceOriginalHead hB hnull true ∧ ω ∈ raceOriginalOrder hB hnull true := by
  obtain ⟨quiet,T,_,hTU,hact⟩ := race_switched_native G
  constructor
  · exact (raceHeadEvent_of_hit hB hnull hact).mpr rfl
  · change firstQualification _ () false ω < firstQualification _ () true ω
    rw [firstQualification_of_event _ () false 1 ω rfl hact]
    exact (WithTop.coe_le_coe.mpr
      (Real.toNNReal_le_iff_le_coe.mpr (hTU.trans (by norm_num)))).trans_lt quiet

theorem race_stream_probabilities :
    μ.real (raceOriginalHead hB hnull false) ≤ racePrice ∧
    1 - racePrice ≤ μ.real (raceOriginalHead hB hnull true) ∧
    μ.real (raceOriginalOrder hB hnull false) ≤ racePrice ∧
    1 - racePrice ≤ μ.real (raceOriginalOrder hB hnull true) ∧
    1 - 2 * racePrice ≤ μ.real (raceOriginalHead hB hnull true) -
      μ.real (raceOriginalHead hB hnull false) ∧
    1 - 2 * racePrice ≤ μ.real (raceOriginalOrder hB hnull true) -
      μ.real (raceOriginalOrder hB hnull false) ∧ 0 < 1 - 2 * racePrice := by
  obtain ⟨g0,hm0,hp0,hg0⟩ := race_good hB hnull
    (by norm_num : (0 : ℝ) < 100) (by norm_num) (21 / 20) false
  obtain ⟨g1,_,hp1,hg1⟩ := race_good hB hnull
    (by norm_num : (0 : ℝ) < 100) (by norm_num) (21 / 20) true
  have hc : ∀ ω ∈ g0, ω ∉ raceOriginalHead hB hnull false ∧
      ω ∉ raceOriginalOrder hB hnull false :=
    fun ω hω ↦ race_constant_obstruction hB hnull (Classical.choice (hg0 ω hω))
  have hs : ∀ ω ∈ g1, ω ∈ raceOriginalHead hB hnull true ∧
      ω ∈ raceOriginalOrder hB hnull true :=
    fun ω hω ↦ race_switched_obstruction hB hnull (Classical.choice (hg1 ω hω))
  have h0 := race_mass_upper hm0 hp0 (fun ω hω ↦ (hc ω hω).1)
  have h1 := hp1.trans (measureReal_mono (fun ω hω ↦ (hs ω hω).1))
  have ho0 := race_mass_upper hm0 hp0 (fun ω hω ↦ (hc ω hω).2)
  have ho1 := hp1.trans (measureReal_mono (fun ω hω ↦ (hs ω hω).2))
  refine ⟨h0,h1,ho0,ho1,by linarith,by linarith,?_⟩
  linarith [racePrice_small]

theorem race_no_snapshot_evaluation :
    (¬ ∃ evaluate : (MindState (Fin 3) 2 Unit Unit × (Fin 3 → ℝ)) → ℝ,
      ∀ switched, evaluate (raceSnapshot switched) =
        μ.real (raceOriginalHead hB hnull switched)) ∧
    (¬ ∃ evaluate : (MindState (Fin 3) 2 Unit Unit × (Fin 3 → ℝ)) → ℝ,
      ∀ switched, evaluate (raceSnapshot switched) =
        μ.real (raceOriginalOrder hB hnull switched)) := by
  have hp := race_stream_probabilities hB hnull
  constructor
  · rintro ⟨evaluate,he⟩
    have hs := congrArg evaluate race_snapshot_same
    rw [he true,he false] at hs
    linarith [hp.2.2.2.2.1,hp.2.2.2.2.2.2]
  · rintro ⟨evaluate,he⟩
    have hs := congrArg evaluate race_snapshot_same
    rw [he true,he false] at hs
    linarith [hp.2.2.2.2.2.1,hp.2.2.2.2.2.2]

end
end MindFormal.A630TwoRaces
