import MindFormal.Example.A630TwoRaces.Strong
import MindFormal.Example.A630TwoRaces.Weak
import MindFormal.Example.A630TwoRaces.Continuations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def racePrice : ℝ := 36 * Real.exp (-5000)

theorem racePrice_small : 2 * racePrice < 1 := by
  have he := Real.add_one_le_exp (5000 : ℝ)
  rw [racePrice, Real.exp_neg, inv_eq_one_div]
  have hp := Real.exp_pos (5000 : ℝ)
  have hh : (36 : ℝ) * (1 / Real.exp 5000) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ hp]
    linarith
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

theorem race_good {f : ℝ} (hf : 0 < f) (hf100 : f ≤ 100) (bar : ℝ) (switched : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - racePrice ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (RacePath hB hnull
        (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ)) hf hf100 bar switched ω) := by
  obtain ⟨good, hm, hp, hg⟩ := race_event hB hnull
    (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ)) hf hf100 bar switched 1 le_rfl
  refine ⟨good,hm,?_,hg⟩
  norm_num [raceSmall] at hp
  have hh := min_le_right (1 : ℝ) (36 * Real.exp (-5000))
  unfold racePrice
  linarith

theorem race_mass_upper {good E : Set Ω} (hm : MeasurableSet good)
    (hp : 1 - racePrice ≤ μ.real good) (hE : ∀ ω ∈ good, ω ∉ E) :
    μ.real E ≤ racePrice := by
  have hs : E ⊆ goodᶜ := fun ω he hg ↦ hE ω hg he
  have hh := measureReal_mono (μ := μ) hs
  rw [measureReal_compl hm, probReal_univ] at hh
  linarith

def raceHeadEvent {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f)
    (bar : ℝ) (switched : Bool) : Set Ω :=
  {ω | (((raceExperiment hB hnull hn hf bar switched).observed.records 1 ω () false).val.val
    0).2 = Sum.inl (0 : Fin 3)}

theorem raceHeadEvent_measurable {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f)
    (bar : ℝ) (switched : Bool) :
    MeasurableSet (raceHeadEvent hB hnull hn hf bar switched) := by
  let r := (raceExperiment hB hnull hn hf bar switched).observed
  have hm : Measurable fun ω ↦ ((r.records 1 ω () false).val.val 0).2 := by
    have hf' : Measurable fun h : GroupClockHistories Unit (fun _ ↦ 3) ↦
        ((h () false).val.val 0).2 :=
      measurable_snd.comp ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
          (measurable_pi_apply ())))))
    exact hf'.comp ((r.measurable_records 1).mono (ℱ.le _) le_rfl)
  exact hm (measurableSet_singleton _)

theorem raceHeadEvent_of_hit {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f}
    {bar : ℝ} {switched : Bool} {ω : Ω} {t : ℝ} {i : Fin 3}
    (hit : (firstSearch (raceExperiment hB hnull hn hf bar switched).observed
      1 ω () false rfl).event = some (t, i)) :
    ω ∈ raceHeadEvent hB hnull hn hf bar switched ↔ i = 0 := by
  unfold raceHeadEvent
  rw [mem_ofPred_eq, ObservedContinuation.native_record_slot,
    ← firstSearch_event _ 1 ω () false rfl, hit]
  simp

def raceActFirstEvent {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f)
    (bar : ℝ) (switched : Bool) : Set Ω :=
  {ω | firstQualification (raceExperiment hB hnull hn hf bar switched).observed () false ω <
    firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω}

theorem raceActFirstEvent_measurable {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f)
    (bar : ℝ) (switched : Bool) :
    MeasurableSet (raceActFirstEvent hB hnull hn hf bar switched) := by
  exact measurableSet_lt
    (firstQualification_stopping _ () false).measurable'
    (firstQualification_stopping _ () true).measurable'

end
end MindFormal.A630TwoRaces
