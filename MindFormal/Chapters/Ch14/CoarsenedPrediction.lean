import MindFormal.Chapters.Ch14.SuffixTests
import MindFormal.Example.ValueWitnesses.ResponseBanks
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option linter.style.header false

namespace MindFormal.CoarsenedPrediction
noncomputable section
open Set MeasureTheory Module
open scoped NNReal

def discard {N : ℕ} (_ : Bool → ℕ → ActionSlot (Fin N)) : Unit := ()

theorem unit_word (w : List Unit) : List.replicate w.length () = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    simpa only [List.length_cons, List.replicate_succ] using congrArg (List.cons ()) ih

theorem one_predictive_dimension :
    Module.finrank ℝ (SuffixTests.space (fun (_ : Fin 2) (_ : List Unit) ↦ (1 : ℝ))) = 1 := by
  have hs : SuffixTests.space (fun (_ : Fin 2) (_ : List Unit) ↦ (1 : ℝ)) =
      Submodule.span ℝ ({fun _ : List Unit ↦ (1 : ℝ)} : Set (List Unit → ℝ)) := by
    unfold SuffixTests.space
    congr 1
    ext f
    constructor
    · rintro ⟨⟨c,w⟩,rfl⟩
      rfl
    · rintro rfl
      exact ⟨(0,[]),rfl⟩
  rw [hs]
  apply finrank_span_singleton
  intro hz
  have hh := congrFun hz []
  norm_num at hh

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_discard (E : StateExperiment Ω 2 2 Unit Unit
    ValueWitnesses.ResponseBanks.Coord) (H : ℝ≥0) :
    (E.ground.μ.map (fun ω ↦ fun c k ↦ E.supportRecord H c k ω)).map discard =
      Measure.dirac () := by
  let := E.ground.probability
  have hm : Measurable (fun ω ↦ fun c k ↦ E.supportRecord H c k ω) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval (E.support_record_measurable H c)
  change (E.ground.μ.map (fun ω ↦ fun c k ↦ E.supportRecord H c k ω)).map
    (fun _ ↦ ()) = _
  rw [Measure.map_const]
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ, one_smul]

/-- Actual probabilities of finite words after the one-symbol read. -/
theorem native_words (E : StateExperiment Ω 2 2 Unit Unit
    ValueWitnesses.ResponseBanks.Coord) (H : ℝ≥0) :
    ∀ w : List Unit, E.ground.μ.real {ω |
      List.replicate w.length (discard (fun c k ↦ E.supportRecord H c k ω)) = w} = 1 := by
  let := E.ground.probability
  intro w
  have he : {ω | List.replicate w.length
      (discard (fun c k ↦ E.supportRecord H c k ω)) = w} = Set.univ := by
    ext ω
    simp only [discard, unit_word, Set.mem_ofPred_eq, Set.mem_univ]
  rw [he]
  simp [Measure.real]

theorem compatible_discard (G : EquationGround Ω ValueWitnesses.ResponseBanks.Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    InstanceAdmission (ValueWitnesses.ResponseBanks.mind false) ∧
    ((ValueWitnesses.ResponseBanks.experiment false G hG H).ground.μ.map
      (fun ω ↦ fun c k ↦
        (ValueWitnesses.ResponseBanks.experiment false G hG H).supportRecord H c k ω)).map
          discard = Measure.dirac () ∧
    (∀ w : List Unit, G.μ.real {ω | List.replicate w.length
      (discard (fun c k ↦
        (ValueWitnesses.ResponseBanks.experiment false G hG H).supportRecord H c k ω)) = w} = 1) ∧
    Module.finrank ℝ (SuffixTests.space (fun (_ : Fin 2) (_ : List Unit) ↦ (1 : ℝ))) = 1 ∧
    Fintype.card (Fin 2) = 2 := by
  exact ⟨ValueWitnesses.ResponseBanks.admitted false,
    native_discard _ H, native_words (ValueWitnesses.ResponseBanks.experiment false G hG H) H,
    one_predictive_dimension, rfl⟩

end
end MindFormal.CoarsenedPrediction
