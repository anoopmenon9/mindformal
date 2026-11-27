import MindFormal.Example.A695GamesRoles.NativeInputs
import MindFormal.Example.A695GamesRoles.LearnerNoise
import MindFormal.Run.A678NativeEncounter.NativeContrast

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}
    (L : r.Regulator)

/-- The installed original equations provide this record of a sample
path. It contains no enclosure, favorable event or commitment labels. -/
structure SamplePath (ω : Ω) (a : Fin 2) where
  sharp : SharpPath 7 2 Unit Unit
  data : sharp.data=nativeData a K epsilon he
  state : ∀ t,sharp.state t=(complete L).observed.path a t.toNNReal ω
  input : ∀ t,sharp.input t=(complete L).observed.input t.toNNReal ω a
  driver : ∀ t c,sharp.driver t c=
    CountableScopeRepair.CompleteProjection.coordinateInnovation (complete L) a c t ω
  initial : sharp.state 0=start arm a
  measurable : Measurable sharp.input

theorem sample_paths (H : ℝ≥0) : ∀ᵐ ω ∂μ,∀ a,Nonempty (SamplePath L ω a) := by
  have hh := ae_all_iff.mpr fun a : Fin 2 ↦
    A678NativeEncounter.native_contrast (complete L) (floor_only L) a H
  filter_upwards [hh,r.initial] with ω hG hinit a
  obtain ⟨G,hd,hs,hu,_,hξ,_,hm,_⟩ := hG a
  refine ⟨⟨G,hd,hs,hu,hξ,?_,hm⟩⟩
  rw [hs,Real.toNNReal_zero]
  exact hinit a

variable {L} {ω : Ω} {a : Fin 2} (P : SamplePath L ω a)

theorem SamplePath.stream (H : ℝ≥0) {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    P.sharp.input t=word K epsilon t.toNNReal
      (fun a ↦ actionPast t (r.records H ω a false).val) a := by
  rw [P.input]
  change r.rawInput t.toNNReal ω a=_
  rw [actual_stream t.toNNReal H (by exact_mod_cast (show (t.toNNReal:ℝ) ≤ H from by
    rw [Real.coe_toNNReal t ht.1]; exact ht.2)) ω]
  rw [Real.coe_toNNReal t ht.1]

theorem SamplePath.input_bound (t : ℝ) (i : Fin 7) : P.sharp.input t i ≤ 128 := by
  rw [P.input]
  change r.rawInput t.toNNReal ω a i ≤ _
  rw [actual_stream t.toNNReal t.toNNReal le_rfl ω]
  exact (word_bounds K hK epsilon t.toNNReal _ a i).2

theorem SamplePath.reward_bound (t : ℝ) (b : Fin 2) :
    reward K (P.sharp.input t) b ∈ Icc (0:ℝ) 28 := by
  rw [P.input]
  change reward K (r.rawInput t.toNNReal ω a) b ∈ _
  rw [actual_stream t.toNNReal t.toNNReal le_rfl ω,word_reward K hK]
  exact delivered_bounds _ _ _ _ _

theorem SamplePath.reward_integrable (b : Fin 2) (s t : ℝ) :
    IntervalIntegrable (fun r ↦ reward K (P.sharp.input r) b) volume s t :=
  Learner.reward_integrable P.sharp K P.measurable P.reward_bound b s t

end
end MindFormal.A695GamesRoles.Learner
