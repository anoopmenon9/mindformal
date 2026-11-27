import MindFormal.Example.CompanionExchange.MeanSupportRanks
import MindFormal.Example.CompanionExchange.MeanSupportConditions
import MindFormal.Run.CompanionExchange.IndependentValues

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Coord → ℝ≥0 → Ω → ℝ}

structure NativeMeanSupportOutcome (singular : Bool) (hB : BrownianFiltration μ ℱ B)
    (r : PrimitiveGroup.NativeContinuation (group singular) hB) (H : ℝ≥0) : Prop where
  statistics : ValueStatistics μ (nativeLoading singular)
    (nativeMeanClock hB H) (nativeValues r H)
  covariance_rank : (covarianceMatrix μ (nativeValues r H)).rank = if singular then 1 else 2
  support : (μ.map (nativeValues r H)).support =
    if singular then {z : Fin 2 → ℝ | z 0 = z 1} else univ

/-- A global admitted native experiment, not an assumed Gaussian path.
Both endogenous clocks, original innovations and full II/III/D4 belong
to r and its regulator. The actual sharp equations are exposed as well.
Activity and relation noise remain positive; the value writer is a
nonzero drift function and every value coordinate satisfies C2. -/
def NativeMeanSupportFamily (singular : Bool) (hB : BrownianFiltration μ ℱ B) : Prop :=
  InstanceAdmission (mind singular) ∧
    (∀ z : InstanceArguments 1 2 Unit Unit,
      (mind singular).amplitude z (.inr (.inl 0)) (.inr (.inl 0)) = 1 ∧
        (mind singular).amplitude z (.inl (0,0)) (.inl (0,0)) = 1) ∧
    (∀ z d, ∃ j, (mind singular).amplitude z (valueIndex d) j ≠ 0) ∧
    (mind singular).η = (fun _ ↦ 1) ∧
    (∀ u, (mind singular).delivery u = 0) ∧
    assembledDrift (mind singular).drift 0 0 learningState (valueIndex 0) ≠ 0 ∧
    ∃ r : PrimitiveGroup.NativeContinuation (group singular) hB, ∃ _L : r.Regulator,
      (∀ H : ℝ≥0, 0 < H → NativeMeanSupportOutcome singular hB r H) ∧
        ∀ᵐ ω ∂μ, ∃ P : SharpPath 1 2 Unit Unit,
          P.data = (mind singular).drift ∧
          (∀ t, P.state t = r.path () t.toNNReal ω) ∧
          (∀ t, P.input t = 0) ∧ P.state 0 = start.val

theorem native_mean_support_family (singular : Bool) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    NativeMeanSupportFamily singular hB := by
  obtain ⟨r, ⟨L⟩⟩ := global_exists singular hB hnull
  refine ⟨admitted singular, positive_subsystem_noise singular, value_C2 singular,
    equal_learning singular, zero_delivery singular, writer_nonzero singular,
    r, L, ?_, native_sharp L⟩
  intro H hH
  refine ⟨native_values_statistics L hH, ?_, ?_⟩
  · cases singular
    · exact full_covariance_rank L hH
    · exact singular_covariance_rank L hH
  · rw [(native_values_statistics L hH).support]
    cases singular
    · exact full_loading_range
    · exact singular_loading_range

/-- The universal independent-subsystem calculation and both actual
global native witnesses are delivered together. Their subsystem and
mean clock are identical; their covariance ranks are two and one. -/
def MeanSupportFamily (hB : BrownianFiltration μ ℱ B) : Prop :=
  IndependentValuePrinciple μ ℱ ∧
    NativeMeanSupportFamily false hB ∧ NativeMeanSupportFamily true hB

theorem mean_support_family (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : MeanSupportFamily hB :=
  ⟨independent_value_principle, native_mean_support_family false hB hnull,
    native_mean_support_family true hB hnull⟩

end
end MindFormal.CompanionExchange.MeanSupport
