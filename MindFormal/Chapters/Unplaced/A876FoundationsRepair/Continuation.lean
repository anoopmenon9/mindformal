import MindFormal.Run.A876FoundationsRepair.NativeContinuation
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 04.3.5: shared complete native data comprise all admitted coefficients
and original loading, entering physical state, both releases, live pulses,
fixed reads/ties and the causal world's conditional exogenous realization.
The native constructor exists; event-by-event uniqueness is derived for all
its qualified own-feedback continuations and glued to every finite time.
Every II/III/D4 write over every subinterval agrees, with no P.unique field. -/
@[clause "04.3" 5]
theorem result_04_3_5_L877 (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : NativeContinuation G hB, ∀ r' : NativeContinuation G hB,
      ∀ᵐ ω ∂μ,
        (∀ a t, r.path a t ω = r'.path a t ω) ∧
        (∀ H a, r.records H ω a = r'.records H ω a) ∧
        ∀ a s t c, r.path a t ω c - r.path a s ω c =
          r'.path a t ω c - r'.path a s ω c :=
  exists_unique_native_continuation G hB hnull

/-- 07.5.2: two histories with the same complete causal continuation data
are placed on the same primitive group and original Brownian ground.
Native input/start localization, zero-floor physical uniqueness and the
finite event induction derive both clock records and all coordinate writes.
No moment, uniform raw-input bound or supplied complete record is required. -/
@[clause "07.5" 2]
theorem result_07_5_2_L877 {G : PrimitiveGroup μ ℱ A N n V Λ J}
    (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ,
      (∀ a t, r.path a t ω = r'.path a t ω) ∧
      (∀ H a, r.records H ω a = r'.records H ω a) ∧
      ∀ a s t c, r.path a t ω c - r.path a s ω c =
        r'.path a t ω c - r'.path a s ω c :=
  native_complete_equality r r' hnull

end
end MindFormal.A876FoundationsRepair
