import MindFormal.Run.GroupsWorld.ObservedPrimitive
import MindFormal.Run.GroupsWorld.FiniteComposition
import MindFormal.Run.RefusalRoutes.Selection
import MindFormal.Tools.RefusalRoutes.Comparisons
set_option linter.style.header false
set_option synthInstance.maxSize 256

/-! Two rounds of the same complete native process. Conditioning keeps
the entering history and the entire first response record, including raw
received inputs, all state paths, normal pushes and both native clocks. -/

namespace MindFormal.RefusalRoutes
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {Mark : Type*} [MeasurableSpace Mark]

structure Round where
  entry : Ω → ℝ≥0
  exit : Ω → WithTop ℝ≥0
  marks : Ω → Mark
  entry_measurable : Measurable entry
  exit_measurable : Measurable exit
  marks_measurable : Measurable marks
  entryBefore : Bool
  deadlineClosed : Bool

namespace Round
variable (r : ObservedContinuation μ ℱ A N n V Λ J) (D : Round (Ω := Ω) (Mark := Mark))

def record := r.offerRecord D.entry D.exit D.marks D.entryBefore D.deadlineClosed

theorem measurable_record : Measurable (D.record r) :=
  r.measurable_offerRecord D.entry_measurable D.exit_measurable D.marks_measurable _ _

def context {X : Type*} (enter : Ω → X) (ω : Ω) := (enter ω, D.record r ω)

theorem measurable_context {X : Type*} [MeasurableSpace X] {enter : Ω → X}
    (he : Measurable enter) : Measurable (D.context r enter) :=
  he.prodMk (D.measurable_record r)

variable [IsProbabilityMeasure μ] [StandardBorelSpace Mark] [Nonempty Mark]
  {X : Type*} [MeasurableSpace X]

def kernel (c : r.InputCoding) (enter : Ω → X) :=
  r.offerKernel c enter D.entry D.exit D.marks D.entryBefore D.deadlineClosed

theorem kernel_probability (c : r.InputCoding) (enter : Ω → X) :
    IsMarkovKernel (D.kernel r c enter) :=
  r.offerKernel_probability c enter _ _ _ _ _

theorem selected_acceptance (c : r.InputCoding) {context : Ω → X}
    (hc : Measurable context) {refusal : Set X} (hr : MeasurableSet refusal)
    {accept : Set (OfferRecord A N n V Λ Mark)} (ha : MeasurableSet accept) :
    ∫ x, (D.kernel r c context x).real accept ∂selectedLaw μ context refusal =
      μ.real ((context ⁻¹' refusal) ∩ ((D.record r) ⁻¹' accept)) /
        μ.real (context ⁻¹' refusal) := by
  have h := conditional_selected_read (μ := μ) hc
    (r.measurable_offerCode c D.entry_measurable D.exit_measurable D.marks_measurable)
    (measurable_decodeOffer c.measurable_decode D.entryBefore D.deadlineClosed) hr ha
  rw [r.decodeOffer_identifies c D.entry D.exit D.marks D.entryBefore D.deadlineClosed] at h
  exact h

theorem two_round_law (c : r.InputCoding) (first : Round (Ω := Ω) (Mark := Mark))
    {enter : Ω → X} (he : Measurable enter) :
    (μ.map (first.context r enter)) ⊗ₘ (D.kernel r c (first.context r enter)) =
      μ.map (fun ω ↦ (first.context r enter ω, D.record r ω)) :=
  r.offerKernel_jointlaw c (first.measurable_context r he)
    D.entry_measurable D.exit_measurable D.marks_measurable _ _

end Round

variable [IsProbabilityMeasure μ]

/-- One joint two-round mark coupling bounds BOTH the joint numerator
and the refusal denominator. Marginal one-round comparisons do not supply
the common mismatch event used in this proof. -/
theorem joint_conditional_allowance (actual reference : Ω → Bool × Bool)
    {epsilon : ℝ} (he : 0 ≤ epsilon)
    (hm : μ.real {ω | actual ω ≠ reference ω} ≤ epsilon)
    (hp : epsilon < μ.real {ω | (reference ω).1 = false}) :
    |μ.real {ω | (actual ω).1 = false ∧ (actual ω).2 = true} /
        μ.real {ω | (actual ω).1 = false} -
      μ.real {ω | (reference ω).1 = false ∧ (reference ω).2 = true} /
        μ.real {ω | (reference ω).1 = false}| ≤
      min 1 (2 * epsilon / (μ.real {ω | (reference ω).1 = false} - epsilon)) := by
  apply conditional_ratio measureReal_nonneg
    (measureReal_mono (fun _ h ↦ h.1)) measureReal_nonneg
    (measureReal_mono (fun _ h ↦ h.1)) he hp
  · exact coupled_event_error actual reference {z | z.1 = false ∧ z.2 = true} hm
  · exact coupled_event_error actual reference {z | z.1 = false} hm

end
end MindFormal.RefusalRoutes
