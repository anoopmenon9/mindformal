import MindFormal.Run.GroupsWorld.OfferRecord
import MindFormal.Run.GroupsWorld.NativeCodeSpace
set_option linter.style.header false
set_option maxSynthPendingDepth 12

/-! Disintegration of the actual native encounter. The entering history
is the only conditioning variable; the auxiliary receipt code is integrated out. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A J X Mark : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  [MeasurableSpace X] [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {hB : BrownianFiltration μ ℱ B}

def offerKernel (r : NativeContinuation G hB) (L : r.Regulator) (c : r.InputCoding)
    (enter : Ω → X) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) : Kernel X (OfferRecord A N n V Λ Mark) :=
  recordKernel μ enter (r.offerCode L c entry exit marks)
    (decodeOffer c.decode entryBefore deadlineClosed)

theorem offerKernel_probability (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool) :
    IsMarkovKernel (r.offerKernel L c enter entry exit marks entryBefore deadlineClosed) :=
  recordKernel_probability μ _ _ (measurable_decodeOffer c.measurable_decode _ _)

theorem offerKernel_conditional_read (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    (f : OfferRecord A N n V Λ Mark → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦
      f (r.offerRecord L entry exit marks entryBefore deadlineClosed ω)) μ) :
    μ[fun ω ↦ f (r.offerRecord L entry exit marks entryBefore deadlineClosed ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.offerKernel L c enter entry exit marks
        entryBefore deadlineClosed (enter ω) := by
  have hid := r.decodeOffer_identifies L c entry exit marks entryBefore deadlineClosed
  have heq : (fun ω ↦ f (r.offerRecord L entry exit marks entryBefore deadlineClosed ω)) =
      fun ω ↦ f (decodeOffer c.decode entryBefore deadlineClosed
        (r.offerCode L c entry exit marks ω)) := congrArg (fun g ↦ f ∘ g) hid.symm
  rw [heq]
  exact recordKernel_conditional_read μ enter (r.offerCode L c entry exit marks) he
    (r.measurable_offerCode L c ha hb hm)
    (measurable_decodeOffer c.measurable_decode _ _) f hf (heq ▸ hi)

theorem offerKernel_conditional_bounded (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    (f : OfferRecord A N n V Λ Mark → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    μ[fun ω ↦ f (r.offerRecord L entry exit marks entryBefore deadlineClosed ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.offerKernel L c enter entry exit marks
        entryBefore deadlineClosed (enter ω) := by
  apply r.offerKernel_conditional_read L c he ha hb hm entryBefore deadlineClosed f
    hf.stronglyMeasurable
  exact Integrable.of_bound
    (hf.comp (r.measurable_offerRecord L ha hb hm _ _)).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC _)

end
end MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
