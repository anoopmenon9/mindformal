import MindFormal.Run.RefusalRoutes.Native
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Tools.CompanionTransactions.MarketMath

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RefusalRoutes
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The specified acceptance mark in the first actual native V slot.
Competing acts remain terminal outcomes; they are not deleted and searched past. -/
def firstAccepts (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) : Set Ω :=
  {ω | ((r.records H ω a false).val.val 0).2 = Sum.inl w}

omit [Countable J] [IsProbabilityMeasure μ] in
theorem firstAccepts_measurable (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) : MeasurableSet (firstAccepts r H a w) := by
  have hh : Measurable (fun ω ↦ ((r.records H ω a false).val.val 0).2) := by
    have hm := (r.measurable_records H).mono (ℱ.le H) le_rfl
    exact measurable_snd.comp ((measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp
        ((measurable_pi_apply false).comp ((measurable_pi_apply a).comp hm)))))
  exact hh (measurableSet_singleton (Sum.inl w))

omit [Countable J] [IsProbabilityMeasure μ] in
/-- Identification with the real first-hit race, including its release,
awareness/qualification, priority, horizon and original continuing path. -/
theorem firstAccepts_native (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) (ω : Ω) :
    ω ∈ firstAccepts r H a w ↔
      ∃ t, (r.nativeSearch H ω a false 0).event = some (t, w) := by
  change ((r.records H ω a false).val.val 0).2 = Sum.inl w ↔ _
  rw [r.native_record_slot]
  cases he : (r.nativeSearch H ω a false 0).event with
  | none => simp [emptyActionSlot]
  | some p =>
    constructor
    · intro h
      exact ⟨p.1, by cases Sum.inl.inj h; rfl⟩
    · rintro ⟨t, ht⟩
      exact congrArg (fun q : ℝ × Fin (N a) ↦ Sum.inl q.2)
        (Option.some.inj ht)

omit [Countable J] [IsProbabilityMeasure μ] in
theorem competing_terminal (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (w v : Fin (N a)) (different : v ≠ w) :
    Disjoint (firstAccepts r H a v) (firstAccepts r H a w) := by
  rw [Set.disjoint_left]
  intro ω hv hw
  exact different (Sum.inl.inj (hv.symm.trans hw))

/-- Price indexes the actual experiment and protocol; its causal world is
`(E p).receipts`, not a monetary reward inserted into Equation III. -/
def acceptancePrice {Price : Type*}
    (E : Price → NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) (p : Price) : ℝ≥0∞ :=
  μ (firstAccepts (E p).observed H a w)

/-- The distribution boundary belongs to the declared acceptance read at
the declared level. No universal reservation value is postulated. -/
def priceBoundary {Price : Type*} [TopologicalSpace Price]
    (E : Price → NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) (level : ℝ≥0∞) : Set Price :=
  frontier {p | level ≤ acceptancePrice E H a w p}

variable {Mark : Type*} [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  {X : Type*} [MeasurableSpace X]

/-- Public complete-record price/world interface for subsequent market
consumers. The record retains all physical paths, original normal pushes,
literal inputs and both native clocks over the specified actual round. -/
def priceRecordLaw {Price : Type*}
    (E : Price → NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : Price → Round (Ω := Ω) (Mark := Mark)) (p : Price) :
    Measure (OfferRecord A N n V Λ Mark) := μ.map ((D p).record (E p).observed)

/-- The actual full post-response context and the actual next-round
kernel compose to the joint two-round law, with no independent-round reset. -/
theorem complete_context_law
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter) :
    (μ.map (first.context E.observed enter)) ⊗ₘ
        (next.kernel E.observed c (first.context E.observed enter)) =
      μ.map (fun ω ↦ (first.context E.observed enter ω, next.record E.observed ω)) :=
  next.two_round_law E.observed c first he

/-- Marginalization of that actual joint law gives the actual full next
record distribution, not merely a scalar prediction or an assigned label. -/
theorem complete_next_law
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter) :
    next.kernel E.observed c (first.context E.observed enter) ∘ₘ
        μ.map (first.context E.observed enter) = μ.map (next.record E.observed) := by
  have : IsMarkovKernel (next.kernel E.observed c (first.context E.observed enter)) :=
    next.kernel_probability E.observed c _
  rw [← Measure.snd_compProd, complete_context_law E first next c he,
    Measure.snd_map_prodMk (first.measurable_context E.observed he)
      (next.measurable_record E.observed)]

/-- Matched actual complete post-response distributions and actual
conditional continuation kernels give equal next-round record laws.
Equality is only needed almost everywhere under the entering law. -/
theorem matched_next_law
    (E F : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark))
    (c : E.observed.InputCoding) (d : F.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    (context : μ.map (first.context E.observed enter) =
      μ.map (first.context F.observed enter))
    (kernels : next.kernel E.observed c (first.context E.observed enter)
      =ᵐ[μ.map (first.context E.observed enter)]
      next.kernel F.observed d (first.context F.observed enter)) :
    μ.map (next.record E.observed) = μ.map (next.record F.observed) := by
  rw [← complete_next_law E first next c he, ← complete_next_law F first next d he]
  exact (Measure.comp_congr kernels).trans (congrArg (fun ν ↦
    next.kernel F.observed d (first.context F.observed enter) ∘ₘ ν) context)

/-- The entire retained refusal context determines the conditional next
acceptance read. The desired acceptance probability is derived, not supplied. -/
theorem complete_conditional_acceptance
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {refusal : Set (X × OfferRecord A N n V Λ Mark)} (hr : MeasurableSet refusal)
    {accept : Set (OfferRecord A N n V Λ Mark)} (ha : MeasurableSet accept) :
    (∫ x, (next.kernel E.observed c (first.context E.observed enter) x).real accept
        ∂selectedLaw μ (first.context E.observed enter) refusal) =
      μ.real (((first.context E.observed enter) ⁻¹' refusal) ∩
        ((next.record E.observed) ⁻¹' accept)) /
        μ.real ((first.context E.observed enter) ⁻¹' refusal) :=
  next.selected_acceptance E.observed c (first.measurable_context E.observed he) hr ha

end
end MindFormal.CompanionTransactions
