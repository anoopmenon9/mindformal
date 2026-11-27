import MindFormal.Run.A907OutputSupport.Support
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The printed Scope of 06.13, unfiltered. The world reads its primitive
randomness `ζ` as revealed: by a filtration of `ζ`'s information that the
experiment knows, for which the world's response is progressive. The value
drivers, as one vector, are independent of the start, the world's randomness,
the activity drivers and every other source taken together. Nothing is asked of
what else the experiment knows at a time. -/

namespace MindFormal.A920UnfilteredScope
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators Matrix

universe uZ

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- **The printed Scope of 06.13** for member `a` of the world `E`, with the joint
independence of the value drivers in its printed, unfiltered form. -/
structure PrintedScope (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) where
  floor : A674GeneralNoise.FloorOnly E
  Z : Type uZ
  [measZ : MeasurableSpace Z]
  ζ : Ω → Z
  ζ_measurable : Measurable ζ
  Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N
  Φ_measurable : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
    Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2
  emit : ∀ t h ω, E.receipts.emit t h ω = Φ t h (ζ ω)
  bounded : ∀ᵐ ω ∂μ, ∀ h : ActionHistories A N, ∀ T : ℝ≥0, ∃ U : ℝ, ∀ t ≤ T,
    ‖Φ t (fun b ↦ actionPast t (h b).val) (ζ ω)‖ ≤ U
  reveal : Filtration ℝ≥0 mΩ
  reveal_le : ∀ t, reveal t ≤ ℱ t
  reveal_world : ∀ t, reveal t ≤ MeasurableSpace.comap ζ inferInstance
  progressive : ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Iic t)).prod
    ((inferInstance : MeasurableSpace (ActionHistories A N)).prod (reveal t))]
    (fun p : Iic t × (ActionHistories A N × Ω) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) (ζ p.2.2))
  σx : Fin (N a) → J → ℝ
  activity_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inl i)) j = σx i j
  Jv : Finset J
  σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ
  value_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j
  value_drivers : ∀ i j, j ∉ Jv → σv i j = 0
  posDef : (σv * σv.transpose).PosDef
  independent : Indep (MeasurableSpace.comap (fun ω (p : Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance)
    (MeasurableSpace.comap (A759CompleteRestart.entering E.observed) inferInstance ⊔
      MeasurableSpace.comap ζ inferInstance ⊔
      MeasurableSpace.comap (fun ω (p : A907OutputSupport.activityDrivers σx × ℝ≥0) ↦ B p.1 p.2 ω)
        inferInstance ⊔
      MeasurableSpace.comap (fun ω (p : {j // j ∉ Jv} × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance) μ
  c : ℝ
  ℓ : Fin (n a) → V a → ℝ
  c_nonneg : 0 ≤ c
  ℓ_ne : ℓ ≠ 0
  output : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ
  start : ∀ᵐ ω ∂μ, ∀ i, (E.observed.member a).reads.outputs i = true →
    c * mindActivity (E.observed.path a 0 ω) i +
      ∑ b, ∑ τ, ℓ b τ * mindValue (E.observed.path a 0 ω) i b τ <
        (E.observed.member a).reads.actionBar

/-- Every robust refractory-compatible word, and silence, has positive probability. -/
def WordSupport (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) : Prop :=
  ∀ (H : ℝ≥0) (m : ℕ) (word : Fin m → Fin (N a)),
    (∀ k, (E.observed.member a).reads.outputs (word k) = true) →
    ∀ (L U s : Fin m → ℝ), (∀ k, L k < s k) → (∀ k, s k < U k) → (∀ k, s k < H) →
    (∀ k k', k < k' → s k + (E.observed.member a).pause false < s k') →
    (∀ k : Fin m, (k : ℕ) = 0 →
      0 < μ {ω | ((E.observed.release a ω false : ℝ≥0) : ℝ) < s k}) →
    0 < μ (A907OutputSupport.wordCell E a H word L U)

end
end MindFormal.A920UnfilteredScope
