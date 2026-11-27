import MindFormal.Run.A907OutputSupport.Stream
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The corrected Scope of 06.13 for one acting member of one legal world,
bundled: the causal world `u = Φ(t, ζ, h)`, constant activity loadings, the
positive-definite value loading on a finite set of value drivers jointly
independent of the world's randomness, the activity drivers and the start,
affine output scores and a strictly subthreshold start. Under it every robust
word and silence has positive probability. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators Matrix

universe uZ uΩ

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- **The corrected Scope of 06.13** for member `a` of the world `E`. Each
field is a hypothesis of `native_output_support`. -/
structure OutputScope (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) where
  rightContinuous : ℱ.IsRightContinuous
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
  σx : Fin (N a) → J → ℝ
  activity_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inl i)) j = σx i j
  Jv : Finset J
  σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ
  value_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j
  value_drivers : ∀ i j, j ∉ Jv → σv i j = 0
  posDef : (σv * σv.transpose).PosDef
  joint : ∀ s, Indep (ℱ s ⊔ worldEnv ζ B σx) (incrementsAfter (fun j : Jv ↦ B j) s) μ
  c : ℝ
  ℓ : Fin (n a) → V a → ℝ
  c_nonneg : 0 ≤ c
  ℓ_ne : ℓ ≠ 0
  output : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ
  start : ∀ᵐ ω ∂μ, ∀ i, (E.observed.member a).reads.outputs i = true →
    c * mindActivity (E.observed.path a 0 ω) i +
      ∑ b, ∑ τ, ℓ b τ * mindValue (E.observed.path a 0 ω) i b τ <
        (E.observed.member a).reads.actionBar

namespace OutputScope
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}

/-- Every robust refractory-compatible word has positive probability. -/
theorem word_support (S : OutputScope.{uZ} E a) (H : ℝ≥0) (m : ℕ) (word : Fin m → Fin (N a))
    (hword : ∀ k, (E.observed.member a).reads.outputs (word k) = true)
    (L U s : Fin m → ℝ) (hLs : ∀ k, L k < s k) (hsU : ∀ k, s k < U k) (hsH : ∀ k, s k < H)
    (hsep : ∀ k k', k < k' → s k + (E.observed.member a).pause false < s k')
    (hrel : ∀ k : Fin m, (k : ℕ) = 0 →
      0 < μ {ω | ((E.observed.release a ω false : ℝ≥0) : ℝ) < s k}) :
    0 < μ (wordCell E a H word L U) := by
  have := S.rightContinuous
  let := S.measZ
  exact native_output_support E S.floor a S.ζ S.ζ_measurable S.Φ S.Φ_measurable S.emit S.bounded
    S.σx S.activity_loading S.Jv S.σv S.value_loading S.value_drivers S.posDef S.joint S.c S.ℓ
    S.c_nonneg S.ℓ_ne S.output S.start H m word hword L U s hLs hsU hsH hsep hrel

/-- Silence to any horizon has positive probability. -/
theorem silence (S : OutputScope.{uZ} E a) (H : ℝ≥0) :
    0 < μ {ω | ∀ k, (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a))} := by
  have h := S.word_support H 0 Fin.elim0 (fun k ↦ k.elim0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
  refine h.trans_le (measure_mono fun ω hω k ↦ ?_)
  exact hω.2 k (Nat.zero_le k)

end OutputScope

omit [Fintype J] in
theorem silence_measurable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) :
    MeasurableSet {ω | ∀ k, (E.observed.records H ω a false).val.val k =
      emptyActionSlot (Fin (N a))} := by
  have hm := nativeWordCell_measurable E.observed H a false 0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 0)
  have he : {ω | nativeWordCell E.observed H a false 0 Fin.elim0 (fun _ ↦ 0) (fun _ ↦ 0) ω} =
      {ω | ∀ k, (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a))} := by
    ext ω
    simp [nativeWordCell]
  rw [← he]
  exact ℱ.le H _ hm

/-- One legal world: a probability space, its filtration and sources, and a
complete native experiment on them. -/
structure NativeWorld (A J : Type*) [Fintype A] [Countable J] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] where
  Ω : Type uΩ
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  ℱ : Filtration ℝ≥0 mΩ
  B : J → ℝ≥0 → Ω → ℝ
  hB : BrownianFiltration μ ℱ B
  E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB

attribute [instance] NativeWorld.mΩ NativeWorld.prob

end
end MindFormal.A907OutputSupport
