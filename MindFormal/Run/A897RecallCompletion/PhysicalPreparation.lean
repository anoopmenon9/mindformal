import MindFormal.Run.A897RecallCompletion.AcquiredInputs
import MindFormal.Run.A897RecallCompletion.FocusPreparation
import MindFormal.Run.A897RecallCompletion.LiteralCutoffs
import MindFormal.Run.A897RecallCompletion.IncomingPreparation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! A physical preparation adapter: original III credit and innovation,
full numerator errors, derived IV pulses and interval suppression imply
the native list read budget. This is an untagged intermediate: its explicit
pointwise pulse cover is stronger than a half-open pulse ending at the phase
endpoint; the printed maintenance/useful-link comparisons must still supply
the coefficient envelopes and the appropriate endpoint treatment. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open GivenCompleteHistory GivenHistoryDynamics A881RecallReports
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A coefficient interval and its actual-state anchor pay an exclusion
at one eligible output time. Neither a V event nor its absence is supplied. -/
structure SuppressionPreparation (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ) where
  anchor : ℝ
  upper : ℝ
  targetUpper : ℝ
  noise : ℝ
  anchor_nonnegative : 0 ≤ anchor
  before : anchor ≤ t
  within : t ≤ 32
  noise_nonnegative : 0 ≤ noise
  initial : activityPath E a i ω anchor ≤ upper
  targets : ∀ u ∈ Icc anchor t, targetPath E a i ω u ≤ targetUpper
  innovations : ∀ u ∈ Icc anchor t,
    |innovationPath E a i ω u - innovationPath E a i ω anchor| ≤ noise
  price : Real.exp (-(E.observed.member a).activity.ν * (t - anchor)) * upper +
    targetUpper * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - anchor))) +
      4 * noise < (E.observed.member a).reads.actionBar

theorem native_list_output_activity (a : A)
    (hO : ∀ z, (E.observed.member a).reads.output z = z.val.1) :
    ∀ᵐ ω ∂μ, ∀ i (t : ℝ),
      nativeOutput E a ω i t.toNNReal = activityPath E a i ω t := by
  filter_upwards [E.observed.physical] with ω hp i t
  unfold nativeOutput
  rw [hO]
  change mindActivity (physicalRetract (E.observed.path a t.toNNReal ω)).val i = _
  rw [physicalRetract_of_physical (hp a t.toNNReal)]
  rfl

theorem native_prepared_suppression (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (hO : ∀ z, (E.observed.member a).reads.output z = z.val.1) :
    ∀ᵐ ω ∂μ, ∀ i t, SuppressionPreparation E a i ω t →
      nativeActionGuard E a ω i t.toNNReal < 0 := by
  have hall : ∀ᵐ ω ∂μ, ∀ i, ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 32 → ∀ x U b : ℝ,
      0 ≤ b → activityPath E a i ω r ≤ x →
      (∀ u ∈ Icc r t, targetPath E a i ω u ≤ U) →
      (∀ u ∈ Icc r t, |innovationPath E a i ω u - innovationPath E a i ω r| ≤ b) →
      nativeOutput E a ω i t.toNNReal = activityPath E a i ω t →
      Real.exp (-(E.observed.member a).activity.ν * (t - r)) * x +
        U * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - r))) + 4 * b <
          (E.observed.member a).reads.actionBar → nativeActionGuard E a ω i t.toNNReal < 0 :=
    ae_all_iff.mpr fun i ↦ native_list_suppression E a i (floor.activity a i)
      (floor.upper a (.inr (.inl i)))
  filter_upwards [hall, native_list_output_activity E a hO] with ω hs ho i t C
  exact hs i C.anchor t C.anchor_nonnegative C.before C.within C.upper C.targetUpper C.noise
    C.noise_nonnegative C.initial C.targets C.innovations (ho i t) C.price

/-- Complete physical credit and read preparation for a single candidate.
The full source III coefficient is bounded, not replaced by an imposed
retained value. Later cross-credit, cancellation, learning and original
noise remain in the bounds. The common pool includes all other contents. -/
structure PhysicalPhasePreparation (a : A) (i : Fin (N a)) (D : ListPhaseModel)
    (remaining K p s : ℝ) (e : ℝ≥0) (ω : Ω) where
  window : ℕ
  horizon : (32 : ℝ≥0) ≤ (E.equations.window window).time ω
  valueCoordinate : Fin (n a)
  valueLabel : V a
  creditStart : ℝ≥0
  creditEnd : ℝ≥0
  credit_order : creditStart ≤ creditEnd
  encoding_before : (creditEnd : ℝ) ≤ s
  rate : ℝ
  v₀ : ℝ
  ev : ℝ
  rv : ℝ
  Bv : ℝ
  bv : ℝ
  d₀ : ℝ
  d₁ : ℝ
  eR : ℝ
  rate_positive : 0 < rate
  slope_positive : 0 < d₁
  response : ∀ δ, (E.observed.member a).drift.response δ = δ
  scale : K = d₁ * (rate * ((creditEnd : ℝ) - creditStart))
  positive_value : ev + ((creditEnd : ℝ) - creditStart) * rv + Bv + bv ≤
    v₀ + rate * ((creditEnd : ℝ) - creditStart) * p
  value_initial : |mindValue (E.observed.path a creditStart ω) i valueCoordinate valueLabel - v₀| ≤ ev
  credit : ∀ u ∈ Icc (creditStart : ℝ) creditEnd,
    |valueForcing E a ω i valueCoordinate valueLabel u.toNNReal - rate * p| ≤ rv
  later : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |∫ u in (creditEnd : ℝ)..t.toNNReal, writer E a ω u.toNNReal
      (.inr (.inr (.inl (i, valueCoordinate, valueLabel))))| ≤ Bv
  value_noise : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |innovation E window a (.inr (.inr (.inl (i, valueCoordinate, valueLabel)))) ω t.toNNReal -
      innovation E window a (.inr (.inr (.inl (i, valueCoordinate, valueLabel)))) ω creditStart| ≤ bv
  incoming : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    IncomingPreparation E a i ω t.toNNReal (remaining - d₀ - d₁ * v₀) eR
  transform : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    (E.observed.member a).drift.transform.ψ (listRawInput E a i ω t.toNNReal) =
      max (listRawInput E a i ω t.toNNReal) 0
  attended_drive : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    (E.observed.member a).drift.drive (E.observed.input t.toNNReal ω a i) 1
      (mindValue (E.observed.path a t.toNNReal ω) i) =
        d₀ + d₁ * |mindValue (E.observed.path a t.toNNReal ω) i valueCoordinate valueLabel|
  focus : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    FocusCoverage E a e ω i t.toNNReal
  comparator : ℝ → Fin (N a) → ℝ
  numeratorError : ℝ → Fin (N a) → ℝ
  comparator_nonnegative : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    ∀ l, 0 ≤ comparator t l
  candidate : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s), comparator t i = remaining + K * p
  other_pool : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    (E.observed.member a).activity.σ + ∑ l ∈ Finset.univ.erase i, comparator t l = D.S
  own_error : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    numeratorError t i = d₁ * (ev + ((creditEnd : ℝ) - creditStart) * rv + Bv + bv) + eR
  other_errors : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s), ∀ l, l ≠ i →
    |nativeNumerator E a ω t.toNNReal l - comparator t l| ≤ numeratorError t l
  pool_price : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    (1 / (E.observed.member a).activity.σ) * ∑ l, numeratorError t l ≤ D.dT
  activity_rate : D.ν = (E.observed.member a).activity.ν
  action_bar : D.w = (E.observed.member a).reads.actionBar
  target_offset : D.g = (E.observed.member a).activity.g
  starts : 12 ≤ s
  finishes : e ≤ 32
  duration : (e : ℝ) - s = D.h
  pause_room : s + (E.observed.member a).pause false < e
  carried_action : E.observed.release a ω false ≤ s + (E.observed.member a).pause false
  input_positive : 0 < remaining + K * p
  enabled : (E.observed.member a).reads.outputs i = true
  initial : |activityPath E a i ω s - D.x| ≤ D.e₀
  activity_noise : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ D.bx
  rivals : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s), ∀ j, j ≠ i →
    SuppressionPreparation E a j ω t
  outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t → t ∉ Icc s (e : ℝ) →
    SuppressionPreparation E a i ω t

/-- Native consumer of the new credit, full-pool, focus and suppression
adapters. The desired target error and V guard exclusions are conclusions. -/
theorem native_prepared_phase (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (hO : ∀ z, (E.observed.member a).reads.output z = z.val.1) :
    ∀ᵐ ω ∂μ, ∀ i D remaining K p s e,
      PhysicalPhasePreparation E a i D remaining K p s e ω →
        ListPhaseBudget E a i D remaining K p s e ω := by
  filter_upwards [native_credit_pool E floor, native_prepared_focus_coverage E,
    native_prepared_suppression E floor a hO, native_list_output_activity E a hO]
    with ω hc hf hs ho i D rem K p s e C
  have hstart : 0 ≤ s := by linarith [C.starts]
  have hse : s ≤ e := by linarith [C.duration, D.h_positive]
  have hstop := phaseStop_bounds (nativeClock E a e ω false) hse
  refine ⟨C.activity_rate, C.action_bar, C.starts, C.finishes, C.duration, C.pause_room,
    C.carried_action, C.input_positive, C.enabled, C.initial, ?_, C.activity_noise,
    fun t _ ↦ ho i t, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 ≤ t := hstart.trans ht.1
    have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
    have hte : t ≤ e := ht.2.trans hstop.2
    have ht32 : t.toNNReal ≤ 32 := by
      exact_mod_cast (show (t.toNNReal : ℝ) ≤ (32 : ℝ) by
        rw [htcoe]; exact hte.trans (by exact_mod_cast C.finishes))
    have henc : C.creditEnd ≤ t.toNNReal := by
      exact_mod_cast (show (C.creditEnd : ℝ) ≤ (t.toNNReal : ℝ) by
        rw [htcoe]; exact C.encoding_before.trans ht.1)
    have hmode := hf a e i t.toNNReal (C.focus t ht)
    have hd : (E.observed.member a).drift.drive (E.observed.input t.toNNReal ω a i)
        (E.observed.rawMode t.toNNReal ω a i) (mindValue (E.observed.path a t.toNNReal ω) i) =
          C.d₀ + C.d₁ * |mindValue (E.observed.path a t.toNNReal ω) i C.valueCoordinate C.valueLabel| := by
      rw [hmode]
      exact C.attended_drive t ht
    have hown : C.comparator t i = rem + C.d₁ * (C.rate * ((C.creditEnd : ℝ) - C.creditStart)) * p := by
      rw [← C.scale]
      exact C.candidate t ht
    have hp := hc C.window a i C.valueCoordinate C.valueLabel C.creditStart C.creditEnd t.toNNReal
      C.credit_order henc ht32 C.horizon C.response C.rate p C.v₀ C.ev C.rv C.Bv C.bv
      C.d₀ C.d₁ rem C.eR D.S D.g D.dT C.slope_positive.le C.value_initial C.credit
      (C.later t ht) (C.value_noise t ht) C.positive_value
      (by rw [← C.scale]; exact C.input_positive.le)
      (native_prepared_incoming E a i ω t.toNNReal _ _ (C.incoming t ht)) (C.transform t ht)
      hd C.target_offset (C.comparator t) (C.numeratorError t) (C.comparator_nonnegative t ht)
      hown (C.other_pool t ht) (C.own_error t ht) (C.other_errors t ht) (C.pool_price t ht)
    simpa only [Real.coe_toNNReal t ht0, ← C.scale, ListPhaseModel.target] using hp.2.2.2
  · intro t ht j hji
    exact hs j t (C.rivals t ht j hji)
  · intro k t ht he hn
    exact hs i t (C.outside k t ht he hn)

end
end MindFormal.A897RecallCompletion
