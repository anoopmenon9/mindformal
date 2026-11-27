import MindFormal.Run.A699Shared.NativeChange
import MindFormal.Run.A699Shared.NativeRecordRace
import MindFormal.Tools.A699Shared.RaceLawPrice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Primitive data of the printed small-bar experiment. The output set is
enumerated once, with activity-only read, empty entering action record,
zero entering activities, constant original rows and the zero-only floor.
The rate and bar are declared parameters of the actual native experiment.
No target, path law, first label or probability is supplied in this data. -/
structure EqualOutputRace {m : ℕ}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (concept : Fin (m + 1) ↪ Fin (N a))
    (r : Fin (m + 1) → J → ℝ) (ν : ℝ≥0) (α : ℝ) : Prop where
  row : ∀ i q j, (E.observed.member a).amplitude q (.inr (.inl (concept i))) j = r i j
  floor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0
  upper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none
  start : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = 0
  mask : ∀ k, (E.observed.member a).reads.outputs k = true ↔ ∃ i, concept i = k
  read : ∀ z, (E.observed.member a).reads.output z = z.val.1
  bar : (E.observed.member a).reads.actionBar = α
  release : ∀ ω, E.observed.release a ω false = 0
  rate : nativeRate E a = ν

/-- Quantitative native first-label estimate at a positive bar, using the
actual complete record, an explicit likelihood price and the constructed
reference no-arrival probability. Links and values remain unbounded and all
input/focus/write dependence is retained through the native target. -/
theorem native_small_bar_estimate {m : ℕ}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (concept : Fin (m + 1) ↪ Fin (N a)) (r : Fin (m + 1) → J → ℝ)
    {ν : ℝ≥0} (hν : 0 < ν) {G α : ℝ} (hG : 0 < G) (hα : 0 < α)
    (hrG : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (D : EqualOutputRace E a concept r ν α) (H : ℝ≥0) :
    let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
      (fun i ↦ normalized_row_energy (r i) hG (hrG i)) hi
    (∀ i, |μ.real (firstLabel E.observed a (concept i)) - 1 / (m + 1)| ≤
      2 * Real.sqrt (Real.exp ((H : ℝ) * (m + 1) * ((ν : ℝ) / G) ^ 2) - 1) +
      2 * (1 - μ.real {ω | ∃ j, referenceTimes hW ν G H α j ω ≤ H})) ∧
    (∀ᵐ ω ∂μ, ∀ i j, nativeConceptTimes E a concept H α i ω ≤ H →
      nativeConceptTimes E a concept H α i ω = nativeConceptTimes E a concept H α j ω → i = j) := by
  intro hW
  obtain ⟨Q, hQ, hQμ, hp, hd⟩ := native_output_change_law E a concept r D.row hG hrG hi
    D.floor D.upper D.start H
  let := hQ
  rw [D.rate] at hd hp
  have hb := race_change_bounds hW hν hG hα H
    (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
    (Measurable.of_eval fun i ↦ nativeActivityPath_measurable E a (concept i) H)
    Q hQμ.2 hp hd
  obtain ⟨hw, ha, ht⟩ := hb
  refine ⟨?_, ht⟩
  intro i
  let q := μ.real {ω | ∃ j, referenceTimes hW ν G H α j ω ≤ H}
  let e := Real.sqrt (Real.exp ((H : ℝ) * (m + 1) * ((ν : ℝ) / G) ^ 2) - 1)
  have hwi : |μ.real (firstLabelBy E.observed a H (concept i)) - q / (m + 1)| ≤ e := by
    have he := congrArg ENNReal.toReal (measure_congr
      (native_record_race E a concept D.mask D.read D.bar D.release H ht i))
    change μ.real (firstLabelBy E.observed a H (concept i)) = _ at he
    rw [he]
    change |μ.real (strictFirst (fun j ω ↦ compactFirstHit H.coe_nonneg α
      (nativeActivityPath E a (concept j) H ω)) i H) - q / (m + 1)| ≤ e
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, pathTimes,
      nativeConceptTimes, Measure.real, q, e] using hw i
  have hai : |μ.real (firstRecordedBy E.observed a H) - q| ≤ e := by
    have he := congrArg ENNReal.toReal (measure_congr
      (native_record_arrival E a concept D.mask D.read D.bar D.release H))
    change μ.real (firstRecordedBy E.observed a H) = _ at he
    rw [he]
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, pathTimes,
      nativeConceptTimes, Measure.real, q, e] using ha
  have ht := firstLabel_tail_bound E.observed a H (concept i)
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hd1 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hd0 : (0 : ℝ) < m + 1 := by positivity
  have hdiv : 0 ≤ (1 - q) / (m + 1) ∧ (1 - q) / (m + 1) ≤ 1 - q :=
    ⟨div_nonneg (sub_nonneg.mpr hq1) hd0.le,
      div_le_self (sub_nonneg.mpr hq1) hd1⟩
  have heq : 1 / (m + 1 : ℝ) - q / (m + 1) = (1 - q) / (m + 1) := by ring
  have hwl := (abs_le.mp hwi).1
  have hwu := (abs_le.mp hwi).2
  have hal := (abs_le.mp hai).1
  change |μ.real (firstLabel E.observed a (concept i)) - 1 / (m + 1)| ≤ 2 * e + 2 * (1 - q)
  apply abs_le.mpr
  constructor <;> linarith

/-- G03, complete native small-bar first-label limit. Takes an admitted
complete experiment for each positive bar, with the same finite output set,
positive rate, equal constant row norm and independent original output
innovations. Every output starts at rest, the action record is empty, and
the actual action read is activity. Provides no finite first-passage ties
and probability 1/(number of outputs) in the bar-down-to-zero limit for
each actual uncensored first native label. Other coordinates, inputs,
focus and all writers may vary with the bar. The proof constructs bounded
adapted changes of measure, identifies the reflected reference law and
charges its finite-horizon no-action mass; it assumes no winning label,
CDF or vanishing-error conclusion. Sol consumers package the printed
primitive conditions as `EqualOutputRace` and use their actual records. -/
theorem native_small_bar_first_labels {m : ℕ}
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (concept : Fin (m + 1) ↪ Fin (N a)) (r : Fin (m + 1) → J → ℝ)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hrG : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (D : ∀ α > 0, EqualOutputRace (E α) a concept r ν α) :
    (∀ i, Tendsto (fun α ↦ μ.real (firstLabel (E α).observed a (concept i)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (m + 1 : ℝ)))) ∧
    (∀ α > 0, ∀ H : ℝ≥0, ∀ᵐ ω ∂μ, ∀ i j,
      nativeConceptTimes (E α) a concept H α i ω ≤ H →
      nativeConceptTimes (E α) a concept H α i ω =
        nativeConceptTimes (E α) a concept H α j ω → i = j) := by
  let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
    (fun i ↦ normalized_row_energy (r i) hG (hrG i)) hi
  have hb (H : ℝ≥0) (α : ℝ) (hα : 0 < α) :=
    native_small_bar_estimate (E α) a concept r hν hG hα hrG hi (D α hα) H
  refine ⟨?_, fun α hα H ↦ (hb H α hα).2⟩
  intro i
  apply short_horizon_limit _
    (fun H α ↦ μ.real {ω | ∃ j, referenceTimes hW ν G H α j ω ≤ H})
    (fun H ↦ Real.sqrt (Real.exp ((H : ℝ) * (m + 1) * ((ν : ℝ) / G) ^ 2) - 1))
  · simpa only [Nat.cast_add, Nat.cast_one] using change_price_small_horizon ν G (m + 1)
  · intro H hH
    exact (reference_arrival_small_bar hW hν hG hH).mono_left nhdsWithin_le_nhds
  · intro H _ α hα
    exact (hb H α hα).1 i

end
end MindFormal.A699Shared
