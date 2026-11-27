import MindFormal.Chapters.Ch05.ClauseProofs
import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch05.Availability
import MindFormal.Chapters.Ch05.Coholding
import MindFormal.Chapters.Ch05.LearnedHolding
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Equations.Consistency
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 5's statements, each for any case of noise meeting the
interface; `Chapters/Ch05` applies each at constant noise. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_05_10_reference`. -/
theorem result_05_10_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {A B w b r base k₁ k₂ P Q : ℝ}
    (hAB : 0 ≤ A + B)
    (hw : 0 ≤ w)
    (hr : 0 ≤ r)
    (hb : 0 < b)
    (hk : 0 ≤ k₁)
    (hkk : k₁ < k₂)
    (hQ : b < Q)
    (hactive : 0 < overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + r * w * overlapItems A B (experiment.data.data.activity.g) P +
      b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + r * w * overlapItems A B (experiment.data.data.activity.g) Q +
      b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q) :
    P < Q := by
  by_contra h
  have hQP : Q ≤ P := le_of_not_gt h
  have hS := overlap_items_antitone (g := (experiment.data.data.activity.g)) hAB (by linarith : 0
    < Q) hQP
  by_cases hactiveP : 0 ≤ overlapAssociate A B (experiment.data.data.activity.g) w b P
  · have hAssoc := overlap_associate_antitone hAB (experiment.data.data.activity.g_pos.le) hw
      hb.le hQ hQP hactiveP
    have hbase : r * w * overlapItems A B (experiment.data.data.activity.g) P ≤ r * w *
      overlapItems A B (experiment.data.data.activity.g) Q :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hr hw)
    have hpart : b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P ≤
        b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b Q :=
      mul_le_mul_of_nonneg_left hAssoc (mul_nonneg hb.le hk)
    have hstrict : b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b Q <
        b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hkk hb) hactive
    linarith
  · have hbase : r * w * overlapItems A B (experiment.data.data.activity.g) P ≤ r * w *
      overlapItems A B (experiment.data.data.activity.g) Q :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hr hw)
    have hpart : b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hk) (le_of_not_ge hactiveP)
    have hpartQ : 0 < b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q :=
      mul_pos (mul_pos hb (lt_of_le_of_lt hk hkk)) hactive
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_15_reference`. -/
theorem result_05_15_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {ρ Δ off att start need : ℝ}
    {N : ℕ}
    (hρ : 0 < ρ)
    (hΔ : 0 < Δ)
    (hN : 0 < N)
    (ho : off < need)
    (ha : off ≤ att)
    (hs : need ≤ start) :
    N ≤ supportedCount (experiment.data.data.activity.ν) ρ Δ off att start need ↔
      need ≤ periodicTrough (experiment.data.data.activity.ν) ρ ((N : ℝ) * Δ) off att ∧
      need ≤ initialWait (experiment.data.data.activity.ν) Δ off start N := by
  exact supportedCount_iff (ν := experiment.data.data.activity.ν) (ρ := ρ) (Δ := Δ) (off := off)
    (att := att) (start := start) (need := need) (N := N) (hν :=
    experiment.data.data.activity.ν_pos) (hρ := hρ) (hΔ := hΔ) (hN := hN) (ho := ho) (ha := ha)
    (hs := hs)

/-- For any case of noise. At the constant case this theorem is
`result_05_17_reference`. -/
theorem result_05_17_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (durable : Set Ω)
    (available : Prop) :
    (experiment.data.μ).real (durable ∪ {_z : Ω | available}) =
      (experiment.data.μ).real durable + (1 - (experiment.data.μ).real durable) * (if available
        then 1 else 0) := by
  exact durable_recall_distribution (Ω := Ω) (μ := experiment.data.μ) (durable := durable)
    (available := available)

/-- For any case of noise. At the constant case this theorem is
`result_05_18_reference`. -/
theorem result_05_18_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (P base V N r w b k : ℝ)
    (hP : P ≠ 0)
    (hPb : P - b ≠ 0)
    (heq : P = base + V + r * w * (V / P - N * (experiment.data.data.activity.g)) +
      b * k * ((w * (V / P - N * (experiment.data.data.activity.g)) -
        (experiment.data.data.activity.g) * P) / (P - b))) :
    let c := base + V - N * r * w * (experiment.data.data.activity.g)
    P ^ 3 + (-b - c + b * k * (experiment.data.data.activity.g)) * P ^ 2 +
      (b * c - r * w * V + N * b * k * w * (experiment.data.data.activity.g)) * P + b * w * V * (r
        - k) = 0 := by
  exact overlap_pool_cubic (P := P) (base := base) (V := V) (N := N) (r := r) (w := w) (b := b) (k
    := k) (g := experiment.data.data.activity.g) (hP := hP) (hPb := hPb) (heq := heq)

/-- For any case of noise. At the constant case this theorem is
`result_05_21_reference`. -/
theorem result_05_21_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (highSurprise lowSurprise : T → Fin n → ℝ)
    (decay target start t : ℝ) :
    referenceActivity ((experiment.data.data.gain highSurprise) * decay) target start t -
      referenceActivity ((experiment.data.data.gain lowSurprise) * decay) target start t =
    (target - start) * (Real.exp (-(experiment.data.data.gain lowSurprise) * decay * t) - Real.exp
      (-(experiment.data.data.gain highSurprise) * decay * t)) := by
  exact gain_reference_difference (high := experiment.data.data.gain highSurprise) (low :=
    experiment.data.data.gain lowSurprise) (decay := decay) (target := target) (start := start) (t
    := t)

/-- For any case of noise. At the constant case this theorem is
`result_05_23_reference`. -/
theorem result_05_23_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {I : Type*}
    (details : Finset I)
    (original : I → Set Ω)
    (low high advantage : ℝ)
    (hm : ∀ i ∈ details, MeasurableSet (original i))
    (hd : ∀ i ∈ details, (experiment.data.μ).real (original i) = detailCDF low high advantage) :
    (∫ z, ∑ i ∈ details, (original i).indicator (fun _ ↦ (1 : ℝ)) z ∂(experiment.data.μ)) =
      (details.card : ℝ) * detailCDF low high advantage := by
  exact expected_consistency (Ω := Ω) (I := I) (μ := experiment.data.μ) (details := details)
    (original := original) (low := low) (high := high) (advantage := advantage) (hm := hm) (hd :=
    hd)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_reference`. -/
theorem result_05_26_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {ρ Δ off att start need : ℝ}
    {N : ℕ}
    (hρ : 0 < ρ)
    (hΔ : 0 < Δ)
    (hN : 0 < N)
    (ho : off < need)
    (ha : off ≤ att)
    (hs : need ≤ start) :
    N ≤ supportedCount (experiment.data.data.activity.ν) ρ Δ off att start need ↔
      ∀ k, need ≤ roundActivity (periodicTrough (experiment.data.data.activity.ν) ρ ((N : ℝ) * Δ)
        off att)
        (initialWait (experiment.data.data.activity.ν) Δ off start N) (1 / Real.exp
          ((experiment.data.data.activity.ν) * ((N : ℝ) * Δ))) k := by
  exact supportedCount_iff_all_rounds (ν := experiment.data.data.activity.ν) (ρ := ρ) (Δ := Δ)
    (off := off) (att := att) (start := start) (need := need) (N := N) (hν :=
    experiment.data.data.activity.ν_pos) (hρ := hρ) (hΔ := hΔ) (hN := hN) (ho := ho) (ha := ha)
    (hs := hs)

/-- For any case of noise. At the constant case this theorem is
`result_05_10_live`. -/
theorem result_05_10_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (items : Finset (Fin N))
    {a b : ℝ}
    (window : Icc a b ⊆ Icc 0 (C.run.horizon : ℝ))
    (d : Fin 4)
    (prepared : Set Ω)
    (fourPointPreparation : C.run.data.μ.real prepared = 1-(d.val : ℝ)/4)
    (blankTeachingOverlapHoldingCalibration : HoldingMargins C.run items a b prepared) :
    |C.run.data.μ.real {z | C.run.holds items a b z}-(1-(d.val : ℝ)/4)| ≤ C.run.control.failure :=
      by
  exact live_05_10 (C := C.run) (items := items) (a := a) (b := b) (window := window) (d := d)
    (prepared := prepared) (fourPointPreparation := fourPointPreparation)
    (blankTeachingOverlapHoldingCalibration := blankTeachingOverlapHoldingCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_05_14_live`. -/
theorem result_05_14_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {r : ℕ}
    (P : ReportPlan C.run r)
    (total : ℝ)
    (truth : Ω → Fin r → Fin N)
    (timelySelectionAndGuessCalibration : P.Margins) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      P.read (rowRead total truth) z = P.predicted (rowRead total truth) z} := by
  exact live_05_14 (C := C.run) (r := r) (P := P) (total := total) (truth := truth)
    (timelySelectionAndGuessCalibration := timelySelectionAndGuessCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_05_14_live_mean`. -/
theorem result_05_14_live_mean_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {r : ℕ}
    (hr : 0 < r)
    (P : ReportPlan C.run r)
    {total held guess delay latency spacing deadline : ℝ}
    (hN : 0 ≤ total)
    (truth : Ω → Fin r → Fin N)
    (actualUI : Integrable (P.read (rowRead total truth)) C.run.data.μ)
    (referenceUI : Integrable (P.predicted (rowRead total truth)) C.run.data.μ)
    (timelySelectionAndGuessCalibration : P.Margins)
    (exchangeableRowReferenceMean : (∫ z, P.predicted (rowRead total truth) z ∂C.run.data.μ) =
      total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r)) :
    |(∫ z, P.read (rowRead total truth) z ∂C.run.data.μ)-
      (total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r))| ≤
      total*C.run.control.failure := by
  exact live_05_14_mean (C := C.run) (r := r) (hr := hr) (P := P) (total := total) (held := held)
    (guess := guess) (delay := delay) (latency := latency) (spacing := spacing) (deadline :=
    deadline) (hN := hN) (truth := truth) (timelySelectionAndGuessCalibration :=
    timelySelectionAndGuessCalibration) (exchangeableRowReferenceMean :=
    exchangeableRowReferenceMean) (actualUI := actualUI) (referenceUI := referenceUI)

/-- For any case of noise. At the constant case this theorem is
`result_05_14_live_order`. -/
theorem result_05_14_live_order_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {r total : ℕ}
    (hr : 0 < r)
    (row : ReportPlan C.run r)
    (whole : ReportPlan C.run total)
    (rowTruth : Ω → Fin r → Fin N)
    (wholeTruth : Ω → Fin total → Fin N)
    (held guess first spacing deadline : ℝ)
    (sourceMargin : 2*(total : ℝ)*C.run.control.failure <
      (1-guess)*(total-held)*(min r (periodicReportCount first spacing deadline) : ℝ)/r)
    (rowUI : Integrable (row.read (rowRead total rowTruth)) C.run.data.μ)
    (wholeUI : Integrable (whole.read (fun z v ↦ correctCount (wholeTruth z) v)) C.run.data.μ)
    (referenceRowUI : Integrable (row.predicted (rowRead total rowTruth)) C.run.data.μ)
    (referenceWholeUI :
      Integrable (whole.predicted (fun z v ↦ correctCount (wholeTruth z) v)) C.run.data.μ)
    (timelySelectionAndWholeReportCalibration : row.Margins ∧ whole.Margins)
    (exchangeableReferenceMeans :
      (∫ z, row.predicted (rowRead total rowTruth) z ∂C.run.data.μ) =
        total*guess+(1-guess)*(held+(total-held)*
          (min r (periodicReportCount first spacing deadline) : ℝ)/r) ∧
      (∫ z, whole.predicted (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.run.data.μ) =
        total*guess+(1-guess)*held) :
    (∫ z, whole.read (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.run.data.μ) <
      (∫ z, row.read (rowRead total rowTruth) z ∂C.run.data.μ) := by
  exact live_05_14_order (C := C.run) (r := r) (total := total) (hr := hr) (row := row) (whole :=
    whole) (rowTruth := rowTruth) (wholeTruth := wholeTruth) (held := held) (guess := guess)
    (first := first) (spacing := spacing) (deadline := deadline)
    (timelySelectionAndWholeReportCalibration := timelySelectionAndWholeReportCalibration)
    (exchangeableReferenceMeans := exchangeableReferenceMeans) (sourceMargin := sourceMargin)
    (rowUI := rowUI) (wholeUI := wholeUI) (referenceRowUI := referenceRowUI) (referenceWholeUI :=
    referenceWholeUI)

/-- For any case of noise. At the constant case this theorem is
`result_05_15_live`. -/
theorem result_05_15_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (P : ReportPlan C.run 1)
    (answer : Ω → Fin N)
    (size : ℕ)
    (ν rho spacing att encoded need : ℝ)
    (balancedMaintenanceProbeCalibration : P.Margins)
    (uniformChangedLocationLaw : C.run.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.run.control.error)) : ℝ)/
        (2*size)) :
    |C.run.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.run.control.error)) : ℝ)/
        (2*size))| ≤ C.run.control.failure := by
  exact live_05_15 (C := C.run) (P := P) (answer := answer) (size := size) (ν := ν) (rho := rho)
    (spacing := spacing) (att := att) (encoded := encoded) (need := need)
    (balancedMaintenanceProbeCalibration := balancedMaintenanceProbeCalibration)
    (uniformChangedLocationLaw := uniformChangedLocationLaw)

/-- For any case of noise. At the constant case this theorem is
`result_05_16_live`. -/
theorem result_05_16_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m p : ℕ}
    (P : ReportPlan C.run m)
    (piece : Fin p → Fin N)
    (unionCount : Ω → ℝ)
    (configurationDecoderMaintenanceCalibration : P.Margins)
    (decodedUnionIdentification : ∀ z, placedCount piece (P.label z) = unionCount z) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      P.read (fun _ v ↦ placedCount piece v) z = unionCount z} := by
  have he : P.predicted (fun _ v ↦ placedCount piece v) = unionCount :=
    funext decodedUnionIdentification
  simpa only [he] using reportPlan_read_finite C.run P configurationDecoderMaintenanceCalibration
    (fun _ v ↦ placedCount piece v)

/-- For any case of noise. At the constant case this theorem is
`result_05_16_live_mean`. -/
theorem result_05_16_live_mean_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m p : ℕ}
    (P : ReportPlan C.run m)
    (piece : Fin p → Fin N)
    (unionCount : Ω → ℝ)
    (actualUI : Integrable (P.read (fun _ v ↦ placedCount piece v)) C.run.data.μ)
    (referenceUI : Integrable unionCount C.run.data.μ)
    (configurationDecoderMaintenanceCalibration : P.Margins)
    (decodedUnionIdentification : ∀ z, placedCount piece (P.label z) = unionCount z) :
    |(∫ z, P.read (fun _ v ↦ placedCount piece v) z ∂C.run.data.μ)-
      (∫ z, unionCount z ∂C.run.data.μ)| ≤ (p : ℝ)*C.run.control.failure := by
  have he : P.predicted (fun _ v ↦ placedCount piece v) = unionCount :=
    funext decodedUnionIdentification
  rw [← he] at referenceUI ⊢
  exact reportPlan_read_mean C.run P configurationDecoderMaintenanceCalibration _
    (Nat.cast_nonneg _) (fun _ v ↦ placedCount_bounds piece v) actualUI referenceUI

/-- For any case of noise. At the constant case this theorem is
`result_05_17_live`. -/
theorem result_05_17_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m : ℕ}
    (P : ReportPlan C.run m)
    (word : Fin N)
    (durable : Set Ω)
    (b ν target encoding wait need : ℝ)
    (countingWordRecallCalibration : P.Margins)
    (durableLaw : C.run.data.μ.real durable = b)
    (durableTransientReference : ∀ z, reported (P.label z) word ↔ z ∈ durable ∨
      need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)) :
    |C.run.data.μ.real {z | reported (P.observed z) word}-
      (b+(1-b)*(if need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)
        then 1 else 0))| ≤ C.run.control.failure := by
  exact live_05_17 (C := C.run) (m := m) (P := P) (word := word) (durable := durable) (b := b) (ν
    := ν) (target := target) (encoding := encoding) (wait := wait) (need := need)
    (countingWordRecallCalibration := countingWordRecallCalibration) (durableLaw := durableLaw)
    (durableTransientReference := durableTransientReference)

/-- For any case of noise. At the constant case this theorem is
`result_05_18_live`. -/
theorem result_05_18_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (P : ReportPlan C.run 1)
    (answer : Ω → Fin N)
    (tested : Finset (Fin N))
    (input need : Fin N → ℝ)
    (pool gate : ℝ)
    (stableOverlapProbeCalibration : P.Margins)
    (balancedProbeReferenceLaw : C.run.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/(2*tested.card)) :
    |C.run.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/
        (2*tested.card))| ≤ C.run.control.failure := by
  exact live_05_18 (C := C.run) (P := P) (answer := answer) (tested := tested) (input := input)
    (need := need) (pool := pool) (gate := gate) (stableOverlapProbeCalibration :=
    stableOverlapProbeCalibration) (balancedProbeReferenceLaw := balancedProbeReferenceLaw)

/-- For any case of noise. At the constant case this theorem is
`result_05_21_live`. -/
theorem result_05_21_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (high low : CoordinateIndex (Fin N) n T Λ)
    {t initial equilibrium mH mL rate duration eH eL : ℝ}
    (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (gainEpisodeAndRetentionCalibration : ∀ z ∈ C.run.good,
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-eH-eL ≤
        C.run.refCoordinate z high t-C.run.refCoordinate z low t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-
        eH-eL-2*C.run.control.error ≤ C.run.coordinate z high t-C.run.coordinate z low t} := by
  exact live_05_21 (C := C.run) (high := high) (low := low) (t := t) (initial := initial)
    (equilibrium := equilibrium) (mH := mH) (mL := mL) (rate := rate) (duration := duration) (eH
    := eH) (eL := eL) (ht := ht) (gainEpisodeAndRetentionCalibration :=
    gainEpisodeAndRetentionCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_05_23_live`. -/
theorem result_05_23_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {d : ℕ}
    (P : Fin d → ReportPlan C.run 1)
    (K : Fin d → Ω → ℝ)
    (advantage width : ℝ)
    (replacementReadCalibration : ∀ j z, z ∈ C.run.good →
      ¬(|K j z-advantage| ≤ width) → (P j).MarginsAt z) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | ∀ j,
      ¬(|K j z-advantage| ≤ width) → (P j).observed z = (P j).label z} := by
  exact live_05_23 (C := C.run) (d := d) (P := P) (K := K) (advantage := advantage) (width :=
    width) (replacementReadCalibration := replacementReadCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_05_23_live_mean`. -/
theorem result_05_23_live_mean_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {d : ℕ}
    (P : Fin d → ReportPlan C.run 1)
    (original : Fin d → Fin N)
    (K : Fin d → Ω → ℝ)
    (w0 gamma delay width density BC : ℝ)
    (F : ℝ → ℝ)
    (hBC : (d : ℝ) ≤ BC)
    (referenceCutoff : ∀ j z, (P j).label z 0 = .inl (original j) ↔
      K j z ≤ w0*Real.exp (-gamma*delay))
    (actualUI : ∀ j, Integrable
      ({z | (P j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) C.run.data.μ)
    (replacementLaw : ∀ j, Measurable (K j) ∧
      C.run.data.μ.real {z | K j z ≤ w0*Real.exp (-gamma*delay)} = F (w0*Real.exp (-gamma*delay)))
    (replacementDensityBandCalibration : ∀ j,
      C.run.data.μ.real {z | |K j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (replacementReadCalibration : ∀ j z, z ∈ C.run.good →
      ¬(|K j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P j).MarginsAt z) :
    |(∫ z, nativeDetailCount C.run P original z ∂C.run.data.μ)-
      (d : ℝ)*F (w0*Real.exp (-gamma*delay))| ≤
      2*(d : ℝ)*density*width+BC*C.run.control.failure := by
  exact live_05_23_mean (C := C.run) (d := d) (P := P) (original := original) (K := K) (w0 := w0)
    (gamma := gamma) (delay := delay) (width := width) (density := density) (BC := BC) (F := F)
    (hBC := hBC) (replacementLaw := replacementLaw) (replacementDensityBandCalibration :=
    replacementDensityBandCalibration) (replacementReadCalibration := replacementReadCalibration)
    (referenceCutoff := referenceCutoff) (actualUI := actualUI)

/-- For any case of noise. At the constant case this theorem is
`result_05_25_live`. -/
theorem result_05_25_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (link : CoordinateIndex (Fin N) n T Λ)
    {rate K c noise t : ℝ}
    (hr : 0 < rate)
    (needPositive : 0 < c+noise+C.run.control.error)
    (reachable : c+noise+C.run.control.error < K)
    (clock : passageTime rate K 0 (c+noise+C.run.control.error) < t)
    (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (fullRowCoefficientCutoffCalibration : ∀ z ∈ C.run.good,
      K*(1-Real.exp (-rate*t))-noise ≤ C.run.refCoordinate z link t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | c < C.run.coordinate z link t} := by
  exact live_05_25 (C := C.run) (link := link) (rate := rate) (K := K) (c := c) (noise := noise)
    (t := t) (hr := hr) (needPositive := needPositive) (reachable := reachable) (clock := clock)
    (ht := ht) (fullRowCoefficientCutoffCalibration := fullRowCoefficientCutoffCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_05_25_live_target`. -/
theorem result_05_25_live_target_general (joint single : NoiseLearning Ω N n T Λ J 𝒩)
    (i : Fin N)
    (link : CoordinateIndex (Fin N) n T Λ)
    (tJ : HorizonTime (joint.run.horizon : ℝ))
    (tS : HorizonTime (single.run.horizon : ℝ))
    (J0 R Y U load : Ω → ℝ)
    {rate K c noise gate : ℝ}
    (hr : 0 < rate)
    (hp : 0 < c+noise+joint.run.control.error)
    (hK : c+noise+joint.run.control.error < K)
    (clock : passageTime rate K 0 (c+noise+joint.run.control.error) < tJ)
    (fullRowCoefficientCutoffCalibration : ∀ z ∈ joint.run.good,
      K*(1-Real.exp (-rate*tJ))-noise ≤ joint.run.refCoordinate z link tJ)
    (completePoolCoefficientIdentification : ∀ z ∈ joint.run.good,
      let ell := joint.run.coordinate z link tJ
      0 < J0 z ∧ 0 < R z ∧ 0 < Y z ∧ 0 < J0 z+R z+Y z*ell+U z+load z ∧
      (J0 z*load z/R z-U z)/Y z ≤ c ∧
      learningRunTarget single.run i tS z = J0 z/(J0 z+R z)-gate ∧
      learningRunTarget joint.run i tJ z = (J0 z+Y z*ell+U z)/(J0 z+R z+Y z*ell+U z+load z)-gate) :
    1-joint.run.control.failure ≤ joint.run.data.μ.real {z |
      learningRunTarget single.run i tS z < learningRunTarget joint.run i tJ z} := by
  have hc := (referenceActivity_strictMono hr (hp.trans hK)) clock
  rw [referenceActivity_at_passage hr hp hK] at hc
  dsimp [referenceActivity] at hc
  refine (learningRun_good_spec joint.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hd := (abs_le.mp (learningRun_coordinate_distance joint.run z hz link tJ tJ.property)).1
  have he := fullRowCoefficientCutoffCalibration z hz
  have hl : c < joint.run.coordinate z link tJ := by linarith
  rcases completePoolCoefficientIdentification z hz with ⟨hJ,hR,hY,hP,hcut,hS,hT⟩
  have ht := (reinstatement_threshold hJ hR hY hP).mpr (hcut.trans_lt hl)
  change learningRunTarget single.run i tS z < learningRunTarget joint.run i tJ z
  rw [hS,hT]
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_live`. -/
theorem result_05_26_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (need a b : ℝ)
    (window : Icc a b ⊆ Icc 0 (C.run.horizon : ℝ)) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      learnedReferenceCount C.run (need+C.run.control.error) a b z ≤ learnedHoldingCount C.run
        need a b z ∧
      learnedHoldingCount C.run need a b z ≤ learnedReferenceCount C.run
        (need-C.run.control.error) a b z} := by
  exact live_05_26 (C := C.run) (need := need) (a := a) (b := b) (window := window)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_live_no_perpetual`. -/
theorem result_05_26_live_no_perpetual_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (i : Fin N)
    {need : ℝ}
    (hn : 0 < need)
    (downwardOUFiniteMeanConstruction :
      Measurable (fun z ↦ scalarGlobalHit (-need/2) (-holdingUpperOU C.run i z)) ∧
      (∫⁻ z, scalarGlobalHit (-need/2) (-holdingUpperOU C.run i z) ∂C.run.data.μ) < ∞) :
    ∀ᵐ z ∂C.run.data.μ, ¬∀ t : ℝ≥0, need ≤ C.run.coordinate z (.inr (.inl i)) t := by
  exact live_05_26_no_perpetual (C := C.run) (i := i) (need := need) (hn := hn)
    (downwardOUFiniteMeanConstruction := downwardOUFiniteMeanConstruction)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_7`. -/
theorem result_05_26_clause_7_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (original : Finset (Fin N)) (need : ℝ)
    {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    (Finset.univ.filter fun i : {i // i ∈ original} ↦ ∀ t, 0 ≤ t → t ≤ H₂ →
      need ≤ (experiment.data.toPhysicalNoiseData.globalData z).x t i.val).card ≤
    (Finset.univ.filter fun i : {i // i ∈ original} ↦ ∀ t, 0 ≤ t → t ≤ H₁ →
      need ≤ (experiment.data.toPhysicalNoiseData.globalData z).x t i.val).card := by
  exact neverLost_antitone
    (fun (i : {i // i ∈ original}) t ↦
      (experiment.data.toPhysicalNoiseData.globalData z).x t i.val) need hH

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_05_14_clause_4`. -/
theorem result_05_14_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) {total : ℕ}
    (P : ReportPlan C.run total) (truth : Ω → Fin total → Fin N)
    (heldPositions : Finset (Fin total)) (guesses : Fin total → Set Ω) (guess : ℝ)
    (guessMeasurable : ∀ j, MeasurableSet (guesses j))
    (matchedGuessing : ∀ j ∉ heldPositions, C.run.data.μ.real (guesses j) = guess)
    (protectedFirstWholeReport : ∀ j z,
      P.label z j = .inl (truth z j) ↔ j ∈ heldPositions ∨ z ∈ guesses j)
    (wholeReportGuards : P.Margins)
    (actualUI : Integrable (P.read (fun z v ↦ correctCount (truth z) v)) C.run.data.μ) :
    |(∫ z, P.read (fun z v ↦ correctCount (truth z) v) z ∂C.run.data.μ)-
      ((total : ℝ)*guess+(1-guess)*(heldPositions.card : ℝ))| ≤
      (total : ℝ)*C.run.control.failure := by
  let f (j : Fin total) (z : Ω) : ℝ :=
    if j ∈ heldPositions then 1 else (guesses j).indicator (fun _ ↦ (1 : ℝ)) z
  have hf (j : Fin total) : Integrable (f j) C.run.data.μ := by
    by_cases hj : j ∈ heldPositions
    · simpa only [f, ite_eq_left hj] using (integrable_const (1 : ℝ) :
        Integrable (fun _ : Ω ↦ (1 : ℝ)) C.run.data.μ)
    · simpa only [f, ite_eq_right hj] using (integrable_const (1 : ℝ)).indicator (guessMeasurable j)
  have score : P.predicted (fun z v ↦ correctCount (truth z) v) = fun z ↦ ∑ j, f j z := by
    funext z
    dsimp only [ReportPlan.predicted, correctCount]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ heldPositions <;> by_cases hz : z ∈ guesses j <;>
      simp [f, protectedFirstWholeReport j z, hj, hz]
  have refUI : Integrable (P.predicted (fun z v ↦ correctCount (truth z) v)) C.run.data.μ := by
    rw [score]
    exact integrable_finsetSum _ (fun j _ ↦ hf j)
  have mean : (∫ z, P.predicted (fun z v ↦ correctCount (truth z) v) z ∂C.run.data.μ) =
      (total : ℝ)*guess+(1-guess)*(heldPositions.card : ℝ) := by
    rw [score, integral_finsetSum _ (fun j _ ↦ hf j)]
    have perPosition (j : Fin total) : (∫ z, f j z ∂C.run.data.μ) =
        if j ∈ heldPositions then 1 else guess := by
      by_cases hj : j ∈ heldPositions
      · simp [f, hj]
      · simp only [f, ite_eq_right hj]
        rw [integral_indicator_const _ (guessMeasurable j)]
        simpa using matchedGuessing j hj
    simp_rw [perPosition]
    have term (j : Fin total) : (if j ∈ heldPositions then (1 : ℝ) else guess) =
        guess+(1-guess)*(if j ∈ heldPositions then 1 else 0) := by
      by_cases hj : j ∈ heldPositions <;> simp [hj]
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_ite_mem]
  have transferred := reportPlan_read_mean C.run P wholeReportGuards
    (fun z v ↦ correctCount (truth z) v) (Nat.cast_nonneg total)
    (fun z v ↦ correctCount_bounds (truth z) v) actualUI refUI
  rwa [mean] at transferred

/-- For any case of noise. At the constant case this theorem is
`result_05_23_clause_3`. -/
theorem result_05_23_clause_3_general (first second : NoiseLearning Ω N n T Λ J 𝒩)
    {d : ℕ} (P1 : Fin d → ReportPlan first.run 1)
    (P2 : Fin d → ReportPlan second.run 1) (original : Fin d → Fin N)
    (K1 K2 : Fin d → Ω → ℝ) (w0 gamma delay width density BC : ℝ)
    (F : ℝ → ℝ) (hBC : (d : ℝ) ≤ BC)
    (firstCutoff : ∀ j z, (P1 j).label z 0 = .inl (original j) ↔
      K1 j z ≤ w0*Real.exp (-gamma*delay))
    (secondCutoff : ∀ j z, (P2 j).label z 0 = .inl (original j) ↔
      K2 j z ≤ w0*Real.exp (-gamma*delay))
    (firstUI : ∀ j, Integrable
      ({z | (P1 j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) first.run.data.μ)
    (secondUI : ∀ j, Integrable
      ({z | (P2 j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) second.run.data.μ)
    (firstLaw : ∀ j, Measurable (K1 j) ∧
      first.run.data.μ.real {z | K1 j z ≤ w0*Real.exp (-gamma*delay)} =
        F (w0*Real.exp (-gamma*delay)))
    (secondLaw : ∀ j, Measurable (K2 j) ∧
      second.run.data.μ.real {z | K2 j z ≤ w0*Real.exp (-gamma*delay)} =
        F (w0*Real.exp (-gamma*delay)))
    (firstBand : ∀ j,
      first.run.data.μ.real {z | |K1 j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (secondBand : ∀ j,
      second.run.data.μ.real {z | |K2 j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (firstRead : ∀ j z, z ∈ first.run.good →
      ¬(|K1 j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P1 j).MarginsAt z)
    (secondRead : ∀ j z, z ∈ second.run.good →
      ¬(|K2 j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P2 j).MarginsAt z)
    (epsilon : ℝ) (firstBudget : first.run.control.failure ≤ epsilon)
    (secondBudget : second.run.control.failure ≤ epsilon) :
    |(∫ z, nativeDetailCount first.run P1 original z ∂first.run.data.μ)-
      (∫ z, nativeDetailCount second.run P2 original z ∂second.run.data.μ)| ≤
      2*(2*(d : ℝ)*density*width+BC*epsilon) := by
  have nonnegativeBC : 0 ≤ BC := (Nat.cast_nonneg d).trans hBC
  have one := result_05_23_live_mean_general first P1 original K1
    w0 gamma delay width density BC F hBC firstCutoff firstUI firstLaw firstBand firstRead
  have two := result_05_23_live_mean_general second P2 original K2
    w0 gamma delay width density BC F hBC secondCutoff secondUI secondLaw secondBand secondRead
  apply matched_consistency_error
  · linarith [mul_le_mul_of_nonneg_left firstBudget nonnegativeBC]
  · linarith [mul_le_mul_of_nonneg_left secondBudget nonnegativeBC]

end
end MindFormal
