import MindFormal.Chapters.Ch05.Availability
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.10 table and live 6.3: holding probability for the four prepared
amplitudes is within epsilon of 1-d/4 (d=0,1,2,3). The named missing
blankTeachingOverlapHoldingCalibration supplies full from-blank acquisition,
stable branch and strict whole-interval holding margins on the verified
reference; fourPointPreparation supplies the corresponding table law.
Neither the learned profiles nor their laboratory domain labels are inferred. -/
theorem live_05_10 (C : LearningRun Ω N n T Λ J 𝒩) (items : Finset (Fin N))
    {a b : ℝ} (window : Icc a b ⊆ Icc 0 (C.horizon : ℝ)) (d : Fin 4) (prepared : Set Ω)
    (fourPointPreparation : C.data.μ.real prepared = 1-(d.val : ℝ)/4)
    (blankTeachingOverlapHoldingCalibration : HoldingMargins C items a b prepared) :
    |C.data.μ.real {z | C.holds items a b z}-(1-(d.val : ℝ)/4)| ≤ C.control.failure := by
  rw [← fourPointPreparation]
  exact learningRun_holding_probability C items window prepared
    blankTeachingOverlapHoldingCalibration

/-- 05.14 (14.6): source row-extrapolated correct count from actual
native word reports, with the declared prepared truth labels. -/
def rowRead {r : ℕ} (total : ℝ) (truth : Ω → Fin r → Fin N)
    (z : Ω) (v : Fin r → Fin N ⊕ Unit) : ℝ := total/r*correctCount (truth z) v

omit [MeasurableSpace Ω] in
/-- 05.14: row extrapolation is globally in [0,total] when the row is
nonempty. This bound includes failed/no-report trials and supplies the
finite-scale adverse bound without requiring an exceptional-set tail estimate. -/
theorem rowRead_bounds {r : ℕ} (hr : 0 < r) {total : ℝ} (hN : 0 ≤ total)
    (truth : Ω → Fin r → Fin N) (z : Ω) (v : Fin r → Fin N ⊕ Unit) :
    rowRead total truth z v ∈ Icc 0 total := by
  have hrf : (0 : ℝ) < r := by exact_mod_cast hr
  have hc := correctCount_bounds (truth z) v
  have hm := mul_le_mul_of_nonneg_left hc.2 (div_nonneg hN hrf.le)
  simp only [div_mul_cancel₀ _ hrf.ne'] at hm
  exact ⟨mul_nonneg (div_nonneg hN hrf.le) hc.1,hm⟩

/-- 05.14 (14.5)--(14.7) finite clause: native row-extrapolated reports
agree with their prepared reference code except with probability epsilon.
timelySelectionAndGuessCalibration names the missing no-reset decay,
protected-set maintenance, actual cue/selection/release and matched guess
score margins. Exchangeability is not needed for this finite agreement. -/
theorem live_05_14 (C : LearningRun Ω N n T Λ J 𝒩) {r : ℕ} (P : ReportPlan C r)
    (total : ℝ) (truth : Ω → Fin r → Fin N)
    (timelySelectionAndGuessCalibration : P.Margins) :
    1-C.control.failure ≤ C.data.μ.real {z |
      P.read (rowRead total truth) z = P.predicted (rowRead total truth) z} := by
  exact reportPlan_read_finite C P timelySelectionAndGuessCalibration (rowRead total truth)

/-- 05.14 (14.6)--(14.7) separate mean: actual row-extrapolated mean is
within total*epsilon of the printed timely-floor formula. Actual/reference
UI is explicit. exchangeableRowReferenceMean is the exact missing
exchangeability/guess-policy identification of the REFERENCE expectation;
timelySelectionAndGuessCalibration supplies its full-state/native margins. -/
theorem live_05_14_mean (C : LearningRun Ω N n T Λ J 𝒩) {r : ℕ} (hr : 0 < r)
    (P : ReportPlan C r) {total held guess delay latency spacing deadline : ℝ} (hN : 0 ≤ total)
    (truth : Ω → Fin r → Fin N) (timelySelectionAndGuessCalibration : P.Margins)
    (exchangeableRowReferenceMean : (∫ z, P.predicted (rowRead total truth) z ∂C.data.μ) =
      total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r))
    (actualUI : Integrable (P.read (rowRead total truth)) C.data.μ)
    (referenceUI : Integrable (P.predicted (rowRead total truth)) C.data.μ) :
    |(∫ z, P.read (rowRead total truth) z ∂C.data.μ)-
      (total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r))| ≤
      total*C.control.failure := by
  rw [← exchangeableRowReferenceMean]
  exact reportPlan_read_mean C P timelySelectionAndGuessCalibration (rowRead total truth)
    hN (rowRead_bounds hr hN truth) actualUI referenceUI

/-- 05.15 (15.1)--(15.4): actual native same/change accuracy is within
epsilon of 1/2+min(n,K)/(2n), with K computed at need+E. The named missing
balancedMaintenanceProbeCalibration includes whole-interval native balanced
returns and both report margins; uniformChangedLocationLaw supplies the
balanced default-matching REFERENCE probability. The score is an actual
one-slot report with prepared correct answer, not an assumed accuracy variable. -/
theorem live_05_15 (C : LearningRun Ω N n T Λ J 𝒩) (P : ReportPlan C 1)
    (answer : Ω → Fin N) (size : ℕ) (ν rho spacing att encoded need : ℝ)
    (balancedMaintenanceProbeCalibration : P.Margins)
    (uniformChangedLocationLaw : C.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.control.error)) : ℝ)/
        (2*size)) :
    |C.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.control.error)) : ℝ)/
        (2*size))| ≤ C.control.failure := by
  have h := reportPlan_event_probability C P balancedMaintenanceProbeCalibration
    (fun z v ↦ v 0 = .inl (answer z))
  rw [uniformChangedLocationLaw] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- 05.16 (16.4)--(16.5) separate mean: distinct correct placement
count is within p*epsilon of the decoded-union expectation. Actual and
reference counts are integrable by explicit UI hypotheses; their global
bound p is proved from scoring. The named decoder/maintenance and union
identifications remain supplied, including the random atomic-control case. -/
theorem live_05_16_mean (C : LearningRun Ω N n T Λ J 𝒩) {m p : ℕ} (P : ReportPlan C m)
    (piece : Fin p → Fin N) (_coding : Function.Injective piece) (unionCount : Ω → ℝ)
    (configurationDecoderMaintenanceCalibration : P.Margins)
    (decodedUnionIdentification : ∀ z, placedCount piece (P.label z) = unionCount z)
    (actualUI : Integrable (P.read (fun _ v ↦ placedCount piece v)) C.data.μ)
    (referenceUI : Integrable unionCount C.data.μ) :
    |(∫ z, P.read (fun _ v ↦ placedCount piece v) z ∂C.data.μ)-
      (∫ z, unionCount z ∂C.data.μ)| ≤ (p : ℝ)*C.control.failure := by
  have he : P.predicted (fun _ v ↦ placedCount piece v) = unionCount :=
    funext decodedUnionIdentification
  rw [← he] at referenceUI ⊢
  exact reportPlan_read_mean C P configurationDecoderMaintenanceCalibration _ (Nat.cast_nonneg _)
    (fun _ v ↦ placedCount_bounds piece v) actualUI referenceUI

end
end MindFormal
