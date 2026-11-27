import MindFormal.Chapters.Ch03.Selection
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.15 S2--S3: a nonempty sheet's source acquisition and report bounds.
S2's exact target-envelope logarithms define the local endpoints. Native
report indices include any acquisition acts. itemScoreCalibration and
sheetCompletionCalibration explicitly name the still-supplied induction from
attained starts, source target/rival margins, acquisition bounds and release
clocks to the reference score windows; they contain no prescribed act. -/
structure LiveSheetCertificate (C : LiveData Ω N n T Λ J 𝒩) (m : ℕ) where
  slot : Fin (m+1) → ℕ
  answer : Fin (m+1) → Fin N
  rate : ℝ
  need : ℝ
  error : ℝ
  targetLow : Fin (m+1) → ℝ
  targetHigh : Fin (m+1) → ℝ
  startLow : Fin (m+1) → ℝ
  startHigh : Fin (m+1) → ℝ
  releaseLow : Fin (m+1) → ℝ
  releaseHigh : Fin (m+1) → ℝ
  acquisitionLow : Fin (m+1) → ℝ
  acquisitionHigh : Fin (m+1) → ℝ
  headroom : ∀ j, startHigh j+error < need ∧ need < targetLow j-error
  itemScoreCalibration : ∀ j, LiveWindowCalibration C (slot j) (answer j) 0 C.horizon
  sheetCompletionCalibration : LiveWindowCalibration C (slot (Fin.last m)) (answer (Fin.last m))
    (∑ j, (acquisitionLow j + max (releaseLow j)
      (passageTime rate (targetHigh j) (startHigh j) (need-error))))
    (∑ j, (acquisitionHigh j + max (releaseHigh j)
      (passageTime rate (targetLow j) (startLow j) (need+error))))

/-- 03.15 S3: the sheet's lower elapsed bound is the sum of acquisition
lower bounds and S2's own release/crossing lower bounds. -/
def LiveSheetCertificate.lower {C : LiveData Ω N n T Λ J 𝒩} {m : ℕ}
    (S : LiveSheetCertificate C m) : ℝ :=
  ∑ j, (S.acquisitionLow j + max (S.releaseLow j)
    (passageTime S.rate (S.targetHigh j) (S.startHigh j) (S.need-S.error)))

/-- 03.15 S3: the sheet's upper elapsed bound retains every acquisition
and S2 release/crossing upper bound from the attained item states. -/
def LiveSheetCertificate.upper {C : LiveData Ω N n T Λ J 𝒩} {m : ℕ}
    (S : LiveSheetCertificate C m) : ℝ :=
  ∑ j, (S.acquisitionHigh j + max (S.releaseHigh j)
    (passageTime S.rate (S.targetLow j) (S.startLow j) (S.need+S.error)))

/-- 03.15 S3: error count on uncensored actual global report labels.
The completion premises below exclude permanent absence from the scored law. -/
def LiveSheetCertificate.errors {C : LiveData Ω N n T Λ J 𝒩} {m : ℕ}
    (S : LiveSheetCertificate C m) (z : Ω) : ℕ :=
  (Finset.univ.filter (fun j ↦
    ((C.data.toPhysicalNoiseData.globalData z).event false (S.slot j)).map Prod.snd ≠
      some (S.answer j))).card

/-- 03.15 S3: the paper's actual uncensored scored time T(1+2e/n). -/
def LiveSheetCertificate.score {C : LiveData Ω N n T Λ J 𝒩} {m : ℕ}
    (S : LiveSheetCertificate C m) (z : Ω) : ℝ :=
  C.latency (S.slot (Fin.last m)) z*(1+2*(S.errors z : ℝ)/(m+1 : ℕ))

/-- 03.15 S2--S3: the named source-to-reference calibrations imply every
actual global report is correct and the uncensored scored time lies between
the sums of the acquisition/report endpoints, on the constructed good set.
The proof uses the actual native labels; the errors are not assumed zero. -/
theorem live_sheet_on_good (C : LiveData Ω N n T Λ J 𝒩) {m : ℕ}
    (S : LiveSheetCertificate C m) {z : Ω} (hz : z ∈ C.good) :
    S.errors z = 0 ∧ S.score z ∈ Icc S.lower S.upper := by
  have her : S.errors z = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have he := live_act_global_label C (S.slot j) (S.answer j)
      (live_window_on_good C (S.slot j) (S.answer j)
        (S.itemScoreCalibration j).margins (S.itemScoreCalibration j).release hz)
    exact (Finset.mem_filter.mp hj).2 he
  refine ⟨her,?_⟩
  have hw := live_window_on_good C _ _ S.sheetCompletionCalibration.margins
    S.sheetCompletionCalibration.release hz
  have ht := (live_act_latency C _ _ S.lower S.upper hw).1
  simpa [LiveSheetCertificate.score,her] using ht

/-- 03.15 S3: the actual uncensored scored time is nonnegative. Its sign
comes from global native time and the nonnegative actual error penalty. -/
theorem live_sheet_score_nonneg (C : LiveData Ω N n T Λ J 𝒩) {m : ℕ}
    (S : LiveSheetCertificate C m) (z : Ω) : 0 ≤ S.score z := by
  unfold LiveSheetCertificate.score
  exact mul_nonneg (live_latency_nonneg C _ z) (by positivity)

/-- 03.15 S3 finite-horizon clause: two constructed sheets on a common
probability space, with their source S2/S3 calibrations, have the displayed
positive scored delay outside a set of mass at most the sum of their two
computed corridor failures. No second moment or mean inference is used. -/
theorem live_03_15_finite (CI CN : LiveData Ω N n T Λ J 𝒩) {m : ℕ}
    (SI : LiveSheetCertificate CI m) (SN : LiveSheetCertificate CN m)
    (sameMeasure : CN.data.μ = CI.data.μ) (_sourceGap : 0 < SI.lower-SN.upper) :
    CI.data.μ.real (CI.good ∩ CN.good)ᶜ ≤ CI.control.failure+CN.control.failure ∧
      1-(CI.control.failure+CN.control.failure) ≤
        CI.data.μ.real {z | SI.lower-SN.upper ≤ SI.score z-SN.score z} := by
  have hbI := (live_good_spec CI).2.2
  have hbN := (live_good_spec CN).2.2
  rw [sameMeasure] at hbN
  have hb : CI.data.μ.real (CI.good ∩ CN.good)ᶜ ≤ CI.control.failure+CN.control.failure := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hbI hbN)
  refine ⟨hb,?_⟩
  have hg := (live_good_spec CI).1.inter (live_good_spec CN).1
  have hm := probReal_add_probReal_compl (μ := CI.data.μ) hg
  have hs : CI.good ∩ CN.good ⊆ {z | SI.lower-SN.upper ≤ SI.score z-SN.score z} := by
    intro z hz
    have hi := (live_sheet_on_good CI SI hz.1).2.1
    have hn := (live_sheet_on_good CN SN hz.2).2.2
    change SI.lower-SN.upper ≤ SI.score z-SN.score z
    linarith
  have hmass := measureReal_mono (μ := CI.data.μ) hs
  linarith

/-- 03.15 S3 unrestricted-mean clause: the same actual sheets and source
gap, AE completion of every report, integrability of SI, L2 of SN and
E[SN^2]<=M^2, M>=0 and the SOURCE strict inequality (1-p)Delta>M sqrt(p)
give E[SI]>E[SN]. p is the computed joint corridor allowance. Tail and
completion hypotheses are supplied explicitly; the finite theorem does not
imply them. The score uses all uncensored global report labels and times. -/
theorem live_03_15_mean (CI CN : LiveData Ω N n T Λ J 𝒩) {m : ℕ}
    (SI : LiveSheetCertificate CI m) (SN : LiveSheetCertificate CN m)
    (sameMeasure : CN.data.μ = CI.data.μ) (sourceGap : 0 < SI.lower-SN.upper)
    (_completion : ∀ᵐ z ∂CI.data.μ, ∀ j,
      (CI.data.toPhysicalNoiseData.globalData z).event false (SI.slot j) ≠ none ∧
      (CN.data.toPhysicalNoiseData.globalData z).event false (SN.slot j) ≠ none)
    (slowIntegrable : Integrable SI.score CI.data.μ) (fastL2 : MemLp SN.score 2 CI.data.μ)
    {M : ℝ} (hM : 0 ≤ M) (secondMoment : (∫ z, SN.score z^2 ∂CI.data.μ) ≤ M^2)
    (tailMargin : M*Real.sqrt (CI.control.failure+CN.control.failure) <
      (1-(CI.control.failure+CN.control.failure))*(SI.lower-SN.upper)) :
    (∫ z, SN.score z ∂CN.data.μ) < ∫ z, SI.score z ∂CI.data.μ := by
  have hb := (live_03_15_finite CI CN SI SN sameMeasure sourceGap).1
  have hm := live_mean_gap CI.data.μ (CI.good ∩ CN.good)
    ((live_good_spec CI).1.inter (live_good_spec CN).1) SI.score SN.score
    (live_sheet_score_nonneg CI SI) (live_sheet_score_nonneg CN SN)
    slowIntegrable fastL2 sourceGap.le hM secondMoment hb
    (fun z hz ↦ by
      have hi := (live_sheet_on_good CI SI hz.1).2.1
      have hn := (live_sheet_on_good CN SN hz.2).2.2
      linarith)
  rw [sameMeasure]
  linarith

end
end MindFormal
