import MindFormal.Chapters.Ch03.Optimizer
import MindFormal.Run.ChapterBundles
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.16 (16.5): source floor count on the reachable branch, computed
from test duration, remaining pause and the x-a_v v effective threshold. -/
def sourcePressCount (D r ν target start ω av v θ : ℝ) : ℕ :=
  Int.toNat (1+⌊(D-max r (passageTime ν target start (ω+av*v)))/θ⌋)

/-- 02.16 (16.5): a constructed test/baseline pair and the exact source
floor-count parameters. nativePressFloorIdentification is the named missing
proof of count-boundary clearance and persistent eligibility after release,
including the baseline count; it is explicitly supplied, not hidden inside
a mean-order premise. Defined trials use actual positive total counts. -/
structure LivePressCase where
  C : LiveData Ω N n T Λ J 𝒩
  baselineRun : LiveData Ω N n T Λ J 𝒩
  press : Fin N
  D : ℝ
  r : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  ω : ℝ
  av : ℝ
  v : ℝ
  npress : ℕ
  count_formula : npress = sourcePressCount D r ν target start ω av v (C.data.pause false)
  baseline : ℕ
  baseline_positive : 0 < baseline
  defined : Set Ω
  defined_eq : defined = {z | 0 < C.count press z+baselineRun.count press z}
  defined_measurable : MeasurableSet defined
  defined_positive : 0 < C.data.μ.real defined
  nativePressFloorIdentification : ∀ z ∈ C.good,
    C.count press z = npress ∧ baselineRun.count press z = baseline
  integrable_ratio : Integrable (C.pressRatio baselineRun press) (cond C.data.μ defined)
  failure_lt_one : C.control.failure < 1

/-- 02.16 (16.5): the conditional actual suppression-ratio mean. -/
def LivePressCase.mean
    (P : LivePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : ℝ :=
  ∫ z, P.C.pressRatio P.baselineRun P.press z ∂(cond P.C.data.μ P.defined)

/-- 02.16 (16.5): the source reference count ratio n/(n+B0). -/
def LivePressCase.ratio
    (P : LivePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : ℝ :=
  (P.npress : ℝ)/((P.npress : ℝ)+(P.baseline : ℝ))

/-- 02.16 (16.5) mean order: the source strict ratio gap exceeds
epsilonC/(1-epsilonC)+epsilonS/(1-epsilonS). For the constructed test and
baseline runs, positive defined-trial groups, integrable bounded ratios and
the explicitly supplied nativePressFloorIdentification of each case, the
compound conditional mean ratio is larger. No no-press trial is zero-filled
into either conditional mean. The floor identification remains unproved. -/
theorem live_02_16_order
    (compound single : LivePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩))
    (sourceRatioMargin : single.C.control.failure/(1-single.C.control.failure)+
      compound.C.control.failure/(1-compound.C.control.failure) < compound.ratio-single.ratio) :
    single.mean < compound.mean := by
  have hc := live_02_16 compound.C compound.baselineRun compound.press compound.defined
    compound.defined_eq compound.defined_measurable compound.defined_positive
    compound.npress compound.baseline compound.baseline_positive
    compound.nativePressFloorIdentification compound.integrable_ratio
  have hs := live_02_16 single.C single.baselineRun single.press single.defined
    single.defined_eq single.defined_measurable single.defined_positive
    single.npress single.baseline single.baseline_positive
    single.nativePressFloorIdentification single.integrable_ratio
  have ec : 0 ≤ compound.C.control.failure :=
    measureReal_nonneg.trans (live_good_spec compound.C).2.2
  have es : 0 ≤ single.C.control.failure :=
    measureReal_nonneg.trans (live_good_spec single.C).2.2
  have bc : compound.C.control.failure ≤
      compound.C.control.failure/(1-compound.C.control.failure) :=
    (le_div_iff₀ (sub_pos.mpr compound.failure_lt_one)).mpr
      (by nlinarith [sq_nonneg compound.C.control.failure])
  have bs : single.C.control.failure ≤ single.C.control.failure/(1-single.C.control.failure) :=
    (le_div_iff₀ (sub_pos.mpr single.failure_lt_one)).mpr
      (by nlinarith [sq_nonneg single.C.control.failure])
  change compound.ratio-compound.C.control.failure ≤ compound.mean ∧ _ at hc
  change _ ∧ single.mean ≤ single.ratio+single.C.control.failure at hs
  linarith [hc.1,hs.2]

/-- 02.19 F7--F9: a fan condition with its actual global correct-label
population and explicit unrestricted completion/L2/second-moment hypotheses.
The only source-to-reference gap is window.fanScoreCalibration. -/
structure LiveFanMeanCase where
  C : LiveData Ω N n T Λ J 𝒩
  slot : ℕ
  answer : Fin N
  window : LiveFanWindow C slot answer
  correct : Set Ω
  correct_eq : correct = {z |
    ((C.data.toPhysicalNoiseData.globalData z).event false slot).map Prod.snd = some answer}
  measurable : MeasurableSet correct
  positive : 0 < C.data.μ.real correct
  completion : ∀ᵐ z ∂(cond C.data.μ correct),
    (C.data.toPhysicalNoiseData.globalData z).event false slot ≠ none
  tailL2 : MemLp (C.latency slot) 2 (cond C.data.μ correct)
  M : ℝ
  moment_nonneg : 0 ≤ M
  secondMoment : (∫ z, C.latency slot z^2 ∂(cond C.data.μ correct)) ≤ M^2

/-- 02.19 F9: the actual unrestricted latency mean conditional on a
correct global report, including correct reports later than the horizon. -/
def LiveFanMeanCase.mean
    (F : LiveFanMeanCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : ℝ :=
  ∫ z, F.C.latency F.slot z ∂(cond F.C.data.μ F.correct)

/-- 02.19 F9 source strict mean order: LH(1-epsilonH)>UL+ML sqrt(epsilonL)
implies the larger fan has the larger actual correct-trial mean. Both cases
carry the named inverse-read/learned-reference calibration, actual global
correct-label groups, AE completion and conditional second moments. These
tail hypotheses remain independent of the finite-horizon corridor. -/
theorem live_02_19_order
    (high low : LiveFanMeanCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩))
    (sourceMeanMargin : low.window.upper+low.M*Real.sqrt low.C.control.failure <
      high.window.lower*(1-high.C.control.failure)) : low.mean < high.mean := by
  have bound (F : LiveFanMeanCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) :=
    live_02_19_mean F.C F.slot F.answer F.window F.correct F.measurable F.positive
      (fun z hz ↦ by rw [F.correct_eq]; exact live_act_global_label F.C F.slot F.answer hz)
      F.completion F.tailL2 F.moment_nonneg F.secondMoment
  have hh := (bound high).1
  have hl := (bound low).2
  change _ ≤ high.mean at hh
  change low.mean ≤ _ at hl
  linarith

/-- 02.19 F8, 03.18 FR10--FR12: on the product of two probability
populations the union failure is at most p+q. Measurable good sets and each
population's OWN failure bound are supplied; no independence between its
good event, preparation, latency or rating is asserted. -/
theorem live_product_good {Ψ : Type*} [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set Ω) (B : Set Ψ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {p q : ℝ} (hp : μ.real Aᶜ ≤ p) (hq : ν.real Bᶜ ≤ q) :
    1-(p+q) ≤ (μ.prod ν).real (A ×ˢ B) := by
  rw [measureReal_prod_prod]
  have ha := probReal_add_probReal_compl (μ := μ) hA
  have hb := probReal_add_probReal_compl (μ := ν) hB
  have ea : μ.real A = 1-μ.real Aᶜ := by linarith
  have eb : ν.real B = 1-ν.real Bᶜ := by linarith
  have hn : 0 ≤ μ.real Aᶜ*ν.real Bᶜ := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [ea,eb]
  nlinarith

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.16, for any case of noise: admission-and-adapter: C and baselineRun are admitted frozen
experiments. Own conditions: source count parameters D,r,ν,target,start,ω,av,v,
press,npress,count_formula,baseline,baseline_positive, the defined-trial event
defined, its defined_eq, defined_measurable and defined_positive,
integrable_ratio and failure_lt_one. The sole
supplied identification is nativePressFloorIdentification, kept explicitly. -/
structure NoisePressCase where
  C : NoiseFrozen Ω N n T Λ J 𝒩
  baselineRun : NoiseFrozen Ω N n T Λ J 𝒩
  press : Fin N
  D : ℝ
  r : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  ω : ℝ
  av : ℝ
  v : ℝ
  npress : ℕ
  count_formula : npress = sourcePressCount D r ν target start ω av v (C.run.data.pause false)
  baseline : ℕ
  baseline_positive : 0 < baseline
  defined : Set Ω
  defined_eq : defined = {z | 0 < C.run.count press z+baselineRun.run.count press z}
  defined_measurable : MeasurableSet defined
  defined_positive : 0 < C.run.data.μ.real defined
  /-- Supplied step: native test and baseline press counts equal the source floors. -/
  nativePressFloorIdentification : ∀ z ∈ C.run.good,
    C.run.count press z = npress ∧ baselineRun.run.count press z = baseline
  integrable_ratio : Integrable (C.run.pressRatio baselineRun.run press) (cond C.run.data.μ defined)
  failure_lt_one : C.run.control.failure < 1

/-- 02.16: the older comparison certificate is computed with both runs coming
from admittedData. Its source floor identification remains supplied. -/
def NoisePressCase.run
    (P : NoisePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) :
    LivePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩) where
  C := P.C.run
  baselineRun := P.baselineRun.run
  press := P.press
  D := P.D
  r := P.r
  ν := P.ν
  target := P.target
  start := P.start
  ω := P.ω
  av := P.av
  v := P.v
  npress := P.npress
  count_formula := P.count_formula
  baseline := P.baseline
  baseline_positive := P.baseline_positive
  defined := P.defined
  defined_eq := P.defined_eq
  defined_measurable := P.defined_measurable
  defined_positive := P.defined_positive
  nativePressFloorIdentification := P.nativePressFloorIdentification
  integrable_ratio := P.integrable_ratio
  failure_lt_one := P.failure_lt_one

/-- 02.16: admission-and-adapter: C and baselineRun are admitted frozen
experiments. Own conditions: source count parameters D,r,ν,target,start,ω,av,v,
press,npress,count_formula,baseline,baseline_positive, the defined-trial event
defined, its defined_eq, defined_measurable and defined_positive,
integrable_ratio and failure_lt_one. The sole
supplied identification is nativePressFloorIdentification, kept explicitly. -/
structure AdmittedPressCase where
  C : AdmittedFrozen Ω N n T Λ J
  baselineRun : AdmittedFrozen Ω N n T Λ J
  press : Fin N
  D : ℝ
  r : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  ω : ℝ
  av : ℝ
  v : ℝ
  npress : ℕ
  count_formula : npress = sourcePressCount D r ν target start ω av v (C.run.data.pause false)
  baseline : ℕ
  baseline_positive : 0 < baseline
  defined : Set Ω
  defined_eq : defined = {z | 0 < C.run.count press z+baselineRun.run.count press z}
  defined_measurable : MeasurableSet defined
  defined_positive : 0 < C.run.data.μ.real defined
  /-- Supplied step: native test and baseline press counts equal the source floors. -/
  nativePressFloorIdentification : ∀ z ∈ C.run.good,
    C.run.count press z = npress ∧ baselineRun.run.count press z = baseline
  integrable_ratio : Integrable (C.run.pressRatio baselineRun.run press) (cond C.run.data.μ defined)
  failure_lt_one : C.run.control.failure < 1

/-- 02.16: the constant-noise press case is the general one at the constant case. -/
def AdmittedPressCase.toNoise
    (P : AdmittedPressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)) :
    NoisePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)
      (𝒩 := constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  ⟨P.C.toNoise, P.baselineRun.toNoise, P.press, P.D, P.r, P.ν, P.target, P.start, P.ω, P.av,
    P.v, P.npress, P.count_formula, P.baseline, P.baseline_positive, P.defined, P.defined_eq,
    P.defined_measurable, P.defined_positive, P.nativePressFloorIdentification,
    P.integrable_ratio, P.failure_lt_one⟩

/-- 02.16: the older comparison certificate is computed with both runs coming
from admittedConstantData. Its source floor identification remains supplied. -/
def AdmittedPressCase.run
    (P : AdmittedPressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)) :
    LivePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)
      (𝒩 := constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  P.toNoise.run

end
end MindFormal
