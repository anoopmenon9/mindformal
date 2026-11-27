import MindFormal.Chapters.Ch03.Passage
import MindFormal.Run.LearningCoordinates
import MindFormal.Chapters.Ch06.SearchBarrier
import MindFormal.Run.ScalarGlobalMean
import MindFormal.Run.SearchData
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SE1, SI1: the actual awareness event, on the constructed global full-state path. -/
def LiveSearchData.hit (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : Set Ω :=
  {z | ∃ t ∈ Icc 0 (P.C.horizon : ℝ), P.need ≤
    mindActivity ((P.C.data.toPhysicalNoiseData.globalData z).state t) P.item}

/-- SE1 SE2--SE3: the actual finite-horizon awareness probability is between
the two constructed same-innovation reflected comparison probabilities,
with exactly the enclosure failure charged. The primitive noise and complete
stopped-target hypotheses are LiveSearchData's fields. No independence of the
enclosure event is assumed, and no exact Gaussian formula is asserted. -/
theorem live_SE1 (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) :
    P.C.data.μ.real {z | scalarHit P.need (actualScalarOU
      P.C.data.toPhysicalNoiseData P.C.horizon P.item P.lo z)} - P.C.control.failure ≤
        P.C.data.μ.real P.hit ∧
    P.C.data.μ.real P.hit ≤ P.C.data.μ.real {z | scalarHit P.need (actualScalarOU
      P.C.data.toPhysicalNoiseData P.C.horizon P.item P.hi z)} + P.C.control.failure := by
  exact corridor_scalar_passage_sandwich P.C.control P.item P.need P.lo P.hi P.enclosure

/-- SE1 SE7, SI1 SI2--SI4: the fully constructed scalar passage gives
explicit exponential-gap bounds for actual awareness. All primitive noise,
start, target and positive-horizon assumptions are listed in LiveSearchData;
this theorem constructs ScalarPassage internally, rather than accepting it. -/
theorem live_SE1_exponential (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) :
    scalarPassageLower P.C.horizon (actualScalarRate P.C.data.toPhysicalNoiseData)
      P.sigma P.start P.lo P.need-P.C.control.failure ≤ P.C.data.μ.real P.hit ∧
    P.C.data.μ.real P.hit ≤ scalarPassageUpper P.C.horizon
      (actualScalarRate P.C.data.toPhysicalNoiseData) P.sigma P.start P.hi P.need+
      P.C.control.failure := by
  have h := live_03_2_scalar P.C P.item P.need P.lo P.hi P.start P.sigma P.enclosure
    P.horizon_pos P.lower_nonneg P.upper_nonneg P.start_nonneg P.noise_pos
    P.initial P.brownian P.brownian_spec P.noise_identity
  have he : {z | ∃ t ∈ Icc 0 (P.C.horizon : ℝ), P.need ≤
      (actualScalarPath P.C.data.toPhysicalNoiseData P.C.horizon P.item z).IccExtend
        P.C.horizon.coe_nonneg t} = P.hit := by
    ext z
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    change P.need ≤ Set.IccExtend P.C.horizon.coe_nonneg
      (actualScalarPath P.C.data.toPhysicalNoiseData P.C.horizon P.item z) t ↔ _
    rw [Set.IccExtend_of_mem P.C.horizon.coe_nonneg _ ht]
    rfl
  simpa only [he] using h

/-- SE1 SE19: standard-normal upper tail used in the tangent/chord formulas. -/
def searchNormalTail (x : ℝ) : ℝ := (gaussianReal 0 1).real (Ici x)

/-- SE1 SE19: the Brownian linear-barrier two-tail expression. -/
def searchLinearBarrier (height slope clock : ℝ) : ℝ :=
  searchNormalTail ((height+slope*clock)/Real.sqrt clock) +
    Real.exp (-2*height*slope)*searchNormalTail ((height-slope*clock)/Real.sqrt clock)

/-- SE1 SE19: the corrected tangent lower expression, never an exact passage function. -/
def LiveSearchData.tangent (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : ℝ :=
  let rate : ℝ := actualScalarRate P.C.data.toPhysicalNoiseData
  searchLinearBarrier ((P.need-P.start)/P.sigma) (rate*(P.need-P.lo)/P.sigma)
    ((Real.exp (2*rate*P.C.horizon)-1)/(2*rate))

/-- SE1 SE19: chord plus floor-reflection allowance, clipped at one. -/
def LiveSearchData.chord (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : ℝ :=
  let rate : ℝ := actualScalarRate P.C.data.toPhysicalNoiseData
  let clock := (Real.exp (2*rate*P.C.horizon)-1)/(2*rate)
  min 1 (searchLinearBarrier ((P.need-P.start)/P.sigma)
    ((P.need-P.hi)*(Real.exp (rate*P.C.horizon)-1)/(P.sigma*clock)) clock +
    min 1 (2*searchNormalTail (P.start/(P.sigma*Real.sqrt clock))))

/-- SE1 SE19: with below-bar targets and start, the exact missing
reflectedBarrierComparison supplies ONLY the two constructed OU comparison
bounds (Brownian time change, linear-barrier identity and floor allowance).
It is not proved here. The actual-run bracket and its FULL tangent error
then follow with the corridor price; the tangent is not asserted exact. -/
theorem live_SE1_tangent (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (_hlo : P.lo < P.need) (_hhi : P.hi < P.need)
    (_hs : P.start < P.need)
    (reflectedBarrierComparison :
      P.tangent ≤ P.C.data.μ.real {z | scalarHit P.need (actualScalarOU
        P.C.data.toPhysicalNoiseData P.C.horizon P.item P.lo z)} ∧
      P.C.data.μ.real {z | scalarHit P.need (actualScalarOU
        P.C.data.toPhysicalNoiseData P.C.horizon P.item P.hi z)} ≤ P.chord) :
    P.tangent-P.C.control.failure ≤ P.C.data.μ.real P.hit ∧
      P.C.data.μ.real P.hit ≤ P.chord+P.C.control.failure ∧
      P.C.data.μ.real P.hit-P.tangent ≤ P.chord-P.tangent+P.C.control.failure := by
  have h := live_SE1 P
  constructor
  · linarith [h.1,reflectedBarrierComparison.1]
  · constructor <;> linarith [h.2,reflectedBarrierComparison.2]

/-- SI1 SI2: the maintained complete target ceiling is in LiveSearchData.
If its upper deterministic comparison stays below need (the displayed peak
condition), actual finite-horizon passage has the rare exponential upper
bound plus the constructed enclosure price. This asserts no global mean. -/
theorem live_SI1 (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩))
    (maintainedBarrier : max P.start
      (referenceActivity (actualScalarRate P.C.data.toPhysicalNoiseData)
        P.hi P.start P.C.horizon) < P.need) :
    P.C.data.μ.real P.hit ≤ scalarPassageFailure P.C.horizon P.sigma
      (P.need-max P.start (referenceActivity
        (actualScalarRate P.C.data.toPhysicalNoiseData) P.hi P.start P.C.horizon)) +
        P.C.control.failure := by
  have h := (live_SE1_exponential P).2
  unfold scalarPassageUpper at h
  rw [ite_eq_left maintainedBarrier] at h
  have hm := min_le_right 1 (scalarPassageFailure P.C.horizon P.sigma
    (P.need-max P.start (referenceActivity
      (actualScalarRate P.C.data.toPhysicalNoiseData) P.hi P.start P.C.horizon)))
  linarith

end
end MindFormal
