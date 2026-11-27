import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch02.PressAndFanCases
import MindFormal.Equations.PulseIllustrations
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 2's statements, each for any case of noise meeting the
interface; `Chapters/Ch02` applies each at constant noise. Nothing here is tagged.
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
`result_02_15_reference`. -/
theorem result_02_15_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (l : Λ)
    (γ amplitude duration gap : ℝ) :
    (∫ s in (0 : ℝ)..duration,
      γ * amplitude ^ 2 * (1 - Real.exp (-(experiment.data.data.rate l) * duration)) *
        Real.exp (-(experiment.data.data.rate l) * (gap + s))) =
    γ * amplitude ^ 2 / (experiment.data.data.rate l) * (1 - Real.exp (-(experiment.data.data.rate
      l) * duration)) ^ 2 *
      Real.exp (-(experiment.data.data.rate l) * gap) := by
  exact rectangular_trace_overlap (γ := γ) (amplitude := amplitude) (rate :=
    experiment.data.data.rate l) (duration := duration) (gap := gap) (hr :=
    (experiment.admission.rate_positive l).ne')

/-- For any case of noise. At the constant case this theorem is
`result_02_16_reference`. -/
theorem result_02_16_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (b : Fin n)
    (Q : ℝ)
    {companion feedback weight : ℝ}
    (hc : 0 < companion)
    (hf : 0 < feedback)
    (hw : 0 < weight) :
    weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) -
      weight * Real.exp (-(experiment.data.data.η b) * (Q + companion ^ 2) * feedback) =
      weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) *
        (1 - Real.exp (-(experiment.data.data.η b) * companion ^ 2 * feedback)) ∧
    weight * Real.exp (-(experiment.data.data.η b) * (Q + companion ^ 2) * feedback) <
      weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) := by
  exact companion_kernel_gap (Q := Q) (η := experiment.data.data.η b) (companion := companion)
    (feedback := feedback) (weight := weight) (hη := experiment.admission.learning_positive b) (hc
    := hc) (hf := hf) (hw := hw)

/-- For any case of noise. At the constant case this theorem is
`result_02_17_reference`. -/
theorem result_02_17_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (firstReady secondReady onset : ℝ) :
    max (firstReady + (experiment.data.pause false)) (onset + secondReady) - onset =
      max secondReady (firstReady + (experiment.data.pause false) - onset) := by
  exact second_response_latency (firstReady := firstReady) (secondReady := secondReady) (pause :=
    experiment.data.pause false) (onset := onset)

/-- For any case of noise. At the constant case this theorem is
`result_02_18_reference`. -/
theorem result_02_18_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {target prepared need : ℝ}
    (hp : 0 < prepared)
    (hs : prepared < need)
    (hn : need < target) :
    passageTime (experiment.data.data.activity.ν) target 0 need - passageTime
      (experiment.data.data.activity.ν) target prepared need =
      Real.log (target / (target - prepared)) / (experiment.data.data.activity.ν) ∧
    0 < passageTime (experiment.data.data.activity.ν) target 0 need - passageTime
      (experiment.data.data.activity.ν) target prepared need := by
  exact priming_latency_gain (ν := experiment.data.data.activity.ν) (target := target) (prepared
    := prepared) (need := need) (hν := experiment.data.data.activity.ν_pos) (hp := hp) (hs := hs)
    (hn := hn)

/-- For any case of noise. At the constant case this theorem is
`result_02_19_reference`. -/
theorem result_02_19_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {small large start need : ℝ}
    (hs : start < need)
    (hn : need < small)
    (ht : small < large) :
    passageTime (experiment.data.data.activity.ν) large start need < passageTime
      (experiment.data.data.activity.ν) small start need := by
  exact target_latency_strict (ν := experiment.data.data.activity.ν) (small := small) (large :=
    large) (start := start) (need := need) (hν := experiment.data.data.activity.ν_pos) (hs := hs)
    (hn := hn) (ht := ht)

/-- For any case of noise. At the constant case this theorem is
`result_02_20_reference`. -/
theorem result_02_20_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (target start : ℝ) :
    ReferenceEquation (experiment.data.data.activity.ν) target (referenceActivity
      (experiment.data.data.activity.ν) target start) := by
  exact referenceActivity_solves (ν := experiment.data.data.activity.ν) (target := target) (start
    := start)

/-- For any case of noise. At the constant case this theorem is
`result_02_15_live`. -/
theorem result_02_15_live_general (CF CB : NoiseFrozen Ω N n T Λ J 𝒩)
    (kF kB : ℕ)
    (forward backward : Fin N)
    (hne : forward ≠ backward)
    (EF EB : Set Ω)
    (hEF : MeasurableSet EF)
    (hEB : MeasurableSet EB)
    {aF aB ε LF UF LB UB : ℝ}
    (hF : CF.run.data.μ.real EF = aF)
    (hB : CB.run.data.μ.real EB = aB)
    (hbadF : CF.run.data.μ.real (EF ∩ CF.run.goodᶜ) ≤ aF*ε)
    (hbadB : CB.run.data.μ.real (EB ∩ CB.run.goodᶜ) ≤ aB*ε)
    (opportunityMargin : 1 < (aF+aB)*(1-ε))
    (recallScoreCalibrationF : ∀ z ∈ EF, LiveWindowCalibration CF.run kF forward LF UF)
    (recallScoreCalibrationB : ∀ z ∈ EB, LiveWindowCalibration CB.run kB forward LB UB) :
    CB.run.data.μ.real (CB.run.label kB backward) < CF.run.data.μ.real (CF.run.label kF forward)
      := by
  exact live_02_15 (CF := CF.run) (CB := CB.run) (kF := kF) (kB := kB) (forward := forward)
    (backward := backward) (hne := hne) (EF := EF) (EB := EB) (hEF := hEF) (hEB := hEB) (aF := aF)
    (aB := aB) (ε := ε) (LF := LF) (UF := UF) (LB := LB) (UB := UB) (hF := hF) (hB := hB) (hbadF
    := hbadF) (hbadB := hbadB) (recallScoreCalibrationF := recallScoreCalibrationF)
    (recallScoreCalibrationB := recallScoreCalibrationB) (opportunityMargin := opportunityMargin)

/-- For any case of noise. At the constant case this theorem is
`result_02_16_live`. -/
theorem result_02_16_live_general (C B : NoiseFrozen Ω N n T Λ J 𝒩)
    (i : Fin N)
    (definedTrials : Set Ω)
    (hdefined : definedTrials = {z | 0 < C.run.count i z+B.run.count i z})
    (hd : MeasurableSet definedTrials)
    (hpos : 0 < C.run.data.μ.real definedTrials)
    (npress baseline : ℕ)
    (hb : 0 < baseline)
    (hi : Integrable (C.run.pressRatio B.run i) (cond C.run.data.μ definedTrials))
    (nativePressFloorIdentification : ∀ z ∈ C.run.good,
      C.run.count i z = npress ∧ B.run.count i z = baseline) :
    let r := (npress : ℝ)/((npress : ℝ)+(baseline : ℝ))
    r-C.run.control.failure ≤ ∫ z, C.run.pressRatio B.run i z ∂(cond C.run.data.μ definedTrials) ∧
    (∫ z, C.run.pressRatio B.run i z ∂(cond C.run.data.μ definedTrials)) ≤ r+C.run.control.failure
      := by
  exact live_02_16 (C := C.run) (B := B.run) (i := i) (definedTrials := definedTrials) (hdefined
    := hdefined) (hd := hd) (hpos := hpos) (npress := npress) (baseline := baseline) (hb := hb)
    (nativePressFloorIdentification := nativePressFloorIdentification) (hi := hi)

/-- For any case of noise. At the constant case this theorem is
`result_02_16_live_order`. -/
theorem result_02_16_live_order_general (compound single : NoisePressCase (Ω := Ω) (N := N) (n :=
    n) (T
  := T) (Λ := Λ) (J := J) (𝒩 := 𝒩))
    (sourceRatioMargin : single.run.C.control.failure/(1-single.run.C.control.failure)+
      compound.run.C.control.failure/(1-compound.run.C.control.failure) <
        compound.run.ratio-single.run.ratio) :
    single.run.mean < compound.run.mean := by
  exact live_02_16_order (compound := compound.run) (single := single.run) (sourceRatioMargin :=
    sourceRatioMargin)

/-- For any case of noise. At the constant case this theorem is
`result_02_17_live`. -/
theorem result_02_17_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (i j : Fin N)
    (s r₁minus r₁plus r₂minus r₂plus : ℝ)
    (first : LiveWindowMargins C.run i r₁minus r₁plus)
    (hfirst : first.phase = 0)
    (postTargetScoreCalibration : LiveWindowMargins C.run j (s+r₂minus)
      (max (s+r₂plus) (r₁plus+C.run.data.pause false)))
    (hphase : postTargetScoreCalibration.phase ≤ r₁minus+C.run.data.pause false) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (C.run.record 1 z).2 = Sum.inl j ∧
      (C.run.record 1 z).1-s ∈ Icc (max r₂minus (r₁minus+C.run.data.pause false-s))
        (max r₂plus (r₁plus+C.run.data.pause false-s))} := by
  exact live_02_17 (C := C.run) (i := i) (j := j) (s := s) (r₁minus := r₁minus) (r₁plus := r₁plus)
    (r₂minus := r₂minus) (r₂plus := r₂plus) (first := first) (hfirst := hfirst)
    (postTargetScoreCalibration := postTargetScoreCalibration) (hphase := hphase)

/-- For any case of noise. At the constant case this theorem is
`result_02_18_live`. -/
theorem result_02_18_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (k : ℕ)
    (correct sensory : Fin N)
    {L U : ℝ}
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory))+
        C.run.control.error < C.run.data.reads.awarenessBar)
    (orientationScoreCalibration : LiveWindowCalibration C.run k correct L U) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act k correct L U ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl sensory)) <
          C.run.data.reads.awarenessBar} := by
  exact live_02_18 (C := C.run) (k := k) (correct := correct) (sensory := sensory) (L := L) (U :=
    U) (orientationScoreCalibration := orientationScoreCalibration) (sensoryMargin :=
    sensoryMargin)

/-- For any case of noise. At the constant case this theorem is
`result_02_19_live_finite`. -/
theorem result_02_19_live_finite_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (k : ℕ)
    (i : Fin N)
    (F : LiveFanWindow C.run k i) :
    C.run.good ⊆ C.run.act k i F.lower F.upper ∧
      1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act k i F.lower F.upper) := by
  exact live_02_19_finite (C := C.run) (k := k) (i := i) (F := F)

/-- For any case of noise. At the constant case this theorem is
`result_02_19_live_mean`. -/
theorem result_02_19_live_mean_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (k : ℕ)
    (i : Fin N)
    (F : LiveFanWindow C.run k i)
    (correctTrials : Set Ω)
    (hc : MeasurableSet correctTrials)
    (hp : 0 < C.run.data.μ.real correctTrials)
    (scoredCorrectWindow : C.run.act k i F.lower F.upper ⊆ correctTrials)
    (tailL2 : MemLp (C.run.latency k) 2 (cond C.run.data.μ correctTrials))
    {M : ℝ}
    (hM : 0 ≤ M)
    (conditionalSecondMoment : (∫ z, C.run.latency k z^2 ∂(cond C.run.data.μ correctTrials)) ≤
      M^2) :
    F.lower*(1-C.run.control.failure) ≤ ∫ z, C.run.latency k z ∂(cond C.run.data.μ correctTrials)
      ∧
      (∫ z, C.run.latency k z ∂(cond C.run.data.μ correctTrials)) ≤
        F.upper+M*Real.sqrt C.run.control.failure := by
  have hne : C.run.data.μ correctTrials ≠ 0 := by
    intro h; have : C.run.data.μ.real correctTrials = 0 := by simp [Measure.real,h]
    linarith
  let := cond_isProbabilityMeasure (μ := C.run.data.μ) hne
  have hf := (live_02_19_finite C.run k i F).1
  have hg := live_good_spec C.run
  have hbad := live_cond_failure_of_good_subset C.run.data.μ correctTrials C.run.good hc hg.1 hp
    (hf.trans scoredCorrectWindow) hg.2.2
  have hl : 0 ≤ F.lower := add_nonneg F.onset_nonneg
    (F.release_nonneg.trans (le_max_left _ _))
  have hu : 0 ≤ F.upper := add_nonneg F.onset_nonneg
    ((F.release_nonneg.trans F.release_order).trans (le_max_left _ _))
  exact live_window_mean (cond C.run.data.μ correctTrials) C.run.good hg.1 (C.run.latency k)
    (live_latency_nonneg C.run k) tailL2 hl hu hM conditionalSecondMoment hbad
    (fun z hz ↦ (live_act_latency C.run k i F.lower F.upper (hf hz)).1)

/-- For any case of noise. At the constant case this theorem is
`result_02_19_live_finite_order`. -/
theorem result_02_19_live_finite_order_general (CH CL : NoiseFrozen Ω N n T Λ J 𝒩)
    (kH kL : ℕ)
    (iH iL : Fin N)
    (FH : LiveFanWindow CH.run kH iH)
    (FL : LiveFanWindow CL.run kL iL) :
    1-(CH.run.control.failure+CL.run.control.failure) ≤
      (CH.run.data.μ.prod CL.run.data.μ).real {z | FH.lower-FL.upper ≤
        CH.run.latency kH z.1-CL.run.latency kL z.2} := by
  have hm := live_product_good CH.run.data.μ CL.run.data.μ CH.run.good CL.run.good
    (live_good_spec CH.run).1 (live_good_spec CL.run).1 (live_good_spec CH.run).2.2
      (live_good_spec CL.run).2.2
  refine hm.trans (measureReal_mono ?_)
  intro z hz
  have hh := (live_act_latency CH.run kH iH FH.lower FH.upper
    ((live_02_19_finite CH.run kH iH FH).1 hz.1)).1.1
  have hl := (live_act_latency CL.run kL iL FL.lower FL.upper
    ((live_02_19_finite CL.run kL iL FL).1 hz.2)).1.2
  change FH.lower-FL.upper ≤ CH.run.latency kH z.1-CL.run.latency kL z.2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_1_live`. -/
theorem result_02_1_live_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (t : ℝ) (i : Fin N) :
    let G := E.data.toPhysicalNoiseData.globalData z
    let d := E.data.toPhysicalNoiseData.data
    0 ≤ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (G.input t) (G.pulse t) (G.state t)) i ∧
    normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (G.input t) (G.pulse t) (G.state t)) i < 1-d.activity.g := by
  exact assembledTarget_bounds _ _ _ _ _

/-- For any case of noise. At the constant case this theorem is
`result_02_9_live`. -/
theorem result_02_9_live_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (t : ℝ) (a : T) :
    let G := E.data.toPhysicalNoiseData.globalData z
    let d := E.data.toPhysicalNoiseData.data
    Matrix.rank (fun (i : Fin N) (b : Fin n) ↦
      assembledDrift d (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (i,b,a))))) ≤ 1 := by
  dsimp only
  let G := E.data.toPhysicalNoiseData.globalData z
  let d := E.data.toPhysicalNoiseData.data
  have h := valueDrift_rank_le_one
    (fun i ↦ d.presence (mindTrace (G.state t) i))
    (fun b ↦ d.η b * d.response (assembledResidual d (G.input t) (G.state t) a) b)
  convert h using 1
  congr 1
  ext i b
  simp only [valueDrift, Matrix.vecMulVec_apply, assembledDrift,
    Sum.elim_inr, Sum.elim_inl, mul_assoc, G, d]

/-- For any case of noise. At the constant case this theorem is
`result_02_12_live`. -/
theorem result_02_12_live_general (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    E.data.toPhysicalNoiseData.EvaluatedCompleteRun := by
  exact completeRun_constantAmplitude E.data

/-- For any case of noise. At the constant case this theorem is
`result_02_20_live`. -/
theorem result_02_20_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩) :
    Nonempty (FrozenTubeFamily C.experiment.data.toPhysicalNoiseData
      C.reference C.control
      ⟨C.experiment.admission.attention_lipschitz,
        C.experiment.admission.output_lipschitz⟩) := by
  exact constantAmplitude_frozenTubes _ _ _ _

/-- For any case of noise. At the constant case this theorem is
`result_02_9_clause_3`. -/
theorem result_02_9_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (t : ℝ) (i h : Fin N) (b : Fin n) (a : T) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    G.p t h * mindValue (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)) i b a -
      G.p t i *
        mindValue (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)) h b a = 0 := by
  let G := experiment.data.toPhysicalNoiseData.globalData z
  simpa [valueDrift, Matrix.vecMulVec_apply, PhysicalGlobalData.p,
    PhysicalGlobalData.r, assembledDrift, mindValue, mul_assoc] using
    valueDrift_proportional (G.p t)
      (fun c ↦ G.data.η c * G.data.response
        (assembledResidual G.data (G.input t) (G.state t) a) c) i h b

/-- For any case of noise. At the constant case this theorem is
`result_02_12_clause_3`. -/
theorem result_02_12_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (H : ℝ≥0) (c : Bool) :
    Set.Finite {j | censorNativeEvent H
      ((experiment.data.toPhysicalNoiseData.globalData z).event c j) ≠ none} ∧
    Set.ncard {j | censorNativeEvent H
      ((experiment.data.toPhysicalNoiseData.globalData z).event c j) ≠ none} ≤
      1 + ⌊(H : ℝ) / experiment.data.pause c⌋₊ := by
  exact physicalGlobal_event_count (experiment.data.toPhysicalNoiseData.globalData z) H c

end
end MindFormal
