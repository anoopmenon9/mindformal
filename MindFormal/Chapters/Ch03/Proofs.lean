import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch02.PressAndFanCases
import MindFormal.Equations.TargetCompletion
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 3's statements, each for any case of noise meeting the
interface; `Chapters/Ch03` applies each at constant noise. Nothing here is tagged.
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
`result_03_1_reference`. -/
theorem result_03_1_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Out : Type*}
    [MeasurableSpace Out]
    (value : Out) :
    observationDistribution ⟨fun _ ↦ value, measurable_const⟩ (experiment.data.μ) = Measure.dirac
      value := by
  exact constant_observation_distribution (Run := Ω) (Out := Out) (μ := experiment.data.μ) (value
    := value)

/-- For any case of noise. At the constant case this theorem is
`result_03_7_reference`. -/
theorem result_03_7_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {a b h k : ℝ}
    (hh : 0 < h)
    (ha : h < a)
    (hk : 0 < k)
    (hb : k < b) :
    passageTime (experiment.data.data.activity.ν) a 0 h ≤ passageTime
      (experiment.data.data.activity.ν) b 0 k ↔ h / a ≤ k / b := by
  exact reference_race_from_rest (ν := experiment.data.data.activity.ν) (a := a) (b := b) (h := h)
    (k := k) (hν := experiment.data.data.activity.ν_pos) (hh := hh) (ha := ha) (hk := hk) (hb :=
    hb)

/-- For any case of noise. At the constant case this theorem is
`result_03_12_reference`. -/
theorem result_03_12_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {N : ℕ}
    (target : Fin N → ℝ)
    (read : ℝ → ℝ)
    {ω H : ℝ}
    (ha : ∀ j, 0 ≤ target j)
    (hc : Continuous read)
    (hm : MonotoneOn read (Set.Ici 0))
    (hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x})
    (hn : 0 < scoreRequirement read ω)
    (i : Fin N)
    (hi : scoreRequirement read ω < target i)
    (hmax : ∀ j, target j ≤ target i)
    (hp : ∀ j, target j = target i → i ≤ j)
    (hH : passageTime (experiment.data.data.activity.ν) (target i) 0 (scoreRequirement read ω) ≤
      H)
    (search : NativeSearch
      (fun t j ↦ read (referenceActivity (experiment.data.data.activity.ν) (target j) 0 t) - ω)
      (fun t j ↦ read (referenceActivity (experiment.data.data.activity.ν) (target j) 0 t)) 0 H) :
    search.event = some (passageTime (experiment.data.data.activity.ν) (target i) 0
      (scoreRequirement read ω), i) := by
  exact largest_target_native (N := N) (target := target) (read := read) (ν :=
    experiment.data.data.activity.ν) (ω := ω) (H := H) (hν := experiment.data.data.activity.ν_pos)
    (ha := ha) (hc := hc) (hm := hm) (hne := hne) (hn := hn) (i := i) (hi := hi) (hmax := hmax)
    (hp := hp) (hH := hH) (search := search)

/-- For any case of noise. At the constant case this theorem is
`result_03_14_reference`. -/
theorem result_03_14_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (a c t : ℝ)
    (d : ℕ) :
    HasDerivAt (depthEnvelope a c (experiment.data.data.activity.ν) (d + 1))
      ((experiment.data.data.activity.ν) * c * depthEnvelope a c (experiment.data.data.activity.ν)
      d t) t := by
  exact depthEnvelope_step (a := a) (c := c) (ν := experiment.data.data.activity.ν) (t := t) (d :=
    d)

/-- For any case of noise. At the constant case this theorem is
`result_03_19_reference`. -/
theorem result_03_19_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {N : ℕ}
    (target start need U : Fin N → ℝ)
    (hs : ∀ j, start j < need j) :
    (∃ i, (∃ t, FirstAt (fun j ↦ referenceActivity (experiment.data.data.activity.ν) (target j)
      (start j)) need t i) ∧
      (∀ j, U j ≤ U i)) ↔
    (∃ i, ReachableWinner target start need i ∧ (∀ j, U j ≤ U i)) := by
  exact highestValue_mixed_iff (N := N) (ν := experiment.data.data.activity.ν) (target := target)
    (start := start) (need := need) (U := U) (hν := experiment.data.data.activity.ν_pos) (hs :=
    hs)

/-- For any case of noise. At the constant case this theorem is
`result_03_12_live`. -/
theorem result_03_12_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (i : Fin N)
    (aStar γ h : ℝ)
    (hread : LiveActivityRead C.run h)
    (hout : C.run.data.reads.outputs i = true)
    (herr : C.run.control.error < min (h*γ/(2*aStar-γ)) ((aStar-h)/2))
    (heldTargetCalibration :
      h+min (h*γ/(2*aStar-γ)) ((aStar-h)/2) ≤
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg C.run.horizon (.inr (.inl i)) ∧
      ∀ j, j ≠ i → C.run.data.reads.outputs j = true → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl j)) ≤
          h-min (h*γ/(2*aStar-γ)) ((aStar-h)/2)) :
    1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 i 0 C.run.horizon) := by
  exact (live_activity_winner C.run i hread hout herr heldTargetCalibration.1
    heldTargetCalibration.2).2

/-- For any case of noise. At the constant case this theorem is
`result_03_14_live`. -/
theorem result_03_14_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (head : Fin N)
    {h μ : ℝ}
    (hread : LiveActivityRead C.run h)
    (hout : C.run.data.reads.outputs head = true)
    (herr : C.run.control.error < μ)
    (D3winner : h+μ ≤
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg C.run.horizon (.inr (.inl head)))
    (D3rivals : ∀ j, j ≠ head → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl j)) ≤ h-μ) :
    1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 head 0 C.run.horizon) := by
  exact live_03_14 (C := C.run) (head := head) (h := h) (μ := μ) (hread := hread) (hout := hout)
    (herr := herr) (D3winner := D3winner) (D3rivals := D3rivals)

/-- For any case of noise. At the constant case this theorem is
`result_03_19_live`. -/
theorem result_03_19_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (winner : Fin N)
    {μ : ℝ}
    (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar+μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar-μ) :
    C.run.good ⊆ C.run.act 0 winner 0 C.run.horizon ∧
      1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 winner 0 C.run.horizon) := by
  exact live_03_19 (C := C.run) (winner := winner) (μ := μ) (hout := hout) (herr := herr)
    (OC13winner := OC13winner) (OC13rivals := OC13rivals)

/-- For any case of noise. At the constant case this theorem is
`result_03_19_live_value`. -/
theorem result_03_19_live_value_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (winner : Fin N)
    (w : Fin n → ℝ)
    (τ : T)
    {μ : ℝ}
    (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar+μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar-μ)
    (OC14 : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      2*(∑ b, |w b|)*C.run.control.error <
        C.run.referenceUtility w τ winner t-C.run.referenceUtility w τ j t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act 0 winner 0 C.run.horizon ∧
      ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.utility w τ j z t < C.run.utility w τ winner z t} := by
  exact live_03_19_value (C := C.run) (winner := winner) (w := w) (τ := τ) (μ := μ) (hout := hout)
    (herr := herr) (OC13winner := OC13winner) (OC13rivals := OC13rivals) (OC14 := OC14)

/-- For any case of noise. At the constant case this theorem is
`result_03_2_live_killed`. -/
theorem result_03_2_live_killed_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    {S : Type*}
    [MeasurableSpace S]
    (times : ℕ → ℝ≥0)
    (history : ℕ → Ω → S)
    (hhistory : ∀ k, Measurable (history k))
    (killed : ProbabilityTheory.Kernel S S)
    (k : ℕ)
    (killedKernelIdentification : ∀ k,
      C.run.survivingLaw times history (k+1) =
        (C.run.survivingLaw times history k).bind (fun s ↦ killed s)) :
    C.run.survivingLaw times history k =
      (fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
        (C.run.survivingLaw times history 0) ∧
      C.run.data.μ (C.run.safe (times k)) =
        ((fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
          (C.run.survivingLaw times history 0)) univ := by
  exact live_03_2_killed (C := C.run) (S := S) (times := times) (history := history) (hhistory :=
    hhistory) (killed := killed) (killedKernelIdentification := killedKernelIdentification) (k :=
    k)

/-- For any case of noise. At the constant case this theorem is
`result_03_7_live_probability`. -/
theorem result_03_7_live_probability_general (C : NoiseFrozen Ω N n T Λ J 𝒩) :
    C.run.qualifies C.run.horizon ⊆ C.run.hit ∧
      C.run.data.μ.real C.run.hit-C.run.data.μ.real (C.run.qualifies C.run.horizon) =
        C.run.data.μ.real (C.run.hit \ C.run.qualifies C.run.horizon) := by
  exact live_03_7_probability (C := C.run)

/-- For any case of noise. At the constant case this theorem is
`result_03_7_live_recent`. -/
theorem result_03_7_live_recent_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    {z : Ω}
    (hz : z ∈ C.run.qualifies C.run.horizon) :
    ∃ k t i, C.run.record k z = (t,Sum.inl i) ∧
      (C.run.horizon : ℝ)-C.run.data.pause false < t ∧ t ≤ C.run.horizon := by
  exact live_03_7_recent (C := C.run) (z := z) (hz := hz)

/-- For any case of noise. At the constant case this theorem is
`result_03_15_live_finite`. -/
theorem result_03_15_live_finite_general (CI CN : NoiseFrozen Ω N n T Λ J 𝒩)
    {m : ℕ}
    (SI : LiveSheetCertificate CI.run m)
    (SN : LiveSheetCertificate CN.run m)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) :
    CI.run.data.μ.real (CI.run.good ∩ CN.run.good)ᶜ ≤
      CI.run.control.failure+CN.run.control.failure ∧
      1-(CI.run.control.failure+CN.run.control.failure) ≤
        CI.run.data.μ.real {z | SI.lower-SN.upper ≤ SI.score z-SN.score z} := by
  have hbI := (live_good_spec CI.run).2.2
  have hbN := (live_good_spec CN.run).2.2
  rw [sameMeasure] at hbN
  have hb : CI.run.data.μ.real (CI.run.good ∩ CN.run.good)ᶜ ≤
    CI.run.control.failure+CN.run.control.failure := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hbI hbN)
  refine ⟨hb,?_⟩
  have hg := (live_good_spec CI.run).1.inter (live_good_spec CN.run).1
  have hm := probReal_add_probReal_compl (μ := CI.run.data.μ) hg
  have hs : CI.run.good ∩ CN.run.good ⊆ {z | SI.lower-SN.upper ≤ SI.score z-SN.score z} := by
    intro z hz
    have hi := (live_sheet_on_good CI.run SI hz.1).2.1
    have hn := (live_sheet_on_good CN.run SN hz.2).2.2
    change SI.lower-SN.upper ≤ SI.score z-SN.score z
    linarith
  have hmass := measureReal_mono (μ := CI.run.data.μ) hs
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_03_15_live_mean`. -/
theorem result_03_15_live_mean_general (CI CN : NoiseFrozen Ω N n T Λ J 𝒩)
    {m : ℕ}
    (SI : LiveSheetCertificate CI.run m)
    (SN : LiveSheetCertificate CN.run m)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ)
    (sourceGap : 0 < SI.lower-SN.upper)
    (slowIntegrable : Integrable SI.score CI.run.data.μ)
    (fastL2 : MemLp SN.score 2 CI.run.data.μ)
    {M : ℝ}
    (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN.score z^2 ∂CI.run.data.μ) ≤ M^2)
    (tailMargin : M*Real.sqrt (CI.run.control.failure+CN.run.control.failure) <
      (1-(CI.run.control.failure+CN.run.control.failure))*(SI.lower-SN.upper)) :
    (∫ z, SN.score z ∂CN.run.data.μ) < ∫ z, SI.score z ∂CI.run.data.μ := by
  have hb := (live_03_15_finite CI.run CN.run SI SN sameMeasure sourceGap).1
  have hm := live_mean_gap CI.run.data.μ (CI.run.good ∩ CN.run.good)
    ((live_good_spec CI.run).1.inter (live_good_spec CN.run).1) SI.score SN.score
    (live_sheet_score_nonneg CI.run SI) (live_sheet_score_nonneg CN.run SN)
    slowIntegrable fastL2 sourceGap.le hM secondMoment hb
    (fun z hz ↦ by
      have hi := (live_sheet_on_good CI.run SI hz.1).2.1
      have hn := (live_sheet_on_good CN.run SN hz.2).2.2
      linarith)
  rw [sameMeasure]
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_03_18_live_finite`. -/
theorem result_03_18_live_finite_general (CL CH : NoiseFrozen Ω N n T Λ J 𝒩)
    (kL kH : ℕ)
    (A B : Fin N)
    (hne : B ≠ A)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A) :
    1-lowGroup.failure ≤ lowGroup.law.real {z |
      lowGroup.time z ∈ Icc lowGroup.lower lowGroup.upper ∧
      ((CL.run.data.toPhysicalNoiseData.globalData z).event false kL).map Prod.snd = some B} ∧
    1-highGroup.failure ≤ highGroup.law.real {z |
      highGroup.time z ∈ Icc highGroup.lower highGroup.upper ∧
      ((CH.run.data.toPhysicalNoiseData.globalData z).event false kH).map Prod.snd = some A} ∧
    1-lowGroup.failure-highGroup.failure ≤
      lowGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CL.run.data.toPhysicalNoiseData.globalData z).event false kL).map Prod.snd = some j}-
      highGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CH.run.data.toPhysicalNoiseData.globalData z).event false kH).map Prod.snd = some j}
          := by
  exact live_03_18_finite (CL := CL.run) (CH := CH.run) (kL := kL) (kH := kH) (A := A) (B := B)
    (hne := hne) (lowGroup := lowGroup) (highGroup := highGroup)

/-- For any case of noise. At the constant case this theorem is
`result_03_18_live_time_order`. -/
theorem result_03_18_live_time_order_general (CL CH : NoiseFrozen Ω N n T Λ J 𝒩)
    (kL kH : ℕ)
    (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A) :
    1-(lowGroup.failure+highGroup.failure) ≤
      (lowGroup.law.prod highGroup.law).real {z | lowGroup.lower-highGroup.upper ≤
        lowGroup.time z.1-highGroup.time z.2} := by
  have hl := live_confidence_group CL.run kL B lowGroup
  have hh := live_confidence_group CH.run kH A highGroup
  have hm := live_product_good lowGroup.law highGroup.law CL.run.good CH.run.good
    (live_good_spec CL.run).1 (live_good_spec CH.run).1 hl.1 hh.1
  refine hm.trans (measureReal_mono ?_)
  intro z hz
  have hlo := (hl.2 z.1 hz.1).1.1
  have hhi := (hh.2 z.2 hz.2).1.2
  change lowGroup.lower-highGroup.upper ≤ lowGroup.time z.1-highGroup.time z.2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_03_18_live_mean`. -/
theorem result_03_18_live_mean_general (CL CH : NoiseFrozen Ω N n T Λ J 𝒩)
    (kL kH : ℕ)
    (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A)
    (lowIntegrable : Integrable lowGroup.time lowGroup.law)
    (highL2 : MemLp highGroup.time 2 highGroup.law)
    {M : ℝ}
    (hM : 0 ≤ M)
    (secondMoment : (∫ z, highGroup.time z^2 ∂highGroup.law) ≤ M^2)
    (sourceGap : 0 < lowGroup.lower-highGroup.upper)
    (tailMargin : M*Real.sqrt (lowGroup.failure+highGroup.failure) <
      (1-(lowGroup.failure+highGroup.failure))*(lowGroup.lower-highGroup.upper)) :
    (∫ z, highGroup.time z ∂highGroup.law) < ∫ z, lowGroup.time z ∂lowGroup.law := by
  let μ := lowGroup.law.prod highGroup.law
  have hgl := (live_good_spec CL.run).1
  have hgh := (live_good_spec CH.run).1
  have hl := live_confidence_group CL.run kL B lowGroup
  have hh := live_confidence_group CH.run kH A highGroup
  have hbad : μ.real (CL.run.good ×ˢ CH.run.good)ᶜ ≤ lowGroup.failure+highGroup.failure := by
    have hp := probReal_add_probReal_compl (μ := μ) (hgl.prod hgh)
    have hpl := probReal_add_probReal_compl (μ := lowGroup.law) hgl
    have hph := probReal_add_probReal_compl (μ := highGroup.law) hgh
    change (lowGroup.law.prod highGroup.law).real _+_ = 1 at hp
    rw [measureReal_prod_prod] at hp
    have hn : 0 ≤ lowGroup.law.real CL.run.goodᶜ*highGroup.law.real CH.run.goodᶜ :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    have el : lowGroup.law.real CL.run.good = 1-lowGroup.law.real CL.run.goodᶜ := by linarith
    have eh : highGroup.law.real CH.run.good = 1-highGroup.law.real CH.run.goodᶜ := by linarith
    rw [el,eh] at hp
    nlinarith [hl.1,hh.1]
  have hli : Integrable (fun z : Ω × Ω ↦ lowGroup.time z.1) μ :=
    lowIntegrable.comp_fst highGroup.law
  have hhi : MemLp (fun z : Ω × Ω ↦ highGroup.time z.2) 2 μ :=
    highL2.comp_measurePreserving measurePreserving_snd
  have hhis : Integrable (fun z : Ω × Ω ↦ highGroup.time z.2) μ := hhi.integrable (by norm_num)
  have hs : (∫ z : Ω × Ω, (highGroup.time z.2)^2 ∂μ) ≤ M^2 := by
    rw [integral_prod _ hhi.integrable_sq]
    simpa using secondMoment
  have hgap := live_mean_gap μ (CL.run.good ×ˢ CH.run.good) (hgl.prod hgh)
    (fun z : Ω × Ω ↦ lowGroup.time z.1) (fun z : Ω × Ω ↦ highGroup.time z.2)
    (fun z ↦ sub_nonneg.mpr (lowGroup.promptBeforeFinalAct z.1))
    (fun z ↦ sub_nonneg.mpr (highGroup.promptBeforeFinalAct z.2)) hli hhi sourceGap.le hM hs hbad
    (fun z hz ↦ by
      have hlo := (hl.2 z.1 hz.1).1.1
      have hhu := (hh.2 z.2 hz.2).1.2
      linarith)
  rw [integral_prod _ hli,integral_prod _ hhis] at hgap
  simp only [integral_const,probReal_univ,one_smul] at hgap
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_03_1_live`. -/
theorem result_03_1_live_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    {Out : Type*} [MeasurableSpace Out] (value : Out) :
    observationDistribution ⟨fun (_ : Ω) ↦ value, measurable_const⟩ E.data.μ =
      Measure.dirac value := by
  exact constant_observation_distribution E.data.μ value

/-- For any case of noise. At the constant case this theorem is
`result_03_10_live`. -/
theorem result_03_10_live_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) (i : Fin N)
    (hi : constructedAction E.data.toPhysicalNoiseData t z = some i) :
    let S := E.data.toPhysicalNoiseData
    let P := (S.globalData z).realPath t
    let O := fun j ↦ S.reads.output (physicalReadState j P)
    S.reads.outputs i = true ∧ S.reads.actionBar ≤ O i ∧
    (∀ j, S.reads.outputs j = true → O j ≤ O i) ∧
    (∀ j, S.reads.outputs j = true → O j = O i → i ≤ j) := by
  exact constructed_action_V E.data.toPhysicalNoiseData t z i hi

end
end MindFormal
