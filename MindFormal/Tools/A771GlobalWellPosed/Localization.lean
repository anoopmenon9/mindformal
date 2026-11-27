import MindFormal.Tools.LocalNoise
import MindFormal.Tools.ReflectedProcess
import MindFormal.Tools.PredictableAgreement
set_option linter.style.header false

/-!
02.12, G01: **localization without a moment premise on a candidate.** A candidate process need
have no square moment; its clamp to a ball (`clampCandidate`) is bounded, so it lies in the
predictable integrand space, and up to the candidate's exit from the ball it is the candidate
(`clampCandidate_eq_until_exit`). The integral against the sources is local in the path: almost
surely, on every path on which two integrands agree at almost every time up to `t`, their
integrals agree at every time up to `t` (`itoVecCont_eq_of_ae_eq`), by the vanishing of the
integral where the integrand's squared size is zero (`itoVecCont_eq_zero_of_sqIntegral`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {B : J → ℝ≥0 → Ω → ℝ}

/-- A candidate clamped to the ball of radius `R`, used only to define its local integrals. -/
def clampCandidate (R : ℝ≥0) (Z : ℝ≥0 → Ω → I → ℝ) : ℝ≥0 → Ω → I → ℝ :=
  fun t ω ↦ clampBox R (Z t ω)

omit mΩ [Fintype I] [Fintype J] in
theorem continuous_clampCandidate [Finite I] (R : ℝ≥0) {Z : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) : ∀ ω, Continuous fun t ↦ clampCandidate R Z t ω := by
  have := Fintype.ofFinite I
  exact fun ω ↦ (clampBox_lipschitz R).continuous.comp (hc ω)

omit [Fintype I] [Fintype J] in
theorem adapted_clampCandidate [Finite I] (R : ℝ≥0) {Z : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ Z) : StronglyAdapted ℱ (clampCandidate R Z) := by
  have := Fintype.ofFinite I
  exact fun t ↦ (clampBox_lipschitz R).continuous.comp_stronglyMeasurable (ha t)

omit [Fintype J] in
/-- Continuity and adaptation suffice for the clamped candidate's square integrability. -/
theorem memLp_clampCandidate [IsFiniteMeasure μ] (R : ℝ≥0) {Z : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (ha : StronglyAdapted ℱ Z) :
    MemLp (fun z : ℝ≥0 × Ω ↦ clampCandidate R Z z.1 z.2) 2 (predMeasure ℱ μ T) := by
  have hp := StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (adapted_clampCandidate R ha)
    (fun ω _ ↦ (continuous_clampCandidate R hc ω).continuousWithinAt)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact MemLp.of_bound hp.aestronglyMeasurable R
    (Eventually.of_forall fun z ↦ mem_closedBall_zero_iff.mp (clampBox_mem R (Z z.1 z.2)))

omit mΩ [Fintype J] in
/-- The clamped candidate is the candidate up to its exit, its start inside the closed ball. -/
theorem clampCandidate_eq_until_exit (R : ℝ≥0) {Z : ℝ≥0 → Ω → I → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (h0 : ‖Z 0 ω‖ ≤ R) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ exitTime Z R ω) : clampCandidate R Z t ω = Z t ω := by
  apply clampBox_of_mem
  apply mem_closedBall_zero_iff.mpr
  by_cases ht0 : t = 0
  · simpa [ht0] using h0
  · exact norm_le_of_le_exitTime hc (pos_iff_ne_zero.mpr ht0) ht

/-- **The integral is local in the path**: almost surely, on every path on which two integrands
agree at almost every time of `(0, t]`, `t` within the horizon, their integrals agree at every
time up to `t`. -/
theorem itoVecCont_eq_of_ae_eq [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ᵐ s ∂timeMeasure, s ∈ Set.Ioc 0 t → ∀ j, f j (s, ω) = g j (s, ω)) →
      ∀ s ≤ t, itoVecCont B T f s ω = itoVecCont B T g s ω := by
  have hsub : ∀ j, ∀ᵐ z ∂(predMeasure ℱ μ T), (f - g) j z = f j z - g j z := fun j ↦
    Lp.coeFn_sub (f j) (g j)
  have hP : MeasurableSet[ℱ.predictable] {z | ∀ j, (f - g) j z = f j z - g j z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter (ι := J) fun j ↦ ?_
    exact (Lp.stronglyMeasurable ((f - g) j)).measurableSet_eq_fun
      ((Lp.stronglyMeasurable (f j)).sub (Lp.stronglyMeasurable (g j)))
  have hsec := ae_ae_of_ae_predMeasure (μ := μ) (T := T) hP (ae_all_iff.mpr hsub)
  filter_upwards [hsec, itoVecCont_eq_zero_of_sqIntegral hB (f - g),
    itoVecCont_sub hB T f g] with ω hω hz hd t ht hfg s hs
  have hzero : sqIntegral t (fun z j ↦ (f - g) j z) ω = 0 := by
    unfold sqIntegral
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hω' := (ae_restrict_iff' measurableSet_Ioc).mp hω
    have hfg' : ∀ᵐ r ∂(timeMeasure.restrict (Set.Ioc 0 t)), ∀ j, f j (r, ω) = g j (r, ω) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr hfg
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mpr (by
      filter_upwards [hω'] with r hr hrt using hr ⟨hrt.1, hrt.2.trans ht⟩), hfg'] with r h1 h2
    have h0 : ∀ j, (f - g) j (r, ω) = 0 := fun j ↦ by rw [h1 j, h2 j, sub_self]
    simp only [h0, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
  have := hz t ht hzero s hs
  rw [← hd s] at this
  exact sub_eq_zero.mp this

omit [Fintype J] in
/-- Two square-integrable classes that agree almost everywhere on a set's paths have
representatives that agree, at almost every time of the horizon, on almost every such path. -/
theorem ae_section_eq_of_ae_eq [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : ℝ≥0 × Ω → E} (hf : StronglyMeasurable[ℱ.predictable] f)
    (hg : StronglyMeasurable[ℱ.predictable] g) (h : ∀ᵐ z ∂(predMeasure ℱ μ T), f z = g z) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), f (s, ω) = g (s, ω) := by
  have hP : MeasurableSet[ℱ.predictable] {z | f z = g z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hf.measurableSet_eq_fun hg
  exact ae_ae_of_ae_predMeasure (μ := μ) hP h

/-- **The reflected path at a state is local in the path**: on almost every path of a set on which
two starts agree and two state classes agree at almost every time of the horizon, the reflected
paths of a coefficient at the two classes agree at every time. -/
theorem solPath_congr_on [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (c : LipschitzCoeff ℱ I J) (reflect : PathReflection I) {x₁ x₂ : Ω → I → ℝ}
    {X₁ X₂ : Lp (I → ℝ) 2 (predMeasure ℱ μ T)} {A : Set Ω}
    (hx : ∀ ω ∈ A, x₁ ω = x₂ ω)
    (hX : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), X₁ (s, ω) = X₂ (s, ω)) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∀ t, c.solPath B reflect x₁ X₁ t ω = c.solPath B reflect x₂ X₂ t ω := by
  have hrep : ∀ (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) i k, ∀ᵐ ω ∂μ,
      ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)),
        c.ampLp X i k (s, ω) = c.amp (s, ω) (X (s, ω)) i k :=
    fun X i k ↦ ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _)
      (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k) (c.coeFn_ampLp X i k)
  have hito : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A → ∀ s, itoVecCont B T (c.ampLp X₁ i) s ω =
      itoVecCont B T (c.ampLp X₂ i) s ω := by
    intro i
    filter_upwards [itoVecCont_eq_of_ae_eq hB (c.ampLp X₁ i) (c.ampLp X₂ i), hX,
      ae_all_iff.mpr fun k ↦ hrep X₁ i k, ae_all_iff.mpr fun k ↦ hrep X₂ i k]
      with ω hω h12 h1 h2 hA s
    have hT := hω T le_rfl (by
      have h1' := ae_all_iff.mpr h1
      have h2' := ae_all_iff.mpr h2
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA),
        (ae_restrict_iff' measurableSet_Ioc).mp h1', (ae_restrict_iff' measurableSet_Ioc).mp h2']
        with r hr hr1 hr2 hrI k
      rw [hr1 hrI k, hr2 hrI k, hr hrI])
    rw [← itoVecCont_min, ← itoVecCont_min (u := s)]
    exact hT (min s T) (min_le_right s T)
  filter_upwards [hX, ae_all_iff.mpr hito] with ω h12 hi hA t
  have hdrift : ∀ r, driftPath (fun z ↦ c.drift z (X₁ z)) T r ω =
      driftPath (fun z ↦ c.drift z (X₂ z)) T r ω := by
    intro r
    unfold driftPath
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA)] with s hs hsI
    rw [hs ⟨hsI.1, hsI.2.trans (min_le_right r T)⟩]
  have hfree : (fun s ↦ c.freePath B x₁ X₁ s ω) = fun s ↦ c.freePath B x₂ X₂ s ω := by
    funext s
    simp only [LipschitzCoeff.freePath, hx ω hA, hdrift s]
    congr 1
    funext i
    exact hi i hA s
  simp only [LipschitzCoeff.solPath, hfree]

/-- **The reflected path is local in the path and the coefficient**: on almost every path of a set
on which two coefficients agree at every time and state, two starts agree, and two state classes
agree at almost every time of the horizon, the two reflected paths agree at every time. -/
theorem solPath_congr_on₂ [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (c c' : LipschitzCoeff ℱ I J) (reflect : PathReflection I) {x₁ x₂ : Ω → I → ℝ}
    {X₁ X₂ : Lp (I → ℝ) 2 (predMeasure ℱ μ T)} {A : Set Ω}
    (hc : ∀ ω ∈ A, ∀ s x, c.drift (s, ω) x = c'.drift (s, ω) x ∧ c.amp (s, ω) x = c'.amp (s, ω) x)
    (hx : ∀ ω ∈ A, x₁ ω = x₂ ω)
    (hX : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), X₁ (s, ω) = X₂ (s, ω)) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∀ t, c.solPath B reflect x₁ X₁ t ω = c'.solPath B reflect x₂ X₂ t ω := by
  have hrep : ∀ (d : LipschitzCoeff ℱ I J) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) i k, ∀ᵐ ω ∂μ,
      ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)),
        d.ampLp X i k (s, ω) = d.amp (s, ω) (X (s, ω)) i k :=
    fun d X i k ↦ ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _)
      (d.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k) (d.coeFn_ampLp X i k)
  have hito : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A → ∀ s, itoVecCont B T (c.ampLp X₁ i) s ω =
      itoVecCont B T (c'.ampLp X₂ i) s ω := by
    intro i
    filter_upwards [itoVecCont_eq_of_ae_eq hB (c.ampLp X₁ i) (c'.ampLp X₂ i), hX,
      ae_all_iff.mpr fun k ↦ hrep c X₁ i k, ae_all_iff.mpr fun k ↦ hrep c' X₂ i k]
      with ω hω h12 h1 h2 hA s
    have hT := hω T le_rfl (by
      have h1' := ae_all_iff.mpr h1
      have h2' := ae_all_iff.mpr h2
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA),
        (ae_restrict_iff' measurableSet_Ioc).mp h1', (ae_restrict_iff' measurableSet_Ioc).mp h2']
        with r hr hr1 hr2 hrI k
      rw [hr1 hrI k, hr2 hrI k, hr hrI, (hc ω hA r _).2])
    rw [← itoVecCont_min, ← itoVecCont_min (u := s)]
    exact hT (min s T) (min_le_right s T)
  filter_upwards [hX, ae_all_iff.mpr hito] with ω h12 hi hA t
  have hdrift : ∀ r, driftPath (fun z ↦ c.drift z (X₁ z)) T r ω =
      driftPath (fun z ↦ c'.drift z (X₂ z)) T r ω := by
    intro r
    unfold driftPath
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h12 hA)] with s hs hsI
    rw [hs ⟨hsI.1, hsI.2.trans (min_le_right r T)⟩, (hc ω hA s _).1]
  have hfree : (fun s ↦ c.freePath B x₁ X₁ s ω) = fun s ↦ c'.freePath B x₂ X₂ s ω := by
    funext s
    simp only [LipschitzCoeff.freePath, hx ω hA, hdrift s]
    congr 1
    funext i
    exact hi i hA s
  simp only [LipschitzCoeff.solPath, hfree]

/-- **Two coefficients agreeing at almost every time of almost every path give the same free
path**, at every state class and start. -/
theorem freePath_congr_coeff [IsProbabilityMeasure μ] (c c' : LipschitzCoeff ℱ I J)
    (x₀ : Ω → I → ℝ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), ∀ x,
      c.drift (s, ω) x = c'.drift (s, ω) x ∧ c.amp (s, ω) x = c'.amp (s, ω) x) :
    ∀ᵐ ω ∂μ, ∀ t, c.freePath B x₀ X t ω = c'.freePath B x₀ X t ω := by
  have hXm := (Lp.stronglyMeasurable X).measurable
  have hamp : ∀ i k, c.ampLp X i k = c'.ampLp X i k := by
    intro i k
    have hP : MeasurableSet[ℱ.predictable]
        {z | z.1 ∈ Set.Ioc 0 T → c.amp z (X z) i k = c'.amp z (X z) i k} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have he : {z : ℝ≥0 × Ω | z.1 ∈ Set.Ioc 0 T → c.amp z (X z) i k = c'.amp z (X z) i k} =
          (Set.Ioc 0 T ×ˢ Set.univ)ᶜ ∪ {z | c.amp z (X z) i k = c'.amp z (X z) i k} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_prod,
          Set.mem_univ, and_true]
        tauto
      rw [he]
      exact (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ).compl.union
        ((c.stronglyMeasurable_amp hXm i k).measurableSet_eq_fun
          (c'.stronglyMeasurable_amp hXm i k))
    have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
      rw [predMeasure_eq_restrict]
      exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
    have hae0 := ae_predMeasure_of_ae_ae (μ := μ) (T := T) hP (by
        filter_upwards [h] with ω hω
        have hω' := (ae_restrict_iff' measurableSet_Ioc).mp hω
        filter_upwards [hω'] with s hs hsI
        rw [(hs hsI (X (s, ω))).2])
    have hae : ∀ᵐ z ∂(predMeasure ℱ μ T), c.amp z (X z) i k = c'.amp z (X z) i k := by
      filter_upwards [hae0, hsupp] with z h1 h2 using h1 h2.1
    refine Lp.ext ?_
    filter_upwards [c.coeFn_ampLp X i k, c'.coeFn_ampLp X i k, hae] with z h1 h2 h3
    rw [h1, h2, h3]
  have hamp' : ∀ i, c.ampLp X i = c'.ampLp X i := fun i ↦ funext (hamp i)
  filter_upwards [h] with ω hω t
  have hdrift : driftPath (fun z ↦ c.drift z (X z)) T t ω =
      driftPath (fun z ↦ c'.drift z (X z)) T t ω := by
    unfold driftPath
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hω] with s hs hsI
    rw [(hs ⟨hsI.1, hsI.2.trans (min_le_right t T)⟩ (X (s, ω))).1]
  simp only [LipschitzCoeff.freePath, hdrift, hamp']

/-- **Two coefficients agreeing at almost every time of almost every path give the same
reflected path**, at every state class and start. -/
theorem solPath_congr_coeff [IsProbabilityMeasure μ] (c c' : LipschitzCoeff ℱ I J)
    (reflect : PathReflection I) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), ∀ x,
      c.drift (s, ω) x = c'.drift (s, ω) x ∧ c.amp (s, ω) x = c'.amp (s, ω) x) :
    ∀ᵐ ω ∂μ, ∀ t, c.solPath B reflect x₀ X t ω = c'.solPath B reflect x₀ X t ω := by
  filter_upwards [freePath_congr_coeff (B := B) c c' x₀ X h] with ω hω t
  have hfree : (fun s ↦ c.freePath B x₀ X s ω) = fun s ↦ c'.freePath B x₀ X s ω := funext hω
  simp only [LipschitzCoeff.solPath, hfree]

/-- A coefficient truncated at `R` reads a class only through its clamp. -/
theorem truncate_comp_clampBox (c : LocalCoeff ℱ I J) (R : ℝ≥0) (z : ℝ≥0 × Ω) (x : I → ℝ) :
    (c.truncate R).drift z (clampBox R x) = (c.truncate R).drift z x ∧
      (c.truncate R).amp z (clampBox R x) = (c.truncate R).amp z x := by
  have h := clampBox_of_mem (clampBox_mem R x)
  exact ⟨by simp only [LocalCoeff.truncate, h], by simp only [LocalCoeff.truncate, h]⟩

/-- **A truncated coefficient's reflected path reads a process through its clamp**: at the class
of a process and at the class of its clamp, the reflected paths agree. -/
theorem truncate_solPath_clamp [IsProbabilityMeasure μ] (c : LocalCoeff ℱ I J)
    (reflect : PathReflection I) (x₀ : Ω → I → ℝ) (R : ℝ≥0)
    {Z : ℝ≥0 → Ω → I → ℝ} (hc : ∀ ω, Continuous fun t ↦ Z t ω) (ha : StronglyAdapted ℱ Z)
    (hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, (c.truncate R).solPath B reflect x₀ (hZ.toLp _) t ω =
      (c.truncate R).solPath B reflect x₀
        ((memLp_clampCandidate (μ := μ) (T := T) R hc ha).toLp _) t ω := by
  set Y := hZ.toLp _
  set Y' := (memLp_clampCandidate (μ := μ) (T := T) R hc ha).toLp _
  have hYY : ∀ᵐ z ∂(predMeasure ℱ μ T), clampBox R (Y z) = Y' z := by
    filter_upwards [hZ.coeFn_toLp, (memLp_clampCandidate (μ := μ) (T := T) R hc ha).coeFn_toLp]
      with z h1 h2
    rw [h1, h2]
    rfl
  have hamp : ∀ i k, (c.truncate R).ampLp Y i k = (c.truncate R).ampLp Y' i k := by
    intro i k
    refine Lp.ext ?_
    filter_upwards [(c.truncate R).coeFn_ampLp Y i k, (c.truncate R).coeFn_ampLp Y' i k, hYY]
      with z h1 h2 h3
    rw [h1, h2, ← h3, (truncate_comp_clampBox c R z (Y z)).2]
  have hamp' : ∀ i, (c.truncate R).ampLp Y i = (c.truncate R).ampLp Y' i := fun i ↦
    funext (hamp i)
  have hYm := (Lp.stronglyMeasurable Y).measurable
  have hY'm := (Lp.stronglyMeasurable Y').measurable
  have hP : MeasurableSet[ℱ.predictable]
      {z | (c.truncate R).drift z (Y z) = (c.truncate R).drift z (Y' z)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((c.truncate R).stronglyMeasurable_drift hYm).measurableSet_eq_fun
      ((c.truncate R).stronglyMeasurable_drift hY'm)
  have hdr := ae_ae_of_ae_predMeasure (μ := μ) (T := T) hP (by
    filter_upwards [hYY] with z hz
    rw [← hz, (truncate_comp_clampBox c R z (Y z)).1])
  filter_upwards [hdr] with ω hω t
  have hdrift : ∀ r, driftPath (fun z ↦ (c.truncate R).drift z (Y z)) T r ω =
      driftPath (fun z ↦ (c.truncate R).drift z (Y' z)) T r ω := by
    intro r
    unfold driftPath
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hω] with s hs hsI
    exact hs ⟨hsI.1, hsI.2.trans (min_le_right r T)⟩
  have hfree : (fun s ↦ (c.truncate R).freePath B x₀ Y s ω) =
      fun s ↦ (c.truncate R).freePath B x₀ Y' s ω := by
    funext s
    simp only [LipschitzCoeff.freePath, hdrift s, hamp']
  simp only [LipschitzCoeff.solPath, hfree]

end
end MindFormal.A771GlobalWellPosed
