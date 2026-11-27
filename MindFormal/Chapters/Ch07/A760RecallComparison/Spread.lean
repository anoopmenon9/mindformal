import MindFormal.Chapters.Ch06.A753ReadRepairs.NormGauss
import MindFormal.Chapters.Ch06.A753ReadRepairs.NormBrownian
import MindFormal.Run.A760RecallComparison.Bracket
import MindFormal.Tools.A760RecallComparison.Threshold
import MindFormal.Tools.A760RecallComparison.Deviation
import MindFormal.Tools.A760RecallComparison.LiftWindow
import MindFormal.Tools.A699Shared.FreshWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14 for a bounded activity loading, 11.11's distribution-free bracket (SE7) at the probe. The
probe driver's integrating-factor transform is `e^{-νp}` times the increment over `[p, p + s]` of
the Itô integral of the weighted native row `e^{νu}Γ(u)`; given everything known at `p` its
excursion has the exponential tail `2 exp(-q²/(2V))`, `V = G²(e^{2νℓ} - 1)/(2ν)`, where `G` bounds
the content's actual loading norm. With the reflected deviation bound this gives, at the actual
entering activity and any nonnegative target curve known at `p`, the conditional passage bracket
`[1 - 2exp(-[D - α]₊²/(8V))]₊ ≤ 𝔉 ≤ min{1, 2exp(-[α - D]₊²/(8V))}`, `D` the reference maximum. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory ItoFiltration
open MindFormal.A699Shared MindFormal.A739PassageEvaluation MindFormal.A753ReadRepairs
open MindFormal.ReflectedOU (lift)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The bounded-loading premise: the content's actual activity loading row has norm at most `G` at
every time, almost surely; its direction and size may read the whole state. -/
def BoundedLoading (a : A) (i : Fin (N a)) (G : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl i)) j) ^ 2 ≤ G ^ 2

/-- Every admitted member has such a bound: C1's admitted bound on the activity loading. -/
theorem exists_boundedLoading (a : A) (i : Fin (N a)) : ∃ G, BoundedLoading E a i G := by
  obtain ⟨K, hK⟩ := (E.admitted a).activity_amplitude_bounded
  refine ⟨K, ?_⟩
  filter_upwards [E.observed.physical] with ω hp t
  have hz : (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) ∈
      instanceArgumentDomain :=
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
  have h := hK _ hz i
  have hn := hilbertRow_norm_sq ((E.admitted a).rows
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (.inr (.inl i)))
  rw [tsum_fintype] at hn
  have he : ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2 = ‖(E.admitted a).rows
          (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
            (.inr (.inl i))‖ ^ 2 := by
    rw [hn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (E.admitted a).coordinate, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The weighted native row's energy density is at most `e^{2νs}G²`. -/
theorem eRow_sq_bound (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {G : ℝ}
    (hG : BoundedLoading E a i G) (T : ℝ≥0) :
    ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (eRowFun E a i hν T j z) ^ 2 ≤
      Real.exp (2 * ν * z.1) * G ^ 2 := by
  let u := actLoading E a i
  have hu := actLoading_progressive E a i
  have hb := actLoading_bound E a i
  have hm := stronglyMeasurable_boundedPredVersion hu (actBound E a) hb
    (measurable_progressive_path hu)
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  have hsq (t : ℝ) : Real.exp (ν * t) ^ 2 = Real.exp (2 * ν * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he : ∀ᵐ p ∂predMeasure ℱ μ T,
      ∑ j, (Real.exp (ν * p.1) * boundedPredVersion (actBound E a) u p j) ^ 2 ≤
        Real.exp (2 * ν * p.1) * G ^ 2 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦
        ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul
          ((measurable_pi_apply j).comp hm.measurable)).pow_const 2)
        ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul measurable_const)
    · filter_upwards [actLoading_original E a i, hG] with ω ho hGω
      filter_upwards [ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω] with t ht
      rw [ht, ho t]
      simp only [mul_pow, ← Finset.mul_sum, hsq]
      exact mul_le_mul_of_nonneg_left (hGω t) (Real.exp_pos _).le
  filter_upwards [he, ae_all_iff.mpr fun j ↦ coeFn_mulWeightOn T (fun t ↦ expW ν t)
      (expW_predictable ν) (expW_bound hν T) (actRow E a i T j),
    ae_all_iff.mpr fun j ↦ progressiveRow_ae (μ := μ) hu (actBound E a) hb T j] with p hp hw hr
  refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hp
  simp only [eRowFun]
  rw [hw j]
  have hr' : ((actRow E a i T j : Lp ℝ 2 (predMeasure ℱ μ T)) : ℝ≥0 × Ω → ℝ) p =
      boundedPredVersion (actBound E a) u p j := hr j
  rw [hr']
  rfl

/-- The integrating-factor transform of the native driver is the Itô integral of the weighted
native row, simultaneously at every time of the horizon, almost surely. -/
theorem lift_nativeDriver_all (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ z : HorizonTime (T : ℝ),
      lift T.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) T ω) z =
      itoVecCont B T (eRowFun E a i hν T) (z : ℝ).toNNReal ω := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    lift T.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) T ω) (clampH T t)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ itoVecCont B T (eRowFun E a i hν T) (min t T) ω
  have hX : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω := ae_of_all _ fun ω ↦
    (lift T.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) T ω)).continuous.comp
      (clampH_continuous T)
  have hY : ∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω := by
    filter_upwards [(itoVecCont_spec hB T (eRowFun E a i hν T)).1] with ω hω
    exact hω.comp (continuous_id.min continuous_const)
  have hct (t : ℝ≥0) : ((clampH T t : HorizonTime (T : ℝ)) : ℝ).toNNReal = min t T := by
    simp only [clampH]
    rw [← NNReal.coe_min, Real.toNNReal_coe]
  have hXY (t : ℝ≥0) : X t =ᵐ[μ] Y t := by
    have h1 := lift_nativeDriver E a i hν (le_refl T) (clampH T t)
    have h2 := itoVecCont_rowCont hB T (eRowFun E a i hν T) (min t T)
    rw [hct] at h1
    exact h1.trans h2.symm
  filter_upwards [ae_forall_eq_of_continuous hX hY hXY] with ω hω z
  have h := hω (z : ℝ).toNNReal
  have hz : clampH T (z : ℝ).toNNReal = z := by
    apply Subtype.ext
    simp [clampH, Real.coe_toNNReal _ z.2.1, z.2.2]
  have hm : min (z : ℝ).toNNReal T = (z : ℝ).toNNReal :=
    min_eq_left (Real.toNNReal_le_iff_le_coe.mpr z.2.2)
  simp only [X, Y, hz, hm] at h
  exact h

omit [Fintype J] in
theorem probeDriver_window (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω)
    (s : HorizonTime (ℓ : ℝ)) :
    probeDriver E a i p ℓ ω s = nativeDriver E a (.inr (.inl i)) (p + ℓ) ω
        (A617Settling.windowTime p ℓ p.coe_nonneg (by simp) s) -
      nativeDriver E a (.inr (.inl i)) (p + ℓ) ω ⟨p, p.coe_nonneg, by simp⟩ := by
  simp only [probeDriver, probeTime, ContinuousMap.coe_mk]
  congr 2
  exact Subtype.ext (add_zero _)

/-- The probe driver's transform is `e^{-νp}` times the increment over `[p, p + s]` of the Itô
integral of the weighted native row, simultaneously over the probe, almost surely. -/
theorem probeLift_eq (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ ω ∂μ, ∀ s : HorizonTime (ℓ : ℝ), lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω) s =
      Real.exp (-ν * p) * (itoVecCont B (p + ℓ) (eRowFun E a i hν (p + ℓ))
        (p + (s : ℝ).toNNReal) ω - itoVecCont B (p + ℓ) (eRowFun E a i hν (p + ℓ)) p ω) := by
  filter_upwards [lift_nativeDriver_all E a i hν (p + ℓ)] with ω hω s
  rw [lift_window p.coe_nonneg ℓ.coe_nonneg (p + ℓ).coe_nonneg (by simp) ν
    (nativeDriver E a (.inr (.inl i)) (p + ℓ) ω) (probeDriver E a i p ℓ ω)
    (probeDriver_window E a i p ℓ ω) s, hω, hω]
  have h1 : ((A617Settling.windowTime p ℓ p.coe_nonneg (by simp) s :
      HorizonTime ((p + ℓ : ℝ≥0) : ℝ)) : ℝ).toNNReal = p + (s : ℝ).toNNReal := by
    change ((p : ℝ) + s).toNNReal = _
    rw [Real.toNNReal_add p.coe_nonneg s.2.1, Real.toNNReal_coe]
  have h2 : (((⟨p, p.coe_nonneg, by simp⟩ : HorizonTime ((p + ℓ : ℝ≥0) : ℝ))) : ℝ).toNNReal = p :=
    Real.toNNReal_coe
  rw [h1, h2]

/-- The square integral of the weighted row over the probe window is at most
`∫ₚ^{p+ℓ} e^{2νx}G² dx`, on almost every path. -/
theorem window_sqIntegral_bound (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {G : ℝ}
    (hG : BoundedLoading E a i G) (p ℓ : ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (p : WithTop ℝ≥0))) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∀ᵐ ω ∂μ, sqIntegral (p + ℓ) (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ ℓ)
      hA (eRowFun E a i hν (p + ℓ)) j z) ω ≤
        ENNReal.ofReal (∫ x in (p : ℝ)..((p + ℓ : ℝ≥0) : ℝ), Real.exp (2 * ν * x) * G ^ 2) := by
  set T : ℝ≥0 := p + ℓ with hT
  let f := eRowFun E a i hν T
  have hfst : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  have hsec : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T),
      ∑ j, (f j (s, ω)) ^ 2 ≤ Real.exp (2 * ν * s) * G ^ 2 := by
    apply ae_ae_of_ae_predMeasure (P := fun z ↦ ∑ j, (f j z) ^ 2 ≤
      Real.exp (2 * ν * z.1) * G ^ 2) _ (eRow_sq_bound E a i hν hG T)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦
      (Lp.stronglyMeasurable (f j)).measurable.pow_const 2)
      ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul measurable_const)
  filter_upwards [ae_eventWindowLoading_time f hτ (isStoppingTime_add_const hτ ℓ) hA, hsec]
    with ω hw hc
  have hpT : p ≤ T := le_add_of_nonneg_right zero_le
  have hfin : timeMeasure (Ioc p T) ≠ ⊤ := by
    rw [timeMeasure, MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.comap_apply]
    refine ((measure_mono (μ := volume) (t := Icc (p : ℝ) T) ?_).trans_lt measure_Icc_lt_top).ne
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨by exact_mod_cast hy.1.le, by exact_mod_cast hy.2⟩
  have hint : IntegrableOn (fun x : ℝ≥0 ↦ Real.exp (2 * ν * x) * G ^ 2) (Ioc p T) timeMeasure := by
    refine Measure.integrableOn_of_bounded hfin
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (2 * ν * x) * G ^ 2).aestronglyMeasurable
      (M := Real.exp (2 * ν * T) * G ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (x : ℝ) ≤ T := by exact_mod_cast hx.2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  unfold sqIntegral
  calc ∫⁻ s in Ioc 0 T,
        ∑ j, ‖eventWindowLoading hτ (isStoppingTime_add_const hτ ℓ) hA f j (s, ω)‖ₑ ^ 2
        ∂timeMeasure
      ≤ ∫⁻ s in Ioc 0 T, (Ioc p T).indicator
          (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (2 * ν * s) * G ^ 2)) s ∂timeMeasure := by
        apply lintegral_mono_ae
        filter_upwards [hw, hc] with s hs hcs
        simp only [hs]
        split_ifs with hcond
        · have hsI : s ∈ Ioc p T := by
            refine ⟨WithTop.coe_lt_coe.mp hcond.2.1, ?_⟩
            have := hcond.2.2
            rw [← WithTop.coe_add] at this
            exact WithTop.coe_le_coe.mp this
          rw [indicator_of_mem hsI]
          have hnorm : ∑ j, ‖f j (s, ω)‖ₑ ^ 2 = ENNReal.ofReal (∑ j, (f j (s, ω)) ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
            congr 1
            funext j
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          rw [hnorm]
          exact ENNReal.ofReal_le_ofReal hcs
        · simp
    _ = ∫⁻ s in Ioc p T, ENNReal.ofReal (Real.exp (2 * ν * s) * G ^ 2) ∂timeMeasure := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Ioc_inter_Ioc]
        simp
    _ = ENNReal.ofReal (∫ s in Ioc p T, Real.exp (2 * ν * s) * G ^ 2 ∂timeMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s ↦ by positivity)).symm
    _ = _ := by rw [StieltjesParts.setIntegral_timeMeasure_eq_interval
        (fun x ↦ Real.exp (2 * ν * x) * G ^ 2) hpT]

/-- SE7's variance bound `V = G²(e^{2νℓ} - 1)/(2ν)`. -/
def spreadVariance (ν G ℓ : ℝ) : ℝ := G ^ 2 * (Real.exp (2 * ν * ℓ) - 1) / (2 * ν)

theorem spreadVariance_nonneg {ν : ℝ} (hν : 0 < ν) (G : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ spreadVariance ν G ℓ := by
  unfold spreadVariance
  have : 1 ≤ Real.exp (2 * ν * ℓ) := Real.one_le_exp (by positivity)
  positivity

omit [Fintype J] in
theorem nativeRate_pos (a : A) : 0 < (nativeRate E a : ℝ) := (E.observed.member a).activity.ν_pos

omit [Fintype J] in
theorem probeLift_measurable (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ν : ℝ) :
    Measurable fun ω ↦ ‖lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω)‖ :=
  continuous_norm.measurable.comp ((lift_measurable ℓ.coe_nonneg ν).comp
    (probeDriver_measurable E a i p ℓ))

/-- The conditional exponential tail of the probe driver's transform at a fixed level. -/
theorem probe_lift_tail (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) {G : ℝ}
    (hG : BoundedLoading E a i G) {q : ℝ} (hq : 0 < q) :
    condProb (ℱ p) μ {ω | q ≤ ‖lift ℓ.coe_nonneg (nativeRate E a) (probeDriver E a i p ℓ ω)‖}
      ≤ᵐ[μ] fun _ ↦ 2 * Real.exp (-(q ^ 2 / (2 * spreadVariance (nativeRate E a) G ℓ))) := by
  set ν : ℝ := (nativeRate E a : ℝ) with hνdef
  have hν : 0 < ν := nativeRate_pos E a
  set V := spreadVariance ν G ℓ with hVdef
  have hS : MeasurableSet {ω | q ≤ ‖lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω)‖} :=
    measurableSet_le measurable_const (probeLift_measurable E a i p ℓ ν)
  rcases (spreadVariance_nonneg hν G ℓ.coe_nonneg).lt_or_eq with hV | hV
  · apply condProb_le_of_restrict (ℱ.le p) hS
    intro A hA
    set T : ℝ≥0 := p + ℓ with hT
    let f := eRowFun E a i hν.le T
    have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (p : WithTop ℝ≥0)) := isStoppingTime_const ℱ p
    have hA' : MeasurableSet[hτ.measurableSpace] A := by
      rw [IsStoppingTime.measurableSpace_const]
      exact hA
    have hV' : ∫ x in (p : ℝ)..((p + ℓ : ℝ≥0) : ℝ), Real.exp (2 * ν * x) * G ^ 2 =
        Real.exp (2 * ν * p) * V := by
      have hd (x : ℝ) : HasDerivAt (fun y ↦ Real.exp (2 * ν * y) * G ^ 2 / (2 * ν))
          (Real.exp (2 * ν * x) * G ^ 2) x := by
        have h := (((hasDerivAt_id x).const_mul (2 * ν)).exp.mul_const (G ^ 2)).div_const (2 * ν)
        simp only [id_eq, mul_one] at h
        exact h.congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((by fun_prop : Continuous fun x ↦ Real.exp (2 * ν * x) * G ^ 2).intervalIntegrable _ _)]
      rw [hVdef, spreadVariance]
      push_cast
      rw [show 2 * ν * (p + ℓ) = 2 * ν * p + 2 * ν * ℓ by ring, Real.exp_add]
      field_simp
    have hV'pos : 0 < Real.exp (2 * ν * p) * V := by positivity
    have ha' : 0 < Real.exp (ν * p) * q := by positivity
    have hb := fresh_duration_exp_bound hB f hτ ℓ hA' ha' hV'pos
    have hsub : {ω | ω ∈ A ∧ q ≤ ‖lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω)‖} ≤ᵐ[μ]
        {ω | ω ∈ A ∧ (∃ t ≤ T, Real.exp (ν * p) * q ≤
          |stoppedProcess (itoVecCont B T f) (fun _ ↦ (p : WithTop ℝ≥0) + ℓ) t ω -
            stoppedProcess (itoVecCont B T f) (fun _ ↦ (p : WithTop ℝ≥0)) t ω|) ∧
          sqIntegral T (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ ℓ) hA' f j z)
            ω ≤ ENNReal.ofReal (Real.exp (2 * ν * p) * V)} := by
      filter_upwards [probeLift_eq E a i p ℓ hν.le,
        window_sqIntegral_bound E a i hν.le hG p ℓ hτ hA']
        with ω hlift hsq hω
      obtain ⟨hAω, hSω⟩ := hω
      refine ⟨hAω, ?_, by rw [← hV']; exact hsq⟩
      obtain ⟨s, hs⟩ : ∃ s, q ≤ |lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω) s| := by
        by_contra hcon
        push Not at hcon
        have := (ContinuousMap.norm_lt_iff _ hq).mpr fun s ↦ by
          rw [Real.norm_eq_abs]; exact hcon s
        exact absurd hSω (not_le.mpr this)
      have hsT : (s : ℝ).toNNReal ≤ ℓ := Real.toNNReal_le_iff_le_coe.mpr s.2.2
      refine ⟨p + (s : ℝ).toNNReal, by rw [hT]; exact add_le_add le_rfl hsT, ?_⟩
      have h1 : ((p + (s : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (p : WithTop ℝ≥0) + ℓ := by
        rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (add_le_add le_rfl hsT)
      have h2 : (p : WithTop ℝ≥0) ≤ ((p + (s : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)
      rw [stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (p : WithTop ℝ≥0) + (ℓ : WithTop ℝ≥0))
          (ω := ω) h1,
        stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (p : WithTop ℝ≥0)) (ω := ω) h2]
      rw [hlift s, abs_mul, abs_of_pos (Real.exp_pos _)] at hs
      have he : Real.exp (ν * p) * Real.exp (-ν * p) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have := mul_le_mul_of_nonneg_left hs (Real.exp_pos (ν * p)).le
      rw [← mul_assoc, he, one_mul] at this
      have hu : WithTop.untopA (p : WithTop ℝ≥0) = p := rfl
      rw [hu]
      exact this
    have hmeas := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hb
    have hexp : -(Real.exp (ν * p) * q) ^ 2 / (2 * (Real.exp (2 * ν * p) * V)) =
        -(q ^ 2 / (2 * V)) := by
      have he : Real.exp (ν * p) ^ 2 = Real.exp (2 * ν * p) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, he]
      field_simp
    rw [hexp] at hmeas
    refine le_of_eq_of_le ?_ hmeas
    rw [inter_def]
    rfl
  · have hV0 : V = 0 := hVdef.trans hV.symm
    rw [hV0]
    filter_upwards [condProb_le_one (μ := μ) (ℱ.le p) hS] with ω hω
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    linarith [hω]

omit [Fintype J] in
/-- The deterministic reference path at the probe is known at the onset. -/
theorem measurable_refPath (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    Measurable[ℱ p] (fun ω ↦ refPath ℓ.coe_nonneg (nativeRate E a)
      (activity E.observed a p ω i) (c ω) (hc ω)) := by
  refine @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (ℱ p) _ |>.mpr fun t ↦ ?_
  set ν : ℝ := (nativeRate E a : ℝ)
  have hm' : StronglyMeasurable[(ℱ p).prod (borel ℝ)]
      (Function.uncurry fun ω s ↦ Real.exp (ν * s) * c ω s) := by
    have he : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (fun q : Ω × ℝ ↦ Real.exp (ν * q.2)) :=
      (Real.measurable_exp.comp (measurable_const.mul
        (@measurable_snd Ω ℝ (ℱ p) (borel ℝ)))).stronglyMeasurable
    exact he.mul hm
  have h := @StronglyMeasurable.integral_prod_right Ω ℝ ℝ (ℱ p) (borel ℝ)
    (volume.restrict (Ioc 0 (t : ℝ))) _ _ _ _ hm'
  have he : (fun ω ↦ refPath ℓ.coe_nonneg (nativeRate E a) (activity E.observed a p ω i) (c ω)
      (hc ω) t) = fun ω ↦ Real.exp (-ν * t) * (activity E.observed a p ω i +
        ν * ∫ s, Real.exp (ν * s) * c ω s ∂(volume.restrict (Ioc 0 (t : ℝ)))) := by
    funext ω
    rw [refPath_apply, expConv, intervalIntegral.integral_of_le t.2.1]
  rw [he]
  exact measurable_const.mul ((activity_measurable_at E a i p).add
    (measurable_const.mul h.measurable))

omit [Fintype J] in
/-- The reference maximum at the probe is known at the onset. -/
theorem measurable_refSup (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    Measurable[ℱ p] (fun ω ↦ sSup ((fun t ↦ expConv (nativeRate E a : ℝ)
      (activity E.observed a p ω i) (c ω) t) '' Icc 0 (ℓ : ℝ))) := by
  have : (fun ω ↦ sSup ((fun t ↦ expConv (nativeRate E a : ℝ)
      (activity E.observed a p ω i) (c ω) t) '' Icc 0 (ℓ : ℝ))) =
      fun ω ↦ sSup (Set.range (refPath ℓ.coe_nonneg (nativeRate E a)
        (activity E.observed a p ω i) (c ω) (hc ω))) := by
    funext ω
    exact (refMax_eq _ _ _ _ _).symm
  rw [this]
  have : Nonempty (HorizonTime (ℓ : ℝ)) := ⟨⟨0, le_rfl, ℓ.coe_nonneg⟩⟩
  exact continuous_sSup_range.measurable.comp (measurable_refPath E a i p ℓ c hc hm)

theorem half_part_sq (x V : ℝ) : max 0 (x / 2) ^ 2 / (2 * V) = max x 0 ^ 2 / (8 * V) := by
  have hm : max 0 (x / 2) = max x 0 / 2 := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]
    · rw [max_eq_left (by linarith), max_eq_right h, zero_div]
  rw [hm]
  ring

omit [Fintype J] in
theorem probeDriver_zero (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω) :
    probeDriver E a i p ℓ ω ⟨0, le_rfl, ℓ.coe_nonneg⟩ = 0 :=
  sub_self _

/-- 11.11 SE7 at the probe: given everything known at the onset, the comparison's passage
probability with a nonnegative target curve known at the onset lies between
`[1 - 2exp(-[D - α]₊²/(8V))]₊` and `min{1, 2exp(-[α - D]₊²/(8V))}`, `D` the deterministic
reference's maximum from the actual entering activity, for any activity loading of norm at most
`G`. -/
theorem condProb_comparison_spread (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) {G : ℝ}
    (hG : BoundedLoading E a i G) (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c))
    (hcn : ∀ ω, ∀ s ∈ Icc (0 : ℝ) ℓ, 0 ≤ c ω s) :
    let ν : ℝ := nativeRate E a
    let V := spreadVariance ν G ℓ
    let D := fun ω ↦
      sSup ((fun t ↦ expConv ν (activity E.observed a p ω i) (c ω) t) '' Icc 0 (ℓ : ℝ))
    ∀ᵐ ω ∂μ, max 0 (1 - 2 * Real.exp (-(max (D ω - α) 0 ^ 2 / (8 * V)))) ≤
        condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω ∧
      condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω ≤
        min 1 (2 * Real.exp (-(max (α - D ω) 0 ^ 2 / (8 * V)))) := by
  intro ν V D
  set Y := fun ω ↦ ‖lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω)‖ with hYdef
  have hY : Measurable Y := probeLift_measurable E a i p ℓ ν
  set φ : ℝ → ℝ := fun q ↦ 2 * Real.exp (-(q ^ 2 / (2 * V))) with hφdef
  have hφ : Continuous φ := by fun_prop
  have htail (q : ℝ) (hq : 0 ≤ q) : condProb (ℱ p) μ {ω | q ≤ Y ω} ≤ᵐ[μ] fun _ ↦ φ q := by
    rcases hq.lt_or_eq with hq | hq
    · exact probe_lift_tail E a i p ℓ hG hq
    · filter_upwards [condProb_le_one (μ := μ) (ℱ.le p) (measurableSet_le measurable_const hY)]
        with ω hω
      simp only [φ, ← hq]
      norm_num
      linarith [hω]
  have hDm : Measurable[ℱ p] D := measurable_refSup E a i p ℓ c hc hm
  set alo : Ω → ℝ := fun ω ↦ max 0 ((D ω - α) / 2)
  set ahi : Ω → ℝ := fun ω ↦ max 0 ((α - D ω) / 2)
  have halo : Measurable[ℱ p] alo := measurable_const.max ((hDm.sub measurable_const).div_const 2)
  have hahi : Measurable[ℱ p] ahi := measurable_const.max ((measurable_const.sub hDm).div_const 2)
  have hlo := condProb_random_threshold (μ := μ) (ℱ.le p) hY halo (fun _ ↦ le_max_left _ _) hφ
    htail
  have hhi := condProb_random_threshold (μ := μ) (ℱ.le p) hY hahi (fun _ ↦ le_max_left _ _) hφ
    htail
  have hH := comparisonHit_measurable E a i p ℓ α c hc hm
  have hx0 : ∀ᵐ ω ∂μ, 0 ≤ activity E.observed a p ω i := by
    filter_upwards [E.observed.physical] with ω hω
    exact (hω a p).1 i
  have hmiss : ∀ᵐ ω ∂μ, ω ∈ (comparisonHit E a i p ℓ α c hc)ᶜ → ω ∈ {ω | alo ω ≤ Y ω} := by
    filter_upwards [hx0] with ω hx hω
    have := miss_threshold ℓ.coe_nonneg (nativeRate E a) (c ω) (hc ω) (hcn ω) hx
      (probeDriver E a i p ℓ ω) (probeDriver_zero E a i p ℓ ω) α hω
    rwa [refMax_eq] at this
  have hhit : ∀ᵐ ω ∂μ, ω ∈ comparisonHit E a i p ℓ α c hc → ω ∈ {ω | ahi ω ≤ Y ω} := by
    filter_upwards [hx0] with ω hx hω
    have := hit_threshold ℓ.coe_nonneg (nativeRate E a) (c ω) (hc ω) (hcn ω) hx
      (probeDriver E a i p ℓ ω) (probeDriver_zero E a i p ℓ ω) α hω
    rwa [refMax_eq] at this
  have hm1 := condProb_mono (m := ℱ p) (μ := μ) hH.compl
    (measurableSet_le (halo.mono (ℱ.le p) le_rfl) hY) hmiss
  have hm2 := condProb_mono (m := ℱ p) (μ := μ) hH
    (measurableSet_le (hahi.mono (ℱ.le p) le_rfl) hY) hhit
  filter_upwards [hm1, hm2, hlo, hhi, condProb_compl (μ := μ) (ℱ.le p) hH,
    condProb_nonneg (m := ℱ p) (μ := μ) (comparisonHit E a i p ℓ α c hc),
    condProb_le_one (μ := μ) (ℱ.le p) hH] with ω h1 h2 h3 h4 h5 h6 h7
  have e1 : φ (alo ω) = 2 * Real.exp (-(max (D ω - α) 0 ^ 2 / (8 * V))) := by
    simp only [φ, alo, half_part_sq]
  have e2 : φ (ahi ω) = 2 * Real.exp (-(max (α - D ω) 0 ^ 2 / (8 * V))) := by
    simp only [φ, ahi, half_part_sq]
  rw [h5] at h1
  refine ⟨max_le h6 ?_, le_min h7 ?_⟩
  · linarith [h1.trans h3, e1]
  · rw [← e2]; exact h2.trans h4

/-- (RC1.4) for any activity loading of norm at most `G`: the brackets are 11.11's
distribution-free SE7 bounds at the actual entering activity, with the universal zero and `1 - g`
comparisons, conditionally at almost every preparation and on average. The target curves are
nonnegative, as 11.11's are. -/
theorem probe_spread_bracket (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) (α : ℝ)
    (lo hi : Ω → ℝ → ℝ) (hloi : ∀ ω, IntervalIntegrable (lo ω) volume 0 ℓ)
    (hhii : ∀ ω, IntervalIntegrable (hi ω) volume 0 ℓ)
    (hlom : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry lo))
    (hhim : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry hi))
    (hlon : ∀ ω, ∀ s ∈ Icc (0 : ℝ) ℓ, 0 ≤ lo ω s) (hhin : ∀ ω, ∀ s ∈ Icc (0 : ℝ) ℓ, 0 ≤ hi ω s)
    {G : Set Ω} (hG : MeasurableSet G) (hencl : ProbeEnclosure E a i p ℓ α lo hi G)
    {ε : Ω → ℝ} (hεm : StronglyMeasurable[ℱ p] ε) (hε : condProb (ℱ p) μ Gᶜ ≤ᵐ[μ] ε)
    {Gb : ℝ} (hGb : BoundedLoading E a i Gb) :
    let ν : ℝ := nativeRate E a
    let V := spreadVariance ν Gb ℓ
    let x := fun ω ↦ activity E.observed a p ω i
    let D := fun (c : ℝ → ℝ) (x0 : ℝ) ↦ sSup ((fun t ↦ expConv ν x0 c t) '' Icc 0 (ℓ : ℝ))
    let Flo := fun (c : ℝ → ℝ) (x0 : ℝ) ↦
      max 0 (1 - 2 * Real.exp (-(max (D c x0 - α) 0 ^ 2 / (8 * V))))
    let Fhi := fun (c : ℝ → ℝ) (x0 : ℝ) ↦ min 1 (2 * Real.exp (-(max (α - D c x0) 0 ^ 2 / (8 * V))))
    let L := fun ω ↦ max (Flo (fun _ ↦ 0) (x ω)) (max 0 (Flo (lo ω) (x ω) - ε ω))
    let U := fun ω ↦ min (Fhi (fun _ ↦ 1 - (E.observed.member a).activity.g) (x ω))
      (min 1 (Fhi (hi ω) (x ω) + ε ω))
    (∀ᵐ ω ∂μ, L ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤ U ω) ∧
    ∫ ω, L ω ∂μ ≤ probeRead E a i p ℓ α ∧ probeRead E a i p ℓ α ≤ ∫ ω, U ω ∂μ := by
  intro ν V x D Flo Fhi L U
  have hb := probe_average_bracket E a i hlo hup p ℓ α lo hi hloi hhii hlom hhim hG hencl hεm hε
  simp only at hb
  have hg1 : 0 ≤ 1 - (E.observed.member a).activity.g := by
    linarith [(E.observed.member a).activity.g_lt_one]
  have s0 := condProb_comparison_spread E a i p ℓ α hGb zeroCurve
    (fun _ ↦ intervalIntegrable_const) stronglyMeasurable_const (fun _ _ _ ↦ le_rfl)
  have s1 := condProb_comparison_spread E a i p ℓ α hGb lo hloi hlom hlon
  have s2 := condProb_comparison_spread E a i p ℓ α hGb (ceilingCurve E a)
    (fun _ ↦ intervalIntegrable_const) stronglyMeasurable_const (fun _ _ _ ↦ hg1)
  have s3 := condProb_comparison_spread E a i p ℓ α hGb hi hhii hhim hhin
  simp only at s0 s1 s2 s3
  have hae : ∀ᵐ ω ∂μ, L ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤ U ω := by
    filter_upwards [hb.1, s0, s1, s2, s3] with ω h h0 h1 h2 h3
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
    · exact max_le_max h0.1 (max_le_max le_rfl (by linarith [h1.1]))
    · exact min_le_min h2.2 (min_le_min le_rfl (by linarith [h3.2]))
  have hD (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
      (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
      Measurable (fun ω ↦ D (c ω) (x ω)) :=
    (measurable_refSup E a i p ℓ c hc hm).mono (ℱ.le p) le_rfl
  have hεm' : Measurable ε := (hεm.mono (ℱ.le p)).measurable
  have hD0 := hD zeroCurve (fun _ ↦ intervalIntegrable_const) stronglyMeasurable_const
  have hD1 := hD lo hloi hlom
  have hD2 := hD (ceilingCurve E a) (fun _ ↦ intervalIntegrable_const) stronglyMeasurable_const
  have hD3 := hD hi hhii hhim
  have hP0 := condProb_nonneg (m := ℱ p) (μ := μ) (probeHit E a i p ℓ α)
  have hP1 := condProb_le_one (μ := μ) (ℱ.le p) (probeHit_measurable E a i p ℓ α)
  have hLm : Measurable L := by
    refine Measurable.max ?_ (measurable_const.max (Measurable.sub ?_ hεm'))
    · exact measurable_const.max (measurable_const.sub (measurable_const.mul
        (Real.measurable_exp.comp ((((hD0.sub measurable_const).max measurable_const).pow_const 2
          ).div_const _).neg)))
    · exact measurable_const.max (measurable_const.sub (measurable_const.mul
        (Real.measurable_exp.comp ((((hD1.sub measurable_const).max measurable_const).pow_const 2
          ).div_const _).neg)))
  have hUm : Measurable U := by
    refine Measurable.min ?_ (measurable_const.min (Measurable.add ?_ hεm'))
    · exact measurable_const.min (measurable_const.mul
        (Real.measurable_exp.comp ((((measurable_const.sub hD2).max measurable_const).pow_const 2
          ).div_const _).neg))
    · exact measurable_const.min (measurable_const.mul
        (Real.measurable_exp.comp ((((measurable_const.sub hD3).max measurable_const).pow_const 2
          ).div_const _).neg))
  have hLi : Integrable L μ := by
    refine Integrable.of_bound hLm.aestronglyMeasurable 1 ?_
    filter_upwards [hae, hP1] with ω h h1
    have h0 : 0 ≤ L ω := (le_max_left _ _).trans' (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h.1.trans h1
  have hUi : Integrable U μ := by
    refine Integrable.of_bound hUm.aestronglyMeasurable 1 ?_
    filter_upwards [hae, hP0] with ω h h0
    rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans h.2)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨hae, le_real_of_le_condProb (ℱ.le p) (probeHit_measurable E a i p ℓ α) hLi
    (hae.mono fun _ h ↦ h.1), real_le_of_condProb_le (ℱ.le p) (probeHit_measurable E a i p ℓ α)
    hUi (hae.mono fun _ h ↦ h.2)⟩

end
end MindFormal.A760RecallComparison
