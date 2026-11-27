import MindFormal.Run.OwnLinearNoise
import MindFormal.Chapters.Ch08.ContrastConstancy
import MindFormal.Chapters.Ch15.OwnershipAccounting
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The fixed finite value-read battery is embedded in the existing coordinate space. -/
def valueWeights (ell : Fin N → Fin n → T → ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ
  | .inr (.inr (.inl (i,b,a))) => ell i b a
  | _ => 0

omit [Fintype T] [Fintype Λ] in
theorem valueWeights_floor (ell : Fin N → Fin n → T → ℝ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c = true) : valueWeights ell c = 0 := by
  rcases c with c | c
  · rfl
  rcases c with c | c
  · rfl
  rcases c with c | c
  · simp [mindFloor] at hc
  · rfl

/-- A scalar read of the existing state; its weights have no boundary components. -/
def linearValue (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ) : ℝ := ∑ c, a c * G.state t c

def linearDrift (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ) : ℝ :=
  ∑ c, a c * assembledDrift G.data (G.input t) (G.pulse t) (G.state t) c

theorem linear_drift_integrable (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (linearDrift G a) volume s t := by
  exact (IntervalIntegrable.sum Finset.univ (fun c _ ↦
    (physicalGlobal_drift_coordinate_integrable G c hs hst).const_mul (a c))).congr
      (fun _ _ ↦ by simp [linearDrift, Finset.sum_apply])

/-- Full finite linear accounting, from the existing unreflected coordinate increments. -/
theorem linear_accounting (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    linearValue G a t - linearValue G a s =
      (∫ u in s..t, linearDrift G a u) +
        ∑ c, a c * (G.driver t.toNNReal c - G.driver s.toNNReal c) := by
  unfold linearValue linearDrift
  rw [intervalIntegral.integral_finsetSum (fun c _ ↦
    (physicalGlobal_drift_coordinate_integrable G c hs hst).const_mul (a c))]
  simp only [intervalIntegral.integral_const_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : mindFloor c = true
  · simp [ha c hc]
  · have hinc := physicalGlobal_increment G c (Bool.eq_false_iff.mpr hc) hs hst
    linear_combination a c * hinc

/-- Existing truncations identify the weighted driver before their exit, not only
on paths surviving the entire horizon. This extends the linear-noise identification. -/
theorem linear_level_until (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) :
    letI := E.ground.probability
    ∀ᵐ z ∂E.ground.μ, ∀ (t : ℝ≥0), t ≤ E.horizon →
      (t : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z →
      E.linearNoise a t z =
        itoVecCont E.ground.brownian E.horizon (E.levelLinearRow a k) t z := by
  have := E.ground.probability
  have : IsProbabilityMeasure (E.level k).toNoise.ground.μ := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [E.own_ident, physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    (E.level k).toNoise.noise.toStateNoise.driverPath_ae,
    itoVecCont_linear hB E.horizon (E.levelRow k) a]
    with z hid hgood hd hlin t ht he
  rw [show E.levelLinearRow a k = (fun j ↦ ∑ c, a c • E.levelRow k c j) from rfl, hlin t]
  unfold StateExperiment.linearNoise
  apply Finset.sum_congr rfl
  intro c _
  have hpath := ((hid.2 k).1 t ht he).2.2.2 c
  rw [← E.own_driver_eq hgood t c]
  rw [hpath, hd t c]
  rfl

theorem linear_level_loading_until (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) :
    ∀ᵐ z ∂E.ground.μ, ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z → ∀ j,
        E.levelLinearRow a k j (s,z) = ∑ c, a c * E.ownLoading z s c j := by
  have := E.ground.probability
  have hc (j : J) : ∀ᵐ z ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.levelLinearRow a k j (s,z) = ∑ c, a c * E.levelRow k c j (s,z) := by
    apply ae_ae_of_ae_predMeasure
      (P := fun z ↦ E.levelLinearRow a k j z = ∑ c, a c * E.levelRow k c j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      apply (Lp.stronglyMeasurable _).measurableSet_eq_fun
      convert (Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
        (stronglyMeasurable_const (b := a c)).mul (Lp.stronglyMeasurable (E.levelRow k c j))) using
          1
      ext p
      simp only [Finset.sum_apply, Pi.mul_apply]
    · exact E.levelLinearRow_coe a k j
  filter_upwards [E.own_ident, ae_all_iff.mpr hc,
    ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦
      (E.level k).toNoise.noise.toStateNoise.native_amp_ae_time c j]
    with z hid hcoe hamp
  filter_upwards [ae_all_iff.mpr hcoe,
    ae_all_iff.mpr fun c ↦ ae_all_iff.mpr (hamp c),
    ae_restrict_of_ae ((hid.2 k).2), ae_restrict_mem measurableSet_Ioc]
    with s hc hs hl hsH hτ j
  rw [hc j]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  exact (hs c j).trans (congrFun (congrFun (hl hsH.1 hsH.2 hτ) c) j)

/-- The finite weighted drift has the same local box bound as its coordinates. -/
theorem linear_drift_bound (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {U R t : ℝ}
    (hU : 0 ≤ U) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hu : ‖G.input t‖ ≤ U) (hr : ‖G.state t‖ ≤ R) :
    |linearDrift G a t| ≤ (∑ c, |a c|) * fullBoxDriftBound G.data G.regular U R := by
  unfold linearDrift
  calc
    _ ≤ ∑ c, |a c * assembledDrift G.data (G.input t) (G.pulse t) (G.state t) c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |a c| * fullBoxDriftBound G.data G.regular U R := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (global_drift_bound G hU hR ht hu hr c) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Constancy forces every source coefficient of the finite linear innovation to vanish.
The existing stopped Lipschitz/isometry lemma supplies the uniqueness step. -/
theorem linear_const_loading_zero (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (hconst : ∀ᵐ z ∂E.ground.μ, ∀ s ∈ Icc (0 : ℝ) H,
      linearValue (E.supportHistory z) a s = linearValue (E.supportHistory z) a 0) :
    ∀ᵐ z ∂E.ground.μ, ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
      ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0 := by
  have := E.ground.probability
  have hlev (k : ℕ) : ∀ᵐ z ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z →
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H, ∀ j,
        (∑ c, a c * E.ownLoading z s c j) = 0 := by
    let tau := (E.bridge.level k).ownExit
    let f := E.levelLinearRow a k
    have hS : MeasurableSet[E.ground.filtration.predictable] (stopSet tau) :=
      (E.bridge.level k).measurableSet_stopSet_ownExit
    let U : ℝ := (E.bridge.level k).inputBound
    let R : ℝ := (E.bridge.level k).radius
    let K0 := fullBoxDriftBound E.own.data.toPhysicalNoiseData.data
      E.own.data.toPhysicalNoiseData.regular U R
    have hK0 : 0 ≤ K0 := fullBoxDriftBound_nonneg _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have hK : ∀ᵐ z ∂E.ground.μ, ∀ s t : ℝ≥0,
        0 ≤ s → s ≤ t → t ≤ H → (t : WithTop ℝ≥0) ≤ tau z →
        |itoVecCont E.ground.brownian E.horizon f t z -
          itoVecCont E.ground.brownian E.horizon f s z| ≤
            ((∑ c, |a c|) * K0) * (t-s) := by
      filter_upwards [hconst, E.own_ident, linear_level_until E a k,
        physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
        with z hz hid he hgood s t _ hst ht htτ
      let G := E.supportHistory z
      have htH := ht.trans hH
      have hsH := hst.trans htH
      have hsτ : (s : WithTop ℝ≥0) ≤ tau z := (WithTop.coe_le_coe.mpr hst).trans htτ
      have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      have haccount := linear_accounting G a ha s.coe_nonneg hst'
      rw [Real.toNNReal_coe, Real.toNNReal_coe] at haccount
      have hx : linearValue G a t = linearValue G a s :=
        (hz t ⟨t.coe_nonneg, by exact_mod_cast ht⟩).trans
          (hz s ⟨s.coe_nonneg, by exact_mod_cast hst.trans ht⟩).symm
      have eM : itoVecCont E.ground.brownian E.horizon f t z -
          itoVecCont E.ground.brownian E.horizon f s z =
            -∫ u in (s : ℝ)..t, linearDrift G a u := by
        rw [← he t htH htτ, ← he s hsH hsτ]
        have hn : (∑ c, a c * (G.driver t c - G.driver s c)) =
            E.linearNoise a t z - E.linearNoise a s z := by
          simp only [StateExperiment.linearNoise, G, StateExperiment.supportHistory,
            E.own_driver_eq hgood, mul_sub, Finset.sum_sub_distrib]
        rw [hn, hx] at haccount
        linarith
      rw [eM, abs_neg]
      have hb : ∀ᵐ u, u ∈ uIoc (s : ℝ) t → ‖linearDrift G a u‖ ≤ (∑ c, |a c|) * K0 := by
        filter_upwards [ae_real_of_timeMeasure ((E.bridge.level k).ae_input_le_of_le_clampExit z)]
          with u hu hI
        rw [uIoc_of_le hst'] at hI
        have hu0 : 0 < u := s.coe_nonneg.trans_lt hI.1
        have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hI.2
        have huτ : (u.toNNReal : WithTop ℝ≥0) ≤ tau z := (WithTop.coe_le_coe.mpr hut).trans htτ
        obtain ⟨_,hstate,hinput,_⟩ := (hid.2 k).1 u.toNNReal (hut.trans htH) huτ
        have hs0 : G.state u = (E.bridge.level k).finalStage.state u.toNNReal z := by
          rw [← hstate]
          rfl
        have hr : ‖G.state u‖ ≤ R := by
          rw [hs0]
          exact norm_le_of_le_exitTime ((E.bridge.level k).finalStage.cont z)
            (Real.toNNReal_pos.mpr hu0) (huτ.trans (min_le_left _ _))
        have hi : ‖G.input u‖ ≤ U := by
          have heq : G.input u = strictPastInput E.world.world (u.toNNReal : ℝ)
              ((E.bridge.level k).finalStage.records z false) z := by
            rw [← hinput, Real.coe_toNNReal _ hu0.le]
          rw [heq]
          exact hu hu0.le (huτ.trans (min_le_right _ _))
        rw [Real.norm_eq_abs]
        exact linear_drift_bound G a (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hu0.le hi hr
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst')] at hn
      exact hn
    have hz := zero_of_pred_lipschitz E.bridge.brownian E.horizon f hS
      (show (0 : ℝ≥0) ≤ H from zero_le) hH (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        hK0) hK
    have hm : MeasurableSet[E.ground.filtration.predictable]
        {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H → (p.1 : WithTop ℝ≥0) ≤ tau p.2 → ∀ j, f j p = 0} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      have hI : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H} := by
        convert measurableSet_predictable_Ioc_prod (𝓕 := E.ground.filtration) 0 H
          (MeasurableSet.univ (α := Ω)) using 1
        ext p
        simp
      have he : {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H → (p.1 : WithTop ℝ≥0) ≤ tau p.2 → ∀ j, f j p = 0} =
          {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H}ᶜ ∪
            ((stopSet tau)ᶜ ∪ ⋂ j, {p | f j p = 0}) := by
        ext p
        simp only [mem_union, mem_compl_iff, mem_iInter, stopSet, mem_ofPred_eq]
        tauto
      rw [he]
      exact hI.compl.union (hS.compl.union (MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (f j)).measurableSet_eq_fun stronglyMeasurable_const))
    filter_upwards [ae_ae_of_ae_predMeasure hm hz, E.levelLinear_ident a k]
      with z hz hid hk
    have hzH := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hz
    have hiH := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) (hid hk).2
    filter_upwards [hzH, hiH, ae_restrict_mem measurableSet_Ioc] with s hs hi hsH j
    rw [← hi j]
    exact hs hsH ((WithTop.coe_le_coe.mpr (hsH.2.trans hH)).trans hk) j
  filter_upwards [E.ownPath_ae_level, ae_all_iff.mpr hlev] with z ⟨k,hk⟩ hz
  exact hz k hk

/-- Vanishing projected innovation makes the fixed finite driver's read constant.
The existing predictable stop, rather than a pathwise stochastic-integral rule,
transfers the zero integrand through the native truncations. -/
theorem linear_loading_driver_const (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (hload : ∀ᵐ z ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0) :
    ∀ᵐ z ∂E.ground.μ, ∀ t ≤ H, E.linearNoise a t z = E.linearNoise a 0 z := by
  have := E.ground.probability
  have hlev (k : ℕ) : ∀ᵐ z ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z →
        ∀ t ≤ H, E.linearNoise a t z = E.linearNoise a 0 z := by
    let tau := (E.bridge.level k).ownExit
    let f := E.levelLinearRow a k
    have hS : MeasurableSet[E.ground.filtration.predictable] (stopSet tau) :=
      (E.bridge.level k).measurableSet_stopSet_ownExit
    let g := fun j ↦ restrictPred (stopSet tau) hS (f j)
    have hown : ∀ᵐ z ∂E.ground.μ,
        ∀ᵐ s ∂MathFin.ItoIntegralL2.timeMeasure,
          s ∈ Ioc 0 H → (s : WithTop ℝ≥0) ≤ tau z → ∀ j, f j (s,z) = 0 := by
      filter_upwards [linear_level_loading_until E a k, hload] with z hi hz
      change ∀ᵐ (s : ℝ≥0) ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 E.horizon)),
        (s : WithTop ℝ≥0) ≤ tau z → ∀ j, f j (s,z) =
          ∑ c, a c * E.ownLoading z s c j at hi
      change ∀ᵐ (s : ℝ≥0) ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H)),
        ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0 at hz
      rw [ae_restrict_iff' measurableSet_Ioc] at hi hz
      filter_upwards [hi, hz] with s hi hz hs he j
      rw [hi ⟨hs.1, hs.2.trans hH⟩ he j]
      exact hz hs j
    have hm : MeasurableSet[E.ground.filtration.predictable]
        {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H →
          (p.1 : WithTop ℝ≥0) ≤ tau p.2 → ∀ j, f j p = 0} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      have hI : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H} := by
        convert measurableSet_predictable_Ioc_prod (𝓕 := E.ground.filtration) 0 H
          (MeasurableSet.univ (α := Ω)) using 1
        ext p
        simp
      have he : {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H →
          (p.1 : WithTop ℝ≥0) ≤ tau p.2 → ∀ j, f j p = 0} =
          {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 H}ᶜ ∪
            ((stopSet tau)ᶜ ∪ ⋂ j, {p | f j p = 0}) := by
        ext p
        simp only [mem_union, mem_compl_iff, mem_iInter, stopSet, mem_ofPred_eq]
        tauto
      rw [he]
      exact hI.compl.union (hS.compl.union (MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (f j)).measurableSet_eq_fun stronglyMeasurable_const))
    have hp := ae_predMeasure_of_ae_ae (T := E.horizon) hm hown
    have hz : ∀ᵐ p ∂predMeasure E.ground.filtration E.ground.μ E.horizon,
        p.1 ∈ Ioc 0 H → ∀ j, g j p = 0 := by
      filter_upwards [hp, ae_all_iff.mpr fun j ↦
        coeFn_indicatorCLM (stopSet tau) hS (f j)] with p hp hc hI j
      change restrictPred (stopSet tau) hS (f j) p = 0
      rw [hc j]
      by_cases he : p ∈ stopSet tau
      · rw [indicator_of_mem he]
        exact hp hI he j
      · exact indicator_of_notMem he _
    have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
      E.bridge.brownian
    filter_upwards [itoVecCont_const_of_zero hB E.horizon g zero_le hH hz,
      itoVecCont_cut hB E.horizon f hS, E.levelLinear_ident a k]
      with z hz hc hi hk t ht
    have htτ : (t : WithTop ℝ≥0) ≤ tau z :=
      (WithTop.coe_le_coe.mpr (ht.trans hH)).trans hk
    have h0τ : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ tau z :=
      (WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ E.horizon)).trans hk
    rw [(hi hk).1 t, (hi hk).1 0, ← hc.1 t htτ, ← hc.1 0 h0τ]
    exact hz t ⟨zero_le, ht⟩
  filter_upwards [E.ownPath_ae_level, ae_all_iff.mpr hlev] with z ⟨k,hk⟩ hz
  exact hz k hk

/-- Arbitrary fixed finite contrasts, with their full drift and every noise source.
Correlated coordinate innovations may cancel before this sourcewise test. -/
theorem linear_const_iff (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) {H : ℝ≥0} (hH : H ≤ E.horizon) :
    (∀ᵐ z ∂E.ground.μ, ∀ s ∈ Icc (0 : ℝ) H,
      linearValue (E.supportHistory z) a s = linearValue (E.supportHistory z) a 0) ↔
    (∀ᵐ z ∂E.ground.μ,
      (∀ᵐ s, s ∈ Ioo (0 : ℝ) H → linearDrift (E.supportHistory z) a s = 0) ∧
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0) := by
  have hdriver (hl : ∀ᵐ z ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0) :
      ∀ᵐ z ∂E.ground.μ, ∀ s ∈ Icc (0 : ℝ) H,
        (∑ c, a c * ((E.supportHistory z).driver s.toNNReal c -
          (E.supportHistory z).driver 0 c)) = 0 := by
    filter_upwards [linear_loading_driver_const E a hH hl,
      physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with z hd hg s hs
    have h := hd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    simpa only [StateExperiment.linearNoise, ← E.own_driver_eq hg,
      mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h
  constructor
  · intro hc
    have hl := linear_const_loading_zero E a ha hH hc
    filter_upwards [hc, hdriver hl, hl] with z hc hd hl
    refine ⟨?_, hl⟩
    refine ae_zero_of_integral_zero_from (NNReal.coe_nonneg H)
      (linear_drift_integrable (E.supportHistory z) a (le_refl 0) H.coe_nonneg) ?_
    intro s hs
    have h := linear_accounting (E.supportHistory z) a ha (le_refl 0) hs.1
    rw [Real.toNNReal_zero, hd s hs, hc s hs] at h
    linarith
  · intro hh
    have hl : ∀ᵐ z ∂E.ground.μ,
        ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
          ∀ j, (∑ c, a c * E.ownLoading z s c j) = 0 := by
      filter_upwards [hh] with z hz using hz.2
    filter_upwards [hh, hdriver hl] with z hz hd s hs
    have h := linear_accounting (E.supportHistory z) a ha (le_refl 0) hs.1
    rw [Real.toNNReal_zero, hd s hs, integral_zero_of_ae_zero hs hz.1] at h
    linarith

end
end MindFormal.Transactions
