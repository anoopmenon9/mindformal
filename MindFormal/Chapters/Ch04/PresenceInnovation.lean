import MindFormal.Run.LocalTraceNoise
import MindFormal.Run.NativeWriterKernel
import MindFormal.Chapters.Ch04.ActualEnvelopes
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- EW10's discount uses the actual admitted presence, including nonlinear
presence shapes; no individual trace is substituted for it. -/
def ownPresenceWeight (eta : ℝ) (i : Fin N) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-eta*(E.supportHistory ω).p s i^2/2)

def ownPresenceWeightRate (eta : ℝ) (i : Fin N) (s : ℝ) (ω : Ω) : ℝ :=
  -eta*(E.supportHistory ω).p s i*
    assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) i*
      E.ownPresenceWeight eta i s ω

theorem ownPresenceWeight_continuous (eta : ℝ) (i : Fin N) (ω : Ω) :
    Continuous (fun s ↦ E.ownPresenceWeight eta i s ω) := by
  have hp : Continuous (fun s ↦ (E.supportHistory ω).p s i) :=
    actual_presence_continuous (E.supportHistory ω) i
  unfold ownPresenceWeight
  fun_prop

theorem ownPresenceWeightRate_continuous (eta : ℝ) (i : Fin N) (ω : Ω) :
    Continuous (fun s ↦ E.ownPresenceWeightRate eta i s ω) := by
  have hp : Continuous (fun s ↦ (E.supportHistory ω).p s i) :=
    actual_presence_continuous (E.supportHistory ω) i
  have hd := actual_presence_rate_continuous (E.supportHistory ω) i
  have hw := E.ownPresenceWeight_continuous eta i ω
  unfold ownPresenceWeightRate
  fun_prop

theorem ownPresenceWeight_derivative (eta : ℝ) (i : Fin N) (ω : Ω)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ E.ownPresenceWeight eta i t ω)
      (E.ownPresenceWeightRate eta i s ω) (Ici 0) s := by
  have hp := physicalGlobal_presence_derivative (E.supportHistory ω)
    (canonicalPresence_hasFDeriv E.mind.drift E.admission.presence_differentiable) s hs i
  have hd := ((((hp.pow 2).const_mul (-eta)).div_const 2).exp)
  convert hd using 1 <;> dsimp [ownPresenceWeight,ownPresenceWeightRate,PhysicalGlobalData.p,PhysicalGlobalData.r]
  ring

theorem ownPresenceWeight_bound {eta : ℝ} (heta : 0 ≤ eta) (i : Fin N) :
    ∀ s ∈ Icc (0 : ℝ≥0) E.horizon, ∀ ω, |E.ownPresenceWeight eta i s ω| ≤ 1 := by
  intro s _ ω
  rw [ownPresenceWeight,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heta) (sq_nonneg _)) (by norm_num)

theorem ownPresenceWeight_predictable (eta : ℝ) (i : Fin N) :
    IsStronglyPredictable E.ground.filtration (fun s : ℝ≥0 ↦ E.ownPresenceWeight eta i s) := by
  let d := canonicalPresenceData E.mind.drift
  have hreg := extendMindData_regular d (canonicalPresence_regular_of_primitives E.mind.drift
    E.admission.regular E.admission.presence_derivative_lipschitz)
  let f : MindState (Fin N) n T Λ → ℝ := fun s ↦
    Real.exp (-eta*(extendMindData d).presence (mindTrace s i)^2/2)
  have hf : Continuous f := by
    have ht : Continuous (fun s : MindState (Fin N) n T Λ ↦ mindTrace s i) := by
      unfold mindTrace
      fun_prop
    have hp := hreg.presence.continuous.comp ht
    dsimp only [f]
    fun_prop
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro s
    have hs := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 s
    have he : (fun ω ↦ E.ownPresenceWeight eta i s ω) =
        f ∘ (fun ω ↦ ((E.supportHistory ω).path s).val) := by
      funext ω
      have hr := ((E.supportHistory ω).path s).property.2 i
      change Real.exp (-eta*(E.supportHistory ω).data.presence
        (mindTrace (((E.supportHistory ω).path (s : ℝ).toNNReal).val) i)^2/2) = _
      rw [Real.toNNReal_coe]
      simp only [Function.comp_apply,f,extendMindData,positiveVector_properties.2.2.2 _ hr]
      rfl
    change StronglyMeasurable[E.ground.filtration s] (fun ω ↦ E.ownPresenceWeight eta i s ω)
    rw [he]
    exact (hf.measurable.comp (measurable_subtype_coe.comp hs)).stronglyMeasurable
  · intro ω s
    exact ((E.ownPresenceWeight_continuous eta i ω).comp NNReal.continuous_coe).continuousWithinAt

/-- Simultaneous localized identification of EW10's general presence factor.
The raw driver identification and the within-derivative parts theorem are
imported; the factor is not replaced by an individual trace. -/
theorem ownPresenceParts_level (c : CoordinateIndex (Fin N) n T Λ)
    {eta : ℝ} (heta : 0 ≤ eta) (i : Fin N) (k : ℕ) :
    have := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      ∀ t ≤ E.horizon,
      E.ownParts c (E.ownPresenceWeight eta i) (E.ownPresenceWeightRate eta i) t ω =
        itoVecCont E.ground.brownian E.horizon (fun j ↦
          mulWeightOn E.horizon (fun s ↦ E.ownPresenceWeight eta i s)
            (E.ownPresenceWeight_predictable eta i) (E.ownPresenceWeight_bound heta i)
            (E.levelRow k c j)) t ω := by
  have := E.ground.probability
  have hparts := itoVecCont_mulWeightOn_parts_within_all E.bridge.brownian E.horizon
    (E.ownPresenceWeight eta i) (E.ownPresenceWeightRate eta i)
    (E.ownPresenceWeight_predictable eta i) (E.ownPresenceWeight_bound heta i)
    (Eventually.of_forall fun ω ↦ (E.ownPresenceWeightRate_continuous eta i ω).continuousOn)
    (Eventually.of_forall fun ω s hs ↦ E.ownPresenceWeight_derivative eta i ω hs.1)
    (E.levelRow k c)
  have := (E.level k).toNoise.ground.probability
  filter_upwards [hparts,E.ownPath_eq,(E.level k).toNoise.noise.toStateNoise.driverPath_ae]
    with ω hp ho hd hk t ht
  have hid : ∀ s, E.ownPath s ω c =
      itoVecCont E.ground.brownian E.horizon (E.levelRow k c) s ω :=
    fun s ↦ (ho k hk s c).trans (hd s c)
  simp only [ownParts,hid]
  exact (hp t ht).symm

/-- EW19's transformed scalar price on a local actual-loading event.
Every loading is state dependent. The bracket bound uses the proved
discount bound before applying the imported exponential inequality. -/
theorem ownPresenceParts_tail (c : CoordinateIndex (Fin N) n T Λ)
    {eta : ℝ} (heta : 0 ≤ eta) (i : Fin N)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {a G : ℝ} (ha : 0 < a) :
    E.ground.μ.real {ω | (∃ t ≤ H,
      a ≤ |E.ownParts c (E.ownPresenceWeight eta i) (E.ownPresenceWeightRate eta i) t ω|) ∧
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownPresenceWeight eta i s ω*E.ownLoading ω s c j)^2 ≤ G^2} ≤ projectedNoisePrice a G H := by
  have := E.ground.probability
  apply E.probability_le_of_levels
  intro k
  let weighted := fun j ↦ mulWeightOn E.horizon (fun s ↦ E.ownPresenceWeight eta i s)
    (E.ownPresenceWeight_predictable eta i) (E.ownPresenceWeight_bound heta i) (E.levelRow k c j)
  have hrepresent : ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s : ℝ≥0
      ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
      weighted j (s,ω) = E.ownPresenceWeight eta i s ω*E.levelRow k c j (s,ω) := by
    have hj (j : J) : ∀ᵐ ω ∂E.ground.μ, ∀ᵐ (s : ℝ≥0)
        ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        weighted j (s,ω) = E.ownPresenceWeight eta i s ω*E.levelRow k c j (s,ω) := by
      apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (T := E.horizon)
        (P := fun z ↦ weighted j z = E.ownPresenceWeight eta i z.1 z.2*E.levelRow k c j z)
      · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
        have hw : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ E.ownPresenceWeight eta i z.1 z.2) :=
          E.ownPresenceWeight_predictable eta i
        exact (Lp.stronglyMeasurable (weighted j)).measurableSet_eq_fun
          (hw.mul (Lp.stronglyMeasurable (E.levelRow k c j)))
      · exact coeFn_mulWeightOn E.horizon _ _ _ _
    filter_upwards [ae_all_iff.mpr hj] with ω hω
    exact ae_all_iff.mpr hω
  have hbracket : ∀ᵐ ω ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownPresenceWeight eta i s ω*E.ownLoading ω s c j)^2 ≤ G^2) →
      sqIntegral H (fun z j ↦ weighted j z) ω ≤ ENNReal.ofReal (G^2*H) := by
    filter_upwards [hrepresent,ae_all_iff.mpr fun j ↦ E.levelRow_own_ae c j] with ω hw hl hk hb
    apply sqIntegral_le_of_path _ ω
    have hw' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hw
    have hl' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH)
      (ae_all_iff.mpr fun j ↦ hl j k hk)
    filter_upwards [hw',hl',hb,ae_restrict_mem measurableSet_Ioc] with s hw hl hb hs
    simpa only [hw,hl] using hb
  let excursion := {ω | (∃ t ≤ H, a ≤ |itoVecCont E.ground.brownian E.horizon weighted t ω|) ∧
    sqIntegral H (fun z j ↦ weighted j z) ω ≤ ENNReal.ofReal (G^2*H)}
  have hinclusion : {ω | (∃ t ≤ H,
      a ≤ |E.ownParts c (E.ownPresenceWeight eta i) (E.ownPresenceWeightRate eta i) t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownPresenceWeight eta i s ω*E.ownLoading ω s c j)^2 ≤ G^2} ≤ᵐ[E.ground.μ]
      excursion ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    filter_upwards [E.ownPresenceParts_level c heta i k,hbracket] with ω hi hb hω
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
    · obtain ⟨t,ht,hat⟩ := hω.1
      exact Or.inl ⟨⟨t,ht,by simpa only [hi hk t (ht.trans hH)] using hat⟩,hb hk hω.2⟩
    · exact Or.inr (not_le.mp hk)
  calc
    _ ≤ E.ground.μ.real (excursion ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon}) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinclusion)
    _ ≤ E.ground.μ.real excursion+E.ground.μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon} :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add (itoVecCont_bracket_tail E.bridge.brownian hH weighted ha) le_rfl

/-- The transformed martingale is exactly the entry's pathwise N on
every good own draw, at every time. -/
theorem ownPresenceParts_value (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (i : Fin N) (b : Fin n) (a : T) (t : ℝ≥0) :
    E.ownParts (.inr (.inr (.inl (i,b,a)))) (E.ownPresenceWeight (E.mind.η b) i)
      (E.ownPresenceWeightRate (E.mind.η b) i) t ω =
      valueInnovation (E.mind.η b) (fun s ↦ (E.supportHistory ω).p s i)
        (fun s ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) i)
        (fun s ↦ (E.supportHistory ω).driver s.toNNReal (.inr (.inr (.inl (i,b,a))))) t := by
  unfold ownParts valueInnovation
  rw [← E.own_driver_eq hω t]
  have hw : ∀ s, E.ownPresenceWeight (E.mind.η b) i s ω =
      Real.exp (-(E.mind.η b*(E.supportHistory ω).p s i^2/2)) := by
    intro s
    unfold ownPresenceWeight
    congr 1
    ring
  rw [hw]
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), E.ownPath s.toNNReal ω (.inr (.inr (.inl (i,b,a)))) *
      E.ownPresenceWeightRate (E.mind.η b) i s ω) =
      -(∫ s in (0 : ℝ)..(t : ℝ), E.mind.η b*(E.supportHistory ω).p s i*
        assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) i*
        Real.exp (-(E.mind.η b*(E.supportHistory ω).p s i^2/2))*
        (E.supportHistory ω).driver s.toNNReal (.inr (.inr (.inl (i,b,a))))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← E.own_driver_eq hω s.toNNReal]
    unfold ownPresenceWeightRate
    rw [hw]
    ring
  rw [hint]
  simp only [Real.toNNReal_coe,sub_neg_eq_add]

end
end MindFormal.StateExperiment
