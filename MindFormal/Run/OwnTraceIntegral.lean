import MindFormal.Run.OwnIntegralParts
import MindFormal.Tools.StieltjesWithin
import MindFormal.Tools.JointDeterministicGaussian
import MindFormal.Tools.ItoPartsWithin
set_option linter.style.header false

/-! The actual D4 trace discount in 04.26. This module uses the existing physical own run
at the activity floor; it does not assert the D4 equation for an additionally capped trace. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration
namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The actual trace discount, with all of the own run's activity and learning retained. -/
def ownTraceWeight (η : ℝ) (i : Fin N) (l : Λ) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-η * mindTrace ((E.own.data.toPhysicalNoiseData.globalData ω).state s) i l ^ 2 / 2)

/-- Its derivative from D4, including the one-sided derivative at time zero. -/
def ownTraceWeightRate (η : ℝ) (i : Fin N) (l : Λ) (s : ℝ) (ω : Ω) : ℝ :=
  let G := E.own.data.toPhysicalNoiseData.globalData ω
  (-η) * mindTrace (G.state s) i l *
    (G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l)) *
      E.ownTraceWeight η i l s ω

theorem ownTraceWeight_continuous (η : ℝ) (i : Fin N) (l : Λ) (ω : Ω) :
    Continuous (fun s ↦ E.ownTraceWeight η i l s ω) := by
  have hc := (E.own.data.toPhysicalNoiseData.globalData ω).state.continuous
  unfold ownTraceWeight mindTrace
  fun_prop

theorem ownTraceWeightRate_continuous (η : ℝ) (i : Fin N) (l : Λ) (ω : Ω) :
    Continuous (fun s ↦ E.ownTraceWeightRate η i l s ω) := by
  have hc := (E.own.data.toPhysicalNoiseData.globalData ω).state.continuous
  have hw := E.ownTraceWeight_continuous η i l ω
  unfold ownTraceWeightRate mindTrace mindActivity
  fun_prop

theorem ownTraceWeight_derivative (η : ℝ) (i : Fin N) (l : Λ) (ω : Ω)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ E.ownTraceWeight η i l t ω)
      (E.ownTraceWeightRate η i l s ω) (Ici 0) s := by
  let G := E.own.data.toPhysicalNoiseData.globalData ω
  have hd := ((((physicalGlobal_trace_derivative G s hs i l).pow 2).const_mul (-η)).div_const 2).exp
  convert hd using 1 <;> dsimp [ownTraceWeight, ownTraceWeightRate, G]
  all_goals ring

theorem ownTraceWeight_bound {η : ℝ} (hη : 0 ≤ η) (i : Fin N) (l : Λ) :
    ∀ s ∈ Icc (0 : ℝ≥0) E.horizon, ∀ ω, |E.ownTraceWeight η i l s ω| ≤ 1 := by
  intro s _ ω
  rw [ownTraceWeight, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (sq_nonneg _)) (by norm_num)

theorem ownTraceWeight_predictable (η : ℝ) (i : Fin N) (l : Λ) :
    IsStronglyPredictable E.ground.filtration (fun s : ℝ≥0 ↦ E.ownTraceWeight η i l s) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro s
    have hs := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 s
    have ht : Measurable[E.ground.filtration s]
        (fun ω ↦ mindTrace ((E.own.data.toPhysicalNoiseData.globalData ω).path s).val i l) :=
      by
      change Measurable[E.ground.filtration s] (fun ω ↦
        ((E.own.data.toPhysicalNoiseData.globalData ω).path s).val
          (.inr (.inr (.inr (i, l)))))
      exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp hs)
    have hw := (((ht.pow_const 2).const_mul (-η)).div_const 2).exp
    convert hw.stronglyMeasurable using 1
    funext ω
    simp [ownTraceWeight, PhysicalGlobalData.state, PhysicalGlobalData.realPath]
  · intro ω s
    exact ((E.ownTraceWeight_continuous η i l ω).comp NNReal.continuous_coe).continuousWithinAt

/-- **04.26.2–4, native D4 factor:** the trace-discounted own innovation is exactly the
joint stochastic integral of `exp(-η r²/2)` times the mind's actual row. The factor's
predictability, bound and finite variation are proved from the constructed own trace.
The physical run here has the activity floor and no additional trace cap. -/
theorem ownTraceParts_eq_integral (c : CoordinateIndex (Fin N) n T Λ) {C η : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (hη : 0 ≤ η) (i : Fin N) (l : Λ) :
    haveI := E.ground.probability
    E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) E.horizon
      =ᵐ[E.ground.μ] itoVecCont E.ground.brownian E.horizon (fun j ↦
        mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
          (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
          (E.ownRow c hC j)) E.horizon := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hr (ω) := StieltjesParts.regularity_of_hasDerivWithinAt E.horizon
    (fun s ↦ E.ownTraceWeight η i l s ω) (fun s ↦ E.ownTraceWeightRate η i l s ω)
    (E.ownTraceWeightRate_continuous η i l ω).continuousOn
    (fun s hs ↦ E.ownTraceWeight_derivative η i l ω hs.1)
  filter_upwards [E.ownPath_eq_integral c hC,
    (itoVecCont_spec hB E.horizon (E.ownRow c hC)).1,
    itoVecCont_mulWeightOn_parts hB E.horizon (fun s ↦ E.ownTraceWeight η i l s)
      (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
      (Eventually.of_forall fun ω ↦ (hr ω).1) (Eventually.of_forall fun ω ↦ (hr ω).2)
      (E.ownRow c hC)] with ω hi hc hp
  rw [hp, StieltjesParts.localIntegral_eq_intervalIntegral_of_hasDerivWithinAt E.horizon
    (fun s ↦ E.ownTraceWeight η i l s ω) (fun s ↦ E.ownTraceWeightRate η i l s ω)
    _ (E.ownTraceWeightRate_continuous η i l ω).continuousOn
    (fun s hs ↦ E.ownTraceWeight_derivative η i l ω hs.1) hc.continuousOn, ownParts]
  simp_rw [hi]

/-- The actual trace-discounted innovation has zero mean, without discarding an adapted
terminal product or replacing the trace by a supplied deterministic path. -/
theorem ownTraceParts_mean (c : CoordinateIndex (Fin N) n T Λ) {C η : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (hη : 0 ≤ η) (i : Fin N) (l : Λ) :
    (∫ ω, E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l)
      E.horizon ω ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have he := (E.ownTraceParts_eq_integral c hC hη i l).trans
    (itoVecCont_terminal hB E.horizon _)
  exact (integral_congr_ae he).trans (integral_itoVec_zero hB E.horizon _)

/-- The native D4 identity holds simultaneously at every horizon time, so a random
exclusion or expiry boundary can be substituted without an uncountable null-set step. -/
theorem ownTraceParts_eq_integral_all (c : CoordinateIndex (Fin N) n T Λ) {C η : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (hη : 0 ≤ η) (i : Fin N) (l : Λ) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω =
        itoVecCont E.ground.brownian E.horizon (fun j ↦
          mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
            (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
            (E.ownRow c hC j)) t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [E.ownPath_eq_integral c hC,
    itoVecCont_mulWeightOn_parts_within_all hB E.horizon
      (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l)
      (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
      (Eventually.of_forall fun ω ↦ (E.ownTraceWeightRate_continuous η i l ω).continuousOn)
      (Eventually.of_forall fun ω s hs ↦ E.ownTraceWeight_derivative η i l ω hs.1)
      (E.ownRow c hC)] with ω he hp t ht
  rw [hp t ht, ownParts]
  simp_rw [he]

/-- The actual trace-discounted innovation stopped at a bounded stopping time is the
terminal joint integral of the predictably cut actual weighted row. -/
theorem ownTraceParts_stopped_integral (c : CoordinateIndex (Fin N) n T Λ) {C η : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (hη : 0 ≤ η) (i : Fin N) (l : Λ)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτH : ∀ᵐ ω ∂E.ground.μ, τ ω ≤ E.horizon) :
    haveI := E.ground.probability
    (fun ω ↦ E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) (τ ω) ω)
      =ᵐ[E.ground.μ] ⇑(itoVec (μ := E.ground.μ) (ℱ := E.ground.filtration)
        (B := E.ground.brownian) E.bridge.brownian
        E.horizon (fun j ↦
        restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
          (mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
            (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
            (E.ownRow c hC j)))) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let f := fun j ↦ mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
    (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l) (E.ownRow c hC j)
  filter_upwards [E.ownTraceParts_eq_integral_all c hC hη i l,
    itoVecCont_stopSet hB E.horizon f hτ,
    itoVecCont_terminal hB E.horizon (fun j ↦
      restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ) (f j)),
    hτH] with ω hi hs he hb
  change E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) (τ ω) ω =
    itoVec hB E.horizon (fun j ↦
      restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ) (f j)) ω
  rw [← he, hs E.horizon]
  change E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) (τ ω) ω =
    itoVecCont E.ground.brownian E.horizon f
      (min (E.horizon : WithTop ℝ≥0) (τ ω)).untopA ω
  rw [min_eq_right (WithTop.coe_le_coe.mpr hb)]
  exact hi (τ ω) hb

/-- **04.26.2–4:** the actual trace-discounted innovation has zero mean at every
bounded stopping time. The stopping property is required for the mean, not for the
simultaneous pathwise identity. All D4 factor hypotheses have been derived above. -/
theorem ownTraceParts_stopped_mean (c : CoordinateIndex (Fin N) n T Λ) {C η : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (hη : 0 ≤ η) (i : Fin N) (l : Λ)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτH : ∀ᵐ ω ∂E.ground.μ, τ ω ≤ E.horizon) :
    Integrable (fun ω ↦ E.ownParts c (E.ownTraceWeight η i l)
      (E.ownTraceWeightRate η i l) (τ ω) ω) E.ground.μ ∧
    (∫ ω, E.ownParts c (E.ownTraceWeight η i l)
      (E.ownTraceWeightRate η i l) (τ ω) ω ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  have he := E.ownTraceParts_stopped_integral c hC hη i l τ hτ hτH
  exact ⟨((Lp.memLp _).integrable one_le_two).congr he.symm,
    (integral_congr_ae he).trans (integral_itoVec_zero (μ := E.ground.μ)
      (ℱ := E.ground.filtration) E.bridge.brownian E.horizon _)⟩

end StateExperiment
end
end MindFormal
