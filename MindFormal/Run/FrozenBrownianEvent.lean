import MindFormal.Run.CoupledFrozenCorridor
import MindFormal.Tools.MatrixExcursion
import MindFormal.Run.CompleteRunConstantAmplitude
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 paragraph 4: quantitative primitive/reference/world controls for
the actual run, for any case of noise. U bounds both inputs on the supplied
measurable world event; B bounds the VERIFIED deterministic reference; C is
its chosen clearance. Initial error is bounded everywhere. Positive source
levels and the noise driver's allowance at them compute dw. Delta_u and
Delta_q bound integrated actual input/native-focus discrepancies on the world
event. K,M are DERIVED from physical coefficients, and the explicit error<C
is an arithmetic closure test. No actual state/score enclosure, distance,
innovation-event mass or solved actual equation is a field. -/
structure FrozenCorridorControl (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : FrozenReference S.data H) where
  U : ℝ
  B : ℝ
  C : ℝ
  d0 : ℝ
  dw : ℝ
  Δu : ℝ
  Δq : ℝ
  εu : ℝ
  hU : 0 ≤ U
  hB : 0 ≤ B
  hC : 0 ≤ C
  hd0 : 0 ≤ d0
  hdw : 0 ≤ dw
  hΔu : 0 ≤ Δu
  hΔq : 0 ≤ Δq
  levels : J → ℝ
  levels_pos : ∀ j, 0 < levels j
  rows : ∀ i, S.driver.allow levels i ≤ dw
  world : Set Ω
  world_measurable : MeasurableSet world
  world_mass : 1-εu ≤ S.μ.real world
  reference_bound : ∀ t, ‖R.path t‖ ≤ B
  reference_input : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U
  start_bound : ∀ z, ‖(S.start z).val-R.start.val‖ ≤ d0
  input_bound : ∀ z ∈ world, ∀ t ∈ Icc 0 (H : ℝ), ‖(S.globalData z).input t‖ ≤ U
  input_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).input s-R.input s‖) ≤ Δu
  focus_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).pulse s-R.mode s‖) ≤ Δq
  closure : frozenCorridorError S.data S.regular H U B C d0 dw Δu Δq < C

/-- 02.20 paragraph 4: the computed full-state allowance. -/
def FrozenCorridorControl.error {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : FrozenReference S.data H} (P : FrozenCorridorControl S R) : ℝ :=
  frozenCorridorError S.data S.regular H P.U P.B P.C P.d0 P.dw P.Δu P.Δq

/-- 02.20 RP6/RP10: one failure allowance, the noise driver's stray failure at the levels
plus explicit world-input failure, clipped at one. -/
def FrozenCorridorControl.failure {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : FrozenReference S.data H} (P : FrozenCorridorControl S R) : ℝ :=
  min 1 (P.εu+S.driver.failure H P.levels)

/-- 02.20 RP9--RP10 paragraph 4, actual run, for any case of noise: under the
complete primitive PhysicalNoiseData hypotheses, a supplied probability
measure, a verified frozen reference and FrozenCorridorControl, construct ONE
measurable event of mass >=1-failure. On it, all actual global coordinates
stay within the computed error of the reference and within state radius B+C.
The event combines the noise driver's stray bound, the stated world event and the common
AE construction event. The actual equations, integrability, local full drift
bounds, native modes and stopped enclosure are proved, never assumptions.
The bound on the driver is the interface's stray bound. -/
theorem physical_frozen_event (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure S.μ] {H : ℝ≥0} (R : FrozenReference S.data H)
    (P : FrozenCorridorControl S R) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-P.failure ≤ S.μ.real good ∧
      ∀ z ∈ good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖(S.globalData z).state t-R.path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧
        ‖(S.globalData z).state t‖ ≤ P.B+P.C := by
  have hA : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good, hgood, hsub, hmass, hnoise⟩ := noise_excursion_event S.driver
    H P.levels P.levels_pos P.world {z | S.Good z}
    P.world_measurable hA (physicalBrownian_good_ae S) P.world_mass
  refine ⟨good, hgood, hmass, ?_⟩
  intro z hz
  have hw := (hsub hz).1
  have hAz : S.Good z := (hsub hz).2
  let G := S.globalData z
  let D := G.toFinite H
  have hdr (t : HorizonTime H) : ‖D.driver t‖ ≤ P.dw := by
    have he : D.driver t = S.driver.path ⟨t, t.property.1⟩ z := by
      simp only [D, G, PhysicalGlobalData.toFinite, PhysicalNoiseData.globalData,
        hAz, dite_true, ContinuousMap.coe_mk]
    rw [he]
    apply (pi_norm_le_iff_of_nonneg P.hdw).mpr
    intro i
    exact (hnoise z hz ⟨t, t.property.1⟩ t.property.2 i).trans (P.rows i)
  have hi (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G H t ht).symm
  have hq (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : D.coupledMode t = G.pulse t :=
    funext (fun i ↦ (physicalGlobal_pulse_eq G H t ht i).symm)
  have hierr (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-R.input s‖) ≤ P.Δu := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-R.input s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.input s-R.input s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hi s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.input_error z hw t
  have hqerr (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-R.mode s‖) ≤ P.Δq := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-R.mode s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.pulse s-R.mode s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hq s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.focus_error z hw t
  have hc := coupled_frozen_corridor D R P.hU P.hB P.hC P.hd0 P.hdw P.hΔu P.hΔq
    P.reference_bound (fun t ht ↦ by rw [hi t ht]; exact P.input_bound z hw t ht)
    P.reference_input (P.start_bound z) hdr hierr hqerr P.closure
  intro t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  have hs : G.state t = D.response D.coupledHistory t' := by
    rw [physicalGlobal_state_eq G H t ht]
    exact Set.IccExtend_val H.coe_nonneg _ t'
  have hr : R.path.IccExtend H.coe_nonneg t = R.path t' :=
    Set.IccExtend_val H.coe_nonneg R.path t'
  change ‖G.state t-R.path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧ ‖G.state t‖ ≤ P.B+P.C
  rw [hs, hr]
  refine ⟨(hc t').1, ?_⟩
  have hh := norm_le_norm_sub_add (D.response D.coupledHistory t') (R.path t')
  linarith [(hc t').2, P.reference_bound t']

end
end MindFormal
