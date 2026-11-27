import MindFormal.Run.LearningCorridor
import MindFormal.Tools.MatrixExcursion
import MindFormal.Run.CompleteRunConstantAmplitude
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 paragraph 4: quantitative primitive/reference/world controls for
the actual run, for any case of noise. U bounds both inputs on the supplied
measurable world event; B uniformly bounds the VERIFIED reference family; C is
its chosen clearance. Initial error is bounded everywhere. Positive source
levels and the noise driver's allowance at them compute dw. Delta_u and
Delta_q bound integrated actual input/native-focus discrepancies on the world
event. K is DERIVED from physical coefficients, and the explicit error<C
is an arithmetic closure test. No actual state/score enclosure, distance,
innovation-event mass or solved actual equation is a field. -/
structure LearningCorridorControl (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : Ω → LearningReference S.data H) where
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
  reference_bound : ∀ z t, ‖(R z).path t‖ ≤ B
  reference_input : ∀ z, ∀ t ∈ Icc 0 (H : ℝ), ‖(R z).input t‖ ≤ U
  start_bound : ∀ z, ‖(S.start z).val-(R z).start.val‖ ≤ d0
  input_bound : ∀ z ∈ world, ∀ t ∈ Icc 0 (H : ℝ), ‖(S.globalData z).input t‖ ≤ U
  input_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).input s-(R z).input s‖) ≤ Δu
  focus_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).pulse s-(R z).mode s‖) ≤ Δq
  closure : learningCorridorError S.data S.regular H U B C d0 dw Δu Δq < C

/-- 02.20 paragraph 4: the computed full-state allowance. -/
def LearningCorridorControl.error {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningCorridorControl S R) : ℝ :=
  learningCorridorError S.data S.regular H P.U P.B P.C P.d0 P.dw P.Δu P.Δq

/-- 02.20 RP6/RP10: one failure allowance, the noise driver's stray failure at the levels
plus explicit world-input failure, clipped at one. -/
def LearningCorridorControl.failure {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningCorridorControl S R) : ℝ :=
  min 1 (P.εu+S.driver.failure H P.levels)

/-- 02.20 RP9--RP10 paragraph 4, actual run, for any case of noise: under the
complete primitive PhysicalNoiseData hypotheses, a supplied probability
measure, a family of verified continuing references indexed by preparation and
LearningCorridorControl, construct one measurable event of mass >=1-failure.
On it, all actual global coordinates
stay within the computed error of the reference and within state radius B+C,
and every coordinate of the noise driver stays within its allowance at the levels.
The event combines the noise driver's stray bound, the stated world event and the common
AE construction event. The actual equations, integrability, local full drift
bounds, native modes and stopped enclosure are proved, never assumptions.
The bound on the driver is the interface's stray bound. -/
theorem physical_learning_event (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure S.μ] {H : ℝ≥0} (R : Ω → LearningReference S.data H)
    (P : LearningCorridorControl S R) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-P.failure ≤ S.μ.real good ∧
      (∀ z ∈ good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖(S.globalData z).state t-(R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧
        ‖(S.globalData z).state t‖ ≤ P.B+P.C) ∧
      ∀ z ∈ good, ∀ t ≤ H, ∀ i, |S.driver.path t z i| ≤ S.driver.allow P.levels i := by
  have hA : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good, hgood, hsub, hmass, hnoise⟩ := noise_excursion_event S.driver
    H P.levels P.levels_pos P.world {z | S.Good z}
    P.world_measurable hA (physicalBrownian_good_ae S) P.world_mass
  refine ⟨good, hgood, hmass, ?_, hnoise⟩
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
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-(R z).input s‖) ≤ P.Δu := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-(R z).input s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.input s-(R z).input s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hi s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.input_error z hw t
  have hqerr (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-(R z).mode s‖) ≤ P.Δq := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-(R z).mode s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.pulse s-(R z).mode s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hq s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.focus_error z hw t
  have hc := coupled_learning_corridor D (R z) P.hU P.hB P.hC P.hd0 P.hdw P.hΔu P.hΔq
    (P.reference_bound z) (fun t ht ↦ by rw [hi t ht]; exact P.input_bound z hw t ht)
    (P.reference_input z) (P.start_bound z) hdr hierr hqerr P.closure
  intro t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  have hs : G.state t = D.response D.coupledHistory t' := by
    rw [physicalGlobal_state_eq G H t ht]
    exact Set.IccExtend_val H.coe_nonneg _ t'
  have hr : (R z).path.IccExtend H.coe_nonneg t = (R z).path t' :=
    Set.IccExtend_val H.coe_nonneg (R z).path t'
  change ‖G.state t-(R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧ ‖G.state t‖ ≤ P.B+P.C
  rw [hs, hr]
  refine ⟨(hc t').1, ?_⟩
  have hh := norm_le_norm_sub_add (D.response D.coupledHistory t') ((R z).path t')
  linarith [(hc t').2, P.reference_bound z t']

end
end MindFormal
