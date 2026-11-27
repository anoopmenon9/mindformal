import MindFormal.Example.CompanionFoundations.WorldLaws
import MindFormal.Run.CompanionFoundations.PastCoin
import MindFormal.Tools.CompanionFoundations.StoppedDependence
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

abbrev StructuralIndex := (Fin 1 × Fin 1) ⊕ (Fin 1 × Unit)

def structuralCoordinate : StructuralIndex → CoordinateIndex (Fin 1) 1 Unit Unit
  | .inl ij => .inl ij
  | .inr il => .inr (.inr (.inr il))

def dependenceState : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)))

theorem dependence_physical : PhysicalMindState dependenceState := by
  constructor <;> intros <;> norm_num [dependenceState, mindActivity, mindTrace]

def cornerNoise : ConstantInstanceNoise cornerInstance :=
  ⟨cornerInstance.amplitude (0,0,0), fun _ ↦ rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Unit)
  (hG : CompletedEquationGround G)

/-- An actual constant-loading admitted native run. Only the usual supplied
completed Brownian ground is required; clocks and world are constructed. -/
def dependenceData : ConstantAmplitudeData Ω 1 1 Unit Unit Unit :=
  admittedConstantData cornerInstance corner_admission cornerNoise (afterOne G)
    (afterOne_complete G hG) (constantWorld (afterOne G) 1 zero_le_one)
    ⟨fun _ ↦ ⟨dependenceState, dependence_physical⟩, measurable_const⟩

def dependenceGlobal (ω : Ω) : PhysicalGlobalData 1 1 Unit Unit :=
  (dependenceData G hG).toPhysicalNoiseData.globalData ω

theorem dependence_native : (dependenceData G hG).toPhysicalNoiseData.EvaluatedCompleteRun :=
  completeRun_constantAmplitude _

theorem dependence_initial (ω : Ω) : (dependenceGlobal G hG ω).state 0 = dependenceState := by
  rw [physicalGlobal_state_zero]
  rfl

def structuralIntegral (t : ℝ≥0) (ω : Ω) (c : StructuralIndex) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ),
    assembledDrift (dependenceGlobal G hG ω).data
      ((dependenceGlobal G hG ω).input s) ((dependenceGlobal G hG ω).pulse s)
      ((dependenceGlobal G hG ω).state s) (structuralCoordinate c)

def structuralInnovation (t : ℝ≥0) (ω : Ω) : StructuralIndex → ℝ
  | .inl _ => (afterOne G).brownian () t ω
  | .inr _ => 0

theorem dependence_loading (t : ℝ≥0) (ω : Ω) (c : StructuralIndex) :
    (cornerNoise.noise (afterOne G)).driver.path t ω (structuralCoordinate c) =
      structuralInnovation G t ω c := by
  cases c <;> simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    cornerNoise, cornerInstance, RationalMind.toInstance, cornerData,
    structuralCoordinate, structuralInnovation]

/-- These are the original II/D4 drift integrals and loaded source
innovations of this run, simultaneously on every nonnegative horizon. -/
theorem dependence_increment : ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, ∀ c,
    (dependenceGlobal G hG ω).state t (structuralCoordinate c) -
      dependenceState (structuralCoordinate c) =
        structuralIntegral G hG t ω c + structuralInnovation G t ω c := by
  filter_upwards [physicalBrownian_global_identification
    (dependenceData G hG).toPhysicalNoiseData] with ω hω t c
  have he := physicalGlobal_coordinate_equation (dependenceGlobal G hG ω) t t.coe_nonneg
    (structuralCoordinate c)
  rw [dependence_initial] at he
  have hn : (dependenceGlobal G hG ω).driver t = (cornerNoise.noise (afterOne G)).driver.path t ω :=
    hω.1 t
  rw [Real.toNNReal_coe, hn, dependence_loading] at he
  cases c <;> simp only [structuralIntegral, structuralCoordinate, add_zero] at he ⊢ <;>
    linarith

theorem dependence_trace_integral (t : ℝ≥0) (ω : Ω) :
    structuralIntegral G hG t ω (.inr (0,())) =
      mindTrace ((dependenceGlobal G hG ω).state t) 0 () := by
  have he := physicalGlobal_coordinate_equation (dependenceGlobal G hG ω) t t.coe_nonneg
    (.inr (.inr (.inr (0,()))))
  have hn : (dependenceGlobal G hG ω).driver t (.inr (.inr (.inr (0,())))) = 0 :=
    (dependenceGlobal G hG ω).driver_trace t 0 ()
  rw [dependence_initial, Real.toNNReal_coe, hn] at he
  change mindTrace ((dependenceGlobal G hG ω).state t) 0 () =
    0 + structuralIntegral G hG t ω (.inr (0,())) + 0 + 0 at he
  simpa only [zero_add, add_zero] using he.symm

theorem dependence_trace_derivative (ω : Ω) :
    HasDerivWithinAt (fun s ↦ mindTrace ((dependenceGlobal G hG ω).state s) 0 ())
      1 (Ici 0) 0 := by
  have hd := physicalGlobal_trace_derivative (dependenceGlobal G hG ω) 0 le_rfl 0 ()
  have he : (dependenceGlobal G hG ω).data.rate () *
      (mindActivity ((dependenceGlobal G hG ω).state 0) 0 -
        mindTrace ((dependenceGlobal G hG ω).state 0) 0 ()) = 1 := by
    rw [dependence_initial]
    norm_num [dependenceGlobal, dependenceData, admittedConstantData, admittedData,
      AmplitudeData.toPhysicalNoiseData, PhysicalNoiseData.globalData,
      canonicalPresenceData, cornerInstance, EquationInstance.drift,
      RationalMind.toInstance, cornerData, dependenceState, mindActivity, mindTrace]
  rwa [he] at hd

def dependenceTime (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩

theorem dependenceTime_pos (n : ℕ) : 0 < dependenceTime n := by
  change (0 : ℝ) < 1 / ((n : ℝ) + 1)
  positivity

theorem dependence_nonzero_section : ∃ n : ℕ,
    G.μ (pastCoin G ∩ {ω | structuralIntegral G hG
      (dependenceTime n) ω (.inr (0,())) ≠ 0}) ≠ 0 := by
  apply exists_nonzero_section (pastCoin_mass G).1
  intro ω _
  obtain ⟨n, hn⟩ := nonzero_section_of_derivative (dependence_trace_derivative G hG ω)
    (by norm_num : (1 : ℝ) ≠ 0)
  refine ⟨n, ?_⟩
  rw [dependence_trace_integral]
  have hz : mindTrace ((dependenceGlobal G hG ω).state 0) 0 () = 0 := by
    rw [dependence_initial]
    rfl
  exact hz ▸ hn

def dependenceStop (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if ω ∈ pastCoin G then dependenceTime n else 0

theorem dependenceStop_bound (n : ℕ) (ω : Ω) :
    dependenceStop G n ω ≤ dependenceTime n := by
  unfold dependenceStop
  split_ifs
  · exact le_rfl
  · exact zero_le

theorem dependenceStop_stopping (n : ℕ) :
    IsStoppingTime (afterOne G).filtration
      (fun ω ↦ (dependenceStop G n ω : WithTop ℝ≥0)) := by
  have hi : IsStoppingTime (afterOne G).filtration
      ((pastCoin G).piecewise (fun _ ↦ ((dependenceTime n : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0))) :=
    (isStoppingTime_const (afterOne G).filtration (dependenceTime n)).piecewise_of_le
      (isStoppingTime_const (afterOne G).filtration 0)
      (i := 0) (fun _ ↦ WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ dependenceTime n))
      (fun _ ↦ le_rfl) (pastCoin_measurable G)
  convert hi using 1
  funext ω
  by_cases hc : ω ∈ pastCoin G
  · simp [dependenceStop, Set.piecewise, hc]
    rfl
  · simp [dependenceStop, Set.piecewise, hc]

/-- Non-independence is obtained from the actual D4 drift integral and an
original relation innovation. Both are components of the full structural
vectors, so independence of those vectors is impossible. The stop is derived
from information present at elapsed time zero and is bounded deterministically.
No nonzero covariance, desired event, or special trajectory is assumed. -/
theorem native_structural_dependence : ∃ n : ℕ,
    IsStoppingTime (afterOne G).filtration
      (fun ω ↦ (dependenceStop G n ω : WithTop ℝ≥0)) ∧
    (∀ ω, dependenceStop G n ω ≤ dependenceTime n) ∧
    ¬ IndepFun (fun ω ↦ structuralIntegral G hG (dependenceStop G n ω) ω)
      (fun ω ↦ structuralInnovation G (dependenceStop G n ω) ω) G.μ := by
  obtain ⟨n, hn⟩ := dependence_nonzero_section G hG
  refine ⟨n, dependenceStop_stopping G n, dependenceStop_bound G n, ?_⟩
  have hz : G.μ {ω | (afterOne G).brownian () (dependenceTime n) ω = 0} = 0 := by
    let := nullSingletonClass_gaussianReal (μ := 0) (ne_of_gt (dependenceTime_pos n))
    have he := ((afterOne G).isBrownian ()).hasLaw_eval (dependenceTime n)
      |>.measure_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)
    change (afterOne G).μ {ω | (afterOne G).brownian () (dependenceTime n) ω = 0} = 0
    rw [he]
    exact measure_singleton 0
  have hm := masked_not_indep (pastCoin_mass G).2 hn hz
  intro hi
  have hc := hi.comp (measurable_pi_apply (.inr (0,()) : StructuralIndex))
    (measurable_pi_apply (.inl (0,0) : StructuralIndex))
  change IndepFun (fun ω ↦ structuralIntegral G hG (dependenceStop G n ω) ω (.inr (0,())))
    (fun ω ↦ structuralInnovation G (dependenceStop G n ω) ω (.inl (0,0))) G.μ at hc
  have hf : (fun ω ↦ structuralIntegral G hG (dependenceStop G n ω) ω (.inr (0,()))) =
      (pastCoin G).indicator
        (fun ω ↦ structuralIntegral G hG (dependenceTime n) ω (.inr (0,()))) := by
    funext ω
    by_cases hω : ω ∈ pastCoin G
    · simp only [dependenceStop, ite_eq_left hω, indicator_of_mem hω]
    · simp [dependenceStop, hω, structuralIntegral]
  have hg : (fun ω ↦ structuralInnovation G (dependenceStop G n ω) ω (.inl (0,0))) =
      (pastCoin G).indicator (fun ω ↦ (afterOne G).brownian () (dependenceTime n) ω) := by
    funext ω
    by_cases hω : ω ∈ pastCoin G
    · simp only [dependenceStop, ite_eq_left hω, indicator_of_mem hω, structuralInnovation]
    · simp only [dependenceStop, ite_eq_right hω, indicator_of_notMem hω, structuralInnovation]
      rw [afterOne_original]
      simp
  rw [hf, hg] at hc
  exact hm hc

end
end MindFormal.CompanionFoundations
