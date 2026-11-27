import MindFormal.Run.PhysicalGlobalAdaptation
import MindFormal.Tools.MatrixExcursion
import MindFormal.Run.CoupledHorizon
import MindFormal.Run.PhysicalCoupledMeasurability
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- 02.12: primitive stochastic data of the run, for any case of noise. The supplied measure
and filtration contain every measure-zero set already at time zero; this is
the explicit completion hypothesis used for the null-set extension. The noise is the case's
data, read only through its driver, which meets the interface; its trace rows are zero. The
regular physical coefficients, nonnegative rates, F0-measurable physical start,
history-joint progressive/common-bounded causal world with nonnegative input, actual
continuous IV/V reads and positive pauses are all inputs. No solution, endogenous
adaptation, stopping time or measurable solver is an input. -/
structure PhysicalNoiseData (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  μ : Measure Ω
  filtration : Filtration ℝ≥0 mΩ
  complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[filtration 0] s
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : Ω → PhysicalState N n T Λ
  start_measurable : Measurable[filtration 0] (fun z ↦ (start z).val)
  noise : 𝒩.Data μ filtration
  trace_zero : ∀ t z i l, (𝒩.driver noise).path t z (.inr (.inr (.inr (i, l)))) = 0
  world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ
  causal : CausalWorldHyp μ filtration world
  nonnegative : ∀ z h, ChronologicalHistory h → ∀ t, 0 ≤ t →
    0 ≤ strictPastInput world t h z
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  reads : PhysicalNativeReads N n T

/-- 02.12: the primitive stochastic data for constant noise, the one built case: a fixed
matrix loading of a finite supplied Brownian family. Brownian existence is external data. -/
abbrev PhysicalBrownianData (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :=
  PhysicalNoiseData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: the run's noise driver, which meets the interface. -/
def PhysicalNoiseData.driver (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    NoiseDriver S.μ S.filtration (CoordinateIndex (Fin N) n T Λ) J :=
  𝒩.driver S.noise

/-- 02.12: ONE good realization condition, before all histories/horizons. -/
def PhysicalNoiseData.Good (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (z : Ω) : Prop :=
  Continuous (fun t ↦ S.driver.path t z) ∧
    S.driver.path 0 z = 0 ∧
    ∀ h, ChronologicalHistory h → ∀ H : ℝ, 0 ≤ H →
      ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖strictPastInput S.world t h z‖ ≤ U

/-- 02.12, common event: for the exact primitive PhysicalNoiseData hypotheses, one AE set
supplies continuous zero-start driver paths and bounds for every valid history on every
finite horizon.
Only three AE assertions are intersected; horizons and histories stay inside. -/
theorem physicalBrownian_good_ae (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ, S.Good z := by
  filter_upwards [S.driver.continuous, S.driver.zero, S.causal.common_bound]
    with z hc hz hb
  exact ⟨hc, hz, hb⟩

/-- 02.12, completed filtration: the common full-measure
event is measurable at time zero because its complement has measure zero.
This uses precisely PhysicalNoiseData.complete, not right-continuity or
an assumed adapted run. -/
theorem physicalBrownian_good_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    MeasurableSet[S.filtration 0] {z | S.Good z} := by
  have hn : S.μ {z | ¬ S.Good z} = 0 := ae_iff.mp (physicalBrownian_good_ae S)
  simpa only [Set.compl_ofPred, not_not] using
    @MeasurableSet.compl Ω {z | ¬ S.Good z} (S.filtration 0) (S.complete _ hn)

/-- 02.12: all-horizon primitive data, using the original noise driver
and world on the common event and zero driver/input on its null complement.
The original physical start, coefficients, IV/V reads and pauses are preserved. -/
def PhysicalNoiseData.globalData (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (z : Ω) : PhysicalGlobalData N n T Λ where
  data := S.data
  regular := S.regular
  rate_nonneg := S.rate_nonneg
  start := S.start z
  driver := if hz : S.Good z then
    ⟨fun t ↦ S.driver.path t z, hz.1⟩ else 0
  driver_zero := by
    split_ifs with hz
    · exact hz.2.1
    · rfl
  driver_trace := by
    intro t i l
    split_ifs
    · exact S.trace_zero t z i l
    · rfl
  read := fun t h ↦ if S.Good z then S.world t h z else 0
  measurable := by
    intro h hh
    by_cases hz : S.Good z
    · simpa only [hz, ite_true, strictPastInput] using
        causalWorld_fixed_history_measurable S.μ S.filtration S.world S.causal h hh z
    · simp only [hz, ite_false]
      exact measurable_const
  nonnegative := by
    intro h hh t ht
    split_ifs
    · exact S.nonnegative z h hh t ht
    · exact le_rfl
  bounded := by
    intro h hh H hH
    by_cases hz : S.Good z
    · simpa only [hz, ite_true, strictPastInput] using hz.2.2 h hh H hH
    · exact ⟨0, le_rfl, by simp [hz]⟩
  pause := S.pause
  pause_pos := S.pause_pos
  reads := S.reads

/-- 02.12, original-data identification on one AE set:
the constructed global data retain the exact supplied start, coefficients,
reads and pauses definitionally, and on the common event their driver and
world are the original noise driver and strict-past world for ALL times/histories.
The all-horizon physical path, regulator, native records and count caps are
then the constructions of PhysicalGlobalData on this single realization. -/
theorem physicalBrownian_global_identification (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ,
      (∀ t, (S.globalData z).driver t = S.driver.path t z) ∧
      (∀ t h, (S.globalData z).read t h = S.world t h z) ∧
      (∀ H t : ℝ≥0, ∀ ht : t ≤ H,
        (S.globalData z).path t = ((S.globalData z).toFinite H).coupledPath
          ⟨t, t.property, ht⟩) ∧
      (∀ H : ℝ≥0, ∀ c,
        Set.Finite {j | censorNativeEvent H ((S.globalData z).event c j) ≠ none} ∧
        Set.ncard {j | censorNativeEvent H ((S.globalData z).event c j) ≠ none} ≤
          1 + ⌊(H : ℝ) / S.pause c⌋₊) := by
  filter_upwards [physicalBrownian_good_ae S] with z hz
  refine ⟨?_, ?_, physicalGlobal_path_eq _, physicalGlobal_event_count _⟩
  · intro t
    simp [PhysicalNoiseData.globalData, hz]
  · intro t h
    simp [PhysicalNoiseData.globalData, hz]

/-- 02.12, stochastic foundation: under exactly the
primitive PhysicalNoiseData hypotheses, the global physical state is
adapted and progressive, its global continuous-path map is Borel measurable,
both native record-prefix processes are adapted, and every native event is a
stopping time (infinity for an absent event). Completion justifies the common
null-set extension. Picard measurability and finite censoring discharge all
coupled-solver and native-record conclusions; none are hypotheses. -/
theorem physicalBrownian_adapted_stopping (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Adapted S.filtration (fun t z ↦ (S.globalData z).path t) ∧
      Adapted S.filtration (fun H z ↦ ((S.globalData z).toFinite H).coupledHistory) ∧
      IsProgressive S.filtration (fun t z ↦ (S.globalData z).path t) ∧
      Measurable (fun z ↦ (S.globalData z).path) ∧
      ∀ c j, IsStoppingTime S.filtration (fun z ↦ (S.globalData z).hitTime c j) := by
  apply physicalGlobal_adapted_stopping S.globalData S.filtration S.data S.regular
    (fun _ ↦ rfl) S.start_measurable ?_ ?_ S.reads (fun _ ↦ rfl)
    S.pause S.pause_pos (fun _ ↦ rfl)
  · intro t
    have he : (fun z ↦ (S.globalData z).driver t) =
        (fun z ↦ if S.Good z then S.driver.path t z else 0) := by
      funext z
      dsimp [PhysicalNoiseData.globalData]
      split_ifs <;> rfl
    have hg := (S.filtration.mono (show (0 : ℝ≥0) ≤ t from bot_le)) _
      (physicalBrownian_good_measurable S)
    have hl (i) := (S.driver.adapted i t).measurable
    change Measurable[S.filtration t] (fun z ↦ (S.globalData z).driver t)
    rw [he]
    let : MeasurableSpace Ω := S.filtration t
    exact Measurable.ite hg (Measurable.of_eval hl) measurable_const
  · intro H
    have hm := causalWorld_compact_input_measurable S.μ S.filtration S.world S.causal H
    have hg := (S.filtration.mono (show (0 : ℝ≥0) ≤ H from bot_le)) _
      (physicalBrownian_good_measurable S)
    let : MeasurableSpace Ω := S.filtration H
    exact Measurable.ite (hg.preimage measurable_fst.fst) hm measurable_const


end
end MindFormal
