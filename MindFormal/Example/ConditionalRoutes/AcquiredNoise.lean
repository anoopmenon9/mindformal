import MindFormal.Example.ConditionalRoutes.AcquiredDisplay
import MindFormal.Example.PageRoleNoise
import MindFormal.Example.PageGain

set_option linter.style.header false
set_option linter.style.longLine false

/-! One original innovation bill through every query and the physical return.
Values retain their original noises; uniform coefficient bounds cover them. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory ProbabilityTheory PageFamily Page Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) (negative task : Bool)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)

def bad : Set Ω := (E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) horizon

/-- The driver is the loading of the original Brownian source at every
time claimed by this construction, including all returned inputs. -/
theorem original_innovations : ∀ᵐ ω ∂B.μ,
    (E).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t ≤ horizon, ∀ c : Coord 11, ((E).supportHistory ω).driver t c =
      ∑ j, matrix parameters.s c j*B.brownian j t ω := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,
    (E).ownPath_constant (constantNoise parameters)] with ω hg hc
  refine ⟨hg,fun t ht c ↦ ?_⟩
  rw [(E).own_driver_eq hg,hc t ht]
  rfl

theorem noise_price : B.μ.real (bad B hB negative task) ≤ 1/100 := by
  have hp := billed_excursion_price parameters B hB horizon (world B negative task)
    (by norm_num [noiseLevel] : 0 < noiseLevel) (by norm_num [horizon])
  have he : Real.exp (-(noiseLevel^2/(2*parameters.s^2*horizon))) ≤ Real.exp (-100000) := by
    apply Real.exp_le_exp.mpr
    norm_num [noiseLevel,parameters,PageRole.parameters,horizon]
  have hE : (100000 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp (100000 : ℝ)]
  have hi : Real.exp (-100000) ≤ (1/100000 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000) hE
  exact hp.trans ((mul_le_mul_of_nonneg_left (he.trans hi) (by norm_num)).trans (by norm_num))

theorem noise_driver :
    ∀ᵐ ω ∂B.μ, ω ∉ bad B hB negative task → ∀ s ∈ Icc (0 : ℝ) horizon, ∀ d : Billed 11,
      |((E).supportHistory ω).driver s.toNNReal (billedRow d)| ≤ noiseLevel :=
  billed_driver parameters B hB horizon (world B negative task) noiseLevel

/-- The actual received stream is read from the entire original record,
with its strict-past restriction. There is no supplied successful history. -/
theorem native_input : ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc (0 : ℝ) horizon,
    ((E).supportHistory ω).input t = strictPastInput (world B negative task).world t
      ((((E).supportHistory ω).toFinite horizon).coupledHistory false).val ω := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hgood t ht
  exact input_from_native_history parameters B hB horizon (world B negative task) ω hgood horizon t ht

theorem gain_moves :
    ∀ᵐ ω ∂B.μ, actualGain ((E).supportHistory ω) 0 = parameters.m ∧
      ∃ t ∈ Ioc (0 : ℝ) (1/10), parameters.m < actualGain ((E).supportHistory ω) t := by
  filter_upwards [native_input B hB negative task] with ω hi
  let G := (E).supportHistory ω
  let hist := ((G.toFinite horizon).coupledHistory false).val
  have hi0 : G.input 0 = 0 := by
    rw [hi 0 ⟨le_rfl,horizon.coe_nonneg⟩,world_read,
      received_before_deadline _ _ _ _ _ _ _ 0 (by norm_num [deadline,ready,queryLength])]
    funext i
    change presentation negative task 0 i = 0
    simp only [presentation,show (0 : ℝ) ≤ ready by norm_num [ready],↓reduceIte]
    have hz : display negative 0 = 0 := by
      apply pulse_zero pulseStart pulseEnd _ pulse_order
      intro k hk
      have h0 : 0 ≤ pulseStart k := by fin_cases k <;> norm_num [pulseStart]
      linarith [hk.1]
    rw [hz]; rfl
  apply gain_nonconstant_of_input parameters B hB horizon (world B negative task) ω rfl rfl
    (by norm_num : (0 : ℝ) < 1/10) hi0
  intro t ht
  have hT : t ≤ ready := ht.2.trans (by norm_num [ready])
  have hH : t ≤ horizon := ht.2.trans (by norm_num [horizon])
  have hshown : display negative t endorse = 1 :=
    (teaching_plateau negative ⟨ht.1,ht.2.trans (by norm_num)⟩).1
  have hu : 1 ≤ G.input t endorse := by
    rw [hi t ⟨ht.1.le,hH⟩]
    have hh := (world_acquisition B negative task hT hist ω endorse).1
    rw [hshown] at hh
    linarith
  exact hu.trans (Finset.single_le_sum (fun j _ ↦ G.input_nonneg t j) (Finset.mem_univ endorse))

end
end MindFormal.ConditionalRoutes.Acquired
