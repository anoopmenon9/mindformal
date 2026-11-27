import MindFormal.Example.A705SupportPrograms.SharedNoise
import MindFormal.Run.PhysicalBrownianRun
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open A705SupportPrograms
open A617PaperConsumers.Formation (Billed billedRow)
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := Shared.Coord

def horizon : ℝ≥0 := 21 / 100

def radius : ℝ := 1 / 10 ^ 5

/-- The original C cue, independent of both histories and randomness;
all primary and other ports receive zero. -/
def cue : Fin 6 → ℝ := fun i ↦ if i = 2 then 600 else 0

variable {Ω : Type*} [MeasurableSpace Ω]

def cueWorld (B : EquationGround Ω Coord) : ConstructedWorld (Shared.mind Shared.amplitude) B where
  world := fun _ _ _ ↦ cue
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := .of_forall fun _ _ _ _ _ ↦ ⟨600, by norm_num, fun _ _ ↦
      (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 600)).mpr fun i ↦ by
        change ‖cue i‖ ≤ 600
        simp only [cue]
        split_ifs <;> norm_num⟩ }
  nonnegative := by
    intro _ _ _ _ _ i
    change 0 ≤ cue i
    simp only [cue]
    split_ifs <;> norm_num
  off_sensed := by
    intro _ _ _ _ _ i hi
    change cue i = 0
    have h : i ≠ 2 := by
      intro he
      subst i
      norm_num [Shared.mind,Shared.base,A617PaperConsumers.Formation.base,
        RationalMind.toInstance] at hi
    simp only [cue,h,ite_false]

/-- Both native clocks and the complete II/III/D4 evolution are constructed
at the original common start, amplitude, gain and fixed horizon. -/
def experiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  Shared.experimentWorld Shared.amplitude Shared.amplitude_pos B hB horizon (cueWorld B)

/-- Explicit original-start/constant-gain binding of the constructed run. -/
theorem original_setup (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    (experiment B hB).mind = Shared.mind Shared.amplitude ∧
    (experiment B hB).start.state = (fun _ ↦ A617PaperConsumers.Formation.start) ∧
    (experiment B hB).horizon = 21 / 100 ∧
    (∀ z, (experiment B hB).mind.gain z = 1 / 100) ∧
    Fintype.card Billed = 54 := by
  refine ⟨rfl,rfl,rfl,?_,by decide⟩
  intro z
  exact Shared.gain_eq z

/-- The two-copy original innovation price is no larger than the printed
Doob allowance. This uses a stronger installed Brownian maximal bound;
no independence between the copies is required or claimed. -/
theorem original_price :
    2 * (108 * Real.exp (-(radius ^ 2 /
      (2 * Shared.amplitude ^ 2 * horizon)))) ≤ 567 / 10 ^ 6 := by
  have h1 : Real.exp (-(radius ^ 2 /
      (2 * Shared.amplitude ^ 2 * horizon))) ≤ Real.exp (-16) :=
    Real.exp_le_exp.mpr (by norm_num [radius,horizon,Shared.amplitude])
  have h2 : Real.exp (-1) < (2 / 5 : ℝ) := by
    rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have h3 := pow_le_pow_left₀ (Real.exp_pos (-1)).le h2.le 16
  have he : Real.exp (-16) = Real.exp (-1) ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he] at h1
  have h4 : 2 * (108 * ((2 / 5 : ℝ) ^ 16)) ≤ 567 / 10 ^ 6 := by norm_num
  nlinarith

/-- Two original marginal native runs admit one measurable good event
bounding all 108 scaled activity/relation/value innovation paths through .21,
with escape probability at most .000567. This applies to every declared
marginal-preserving coupling, including singular identical coupling. -/
theorem native_pair_escape
    (B₀ B₁ : EquationGround Ω Coord) (h₀ : CompletedEquationGround B₀)
    (h₁ : CompletedEquationGround B₁) (hμ : B₁.μ = B₀.μ) :
    ∃ E : Set Ω, MeasurableSet E ∧ B₀.μ.real Eᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ E,
        (experiment B₀ h₀).own.data.toPhysicalNoiseData.Good ω ∧
        (experiment B₁ h₁).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
          |((experiment B₀ h₀).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius ∧
          |((experiment B₁ h₁).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius := by
  have := B₀.probability
  obtain ⟨E₀,hm₀,hp₀,hs₀⟩ := Shared.tube_event B₀ h₀ horizon (cueWorld B₀)
    (b := radius) (by norm_num [radius]) (by norm_num [horizon])
  obtain ⟨E₁,hm₁,hp₁,hs₁⟩ := Shared.tube_event B₁ h₁ horizon (cueWorld B₁)
    (b := radius) (by norm_num [radius]) (by norm_num [horizon])
  rw [hμ] at hp₁
  refine ⟨E₀ ∩ E₁,hm₀.inter hm₁,?_,?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans
      ((add_le_add hp₀ hp₁).trans (by linarith [original_price]))
  · intro ω hω
    refine ⟨(hs₀ ω hω.1).1,(hs₁ ω hω.2).1,fun t ht d ↦ ?_⟩
    exact ⟨(hs₀ ω hω.1).2 t ht d,(hs₁ ω hω.2).2 t ht d⟩

/-- Equality of original marginal data is derived at identical loading;
proof fields do not create a second completion. -/
theorem ground_eq_of_identical
    (B₀ B₁ : EquationGround Ω Coord) (hμ : B₁.μ = B₀.μ)
    (hℱ : B₁.filtration = B₀.filtration)
    (hb : B₁.brownian = B₀.brownian) : B₁ = B₀ := by
  cases B₀
  cases B₁
  cases hμ
  cases hℱ
  cases hb
  rfl

/-- At identical coupling, the constructed original native state and both
complete clock records agree, path by path on every finite observation.
No record agreement or successful C event is supplied. -/
theorem identical_native_records
    (B₀ B₁ : EquationGround Ω Coord) (h₀ : CompletedEquationGround B₀)
    (h₁ : CompletedEquationGround B₁) (hμ : B₁.μ = B₀.μ)
    (hℱ : B₁.filtration = B₀.filtration)
    (hb : B₁.brownian = B₀.brownian) :
    ∀ ω, (experiment B₁ h₁).supportHistory ω = (experiment B₀ h₀).supportHistory ω := by
  have h := ground_eq_of_identical B₀ B₁ hμ hℱ hb
  subst B₁
  intro ω
  rfl

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
