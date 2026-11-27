import MindFormal.Example.ChanceControls.Returns
import MindFormal.Example.ChanceControls.Coefficients
set_option linter.style.header false

/-! The complete physical continuation, including session gaps and final
payment, and closure of its stopped box on its own original drivers. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def constantNoise : ConstantInstanceNoise mind :=
  ⟨fun c j ↦ small*(loading c j : ℝ), fun _ ↦ rfl⟩

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (z : Preparation) (p : Plan) : StateExperiment Ω 8 2 Unit Unit Coord where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := world G z p
  start := ⟨fun _ ↦ start z, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := horizon
  radius := 10
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ allowance
  allow_pos := fun _ _ _ ↦ by norm_num [allowance]
  bound := fun _ ↦ small
  bound_pos := fun _ ↦ small_pos
  amp_bound := by
    intro c v _ _ _
    exact loading_square c v.1 v.2.1 v.2.2

def box (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (z : Preparation) (p : Plan) : OwnBox (experiment G hG z p) horizon where
  starts := {start z}
  inputs := inputSet
  X := 1
  Xr := 1
  ρW := radiusW
  ρv := radiusW
  KW := coefficientBound
  Kv := coefficientBound
  ϖx := allowance
  ϖW := allowance
  ϖv := allowance
  lam := 1
  allowance := fun _ ↦ allowance
  loading := fun _ ↦ small
  allowance_pos := fun _ ↦ by norm_num [allowance]
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by
    intro s hs i l
    rcases Set.mem_singleton_iff.mp hs with rfl
    norm_num [start, preparedState, mindTrace]
  rate_cap := fun _ ↦ by
    norm_num [experiment, mind, data, RationalMind.toInstance, EquationInstance.drift]
  KW_nonneg := by unfold coefficientBound; positivity [small_pos]
  Kv_nonneg := by unfold coefficientBound; positivity [small_pos]
  relation_cap := by
    intro s hs v hv u q _ hu hq i j
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact relation_cap hv u q hu hq i j
  value_cap := by
    intro s hs v hv u q _ hu _ i b t
    rcases Set.mem_singleton_iff.mp hs with rfl
    cases t
    exact value_cap hv u hu q i b
  loading_cap := by
    intro _ _ s _ _ u q _ _ _ c
    exact loading_square c s u q
  close_W := by norm_num [coefficientBound, horizon, allowance, radiusW, small, smallQ]
  close_v := by norm_num [coefficientBound, horizon, allowance, radiusW, small, smallQ]
  close_x := by
    intro s hs i
    rcases Set.mem_singleton_iff.mp hs with rfl
    rw [(start_arrays z).1]
    norm_num [experiment, mind, data, RationalMind.toInstance, EquationInstance.drift, allowance]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1-0 ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := by
    intro ω _ h _ t _ i
    exact input_bounds z p (t,actionPast t h) i

theorem error_small (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (z : Preparation) (p : Plan) : (box G hG z p).errorProbability < 1/100 := by
  have hlarge : (1000000 : ℝ) ≤ Real.exp (allowance^2/(2*small^2*(horizon : ℝ))) := by
    have he := Real.add_one_le_exp (allowance^2/(2*small^2*(horizon : ℝ)))
    norm_num [allowance, small, smallQ, horizon] at he ⊢
    linarith
  have he : Real.exp (-(allowance^2/(2*small^2*(horizon : ℝ)))) ≤ 1/1000000 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hlarge
  have hform : (box G hG z p).errorProbability = min 1
      (96*(2*Real.exp (-(allowance^2/(2*small^2*(horizon : ℝ)))))) := by
    simp [OwnBox.errorProbability, box, small, smallQ, Coord, Content,
      Fintype.card_sum, Fintype.card_prod]
  rw [hform]
  exact (min_le_right _ _).trans_lt (by linarith)

def GoodRun (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (z : Preparation) (p : Plan) (ω : Ω) : Prop :=
  (experiment G hG z p).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t ∈ Icc (0 : ℝ) horizon,
      InCorridorBox (start z).val 1 1 radiusW radiusW
        (((experiment G hG z p).supportHistory ω).state t) ∧
      ∀ c, |((experiment G hG z p).supportHistory ω).driver t.toNNReal c| < allowance

end
end MindFormal.ChanceControls.Native
