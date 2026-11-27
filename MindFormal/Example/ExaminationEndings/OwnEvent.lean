import MindFormal.Example.ExaminationEndings.Coefficients
set_option linter.style.header false
set_option linter.style.whitespace false

/-! A complete coefficient/innovation event for the two particular
protocols, on their common probability ground. This is an enclosure event;
it does not by itself certify either final IV expiry. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (early : Bool) : StateExperiment Ω 1 2 Unit Unit Unit :=
  endingExperiment rate_pos rate_pos small_pos small_pos noise_pos G hG early

def loading (c : CoordinateIndex (Fin 1) 2 Unit Unit) : ℝ :=
  match c with | .inr (.inr (.inr _)) => 0 | _ => noise

def box (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) (early : Bool) :
    OwnBox (experiment G hG early) 3 where
  starts := {endingStart}
  inputs := {u | u 0 ∈ Icc (1/10:ℝ) (1/2+small)}
  X := 10001/10000
  Xr := 10001/10000
  ρW := 1
  ρv := 20
  KW := 1/1000000
  Kv := 5
  ϖx := small
  ϖW := small
  ϖv := small
  lam := small
  allowance := fun _ ↦ small
  loading := loading
  allowance_pos := fun _ ↦ small_pos
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by rintro _ rfl i l; norm_num [endingStart, mindTrace]
  rate_cap := by
    intro l
    norm_num [experiment, endingExperiment, endingMind, endingData,
      EquationInstance.drift, RationalMind.toInstance, rate, small]
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    rintro _ rfl s hs u q _ hu hq i j
    exact box_relation_drift hs u q hu hq i j
  value_cap := by
    rintro _ rfl s hs u q _ hu _ i b t
    exact box_value_drift hs u q hu i b t
  loading_cap := by
    intro s0 _ s _ _ u q _ _ _ c
    change ∑ j, (mind.amplitude (s,u,q) c j)^2 ≤ loading c ^ 2
    rcases c with c | (c | (c | c)) <;>
      simp [mind, endingMind, endingData, RationalMind.toInstance, loading]
  close_W := by norm_num [small]
  close_v := by norm_num [small]
  close_x := by
    rintro _ rfl i
    norm_num [experiment, endingExperiment, endingMind, endingData,
      EquationInstance.drift, RationalMind.toInstance, endingStart, mindActivity, small]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by let := G.probability; simp [experiment, endingExperiment]
  start_mem := fun _ _ ↦ rfl
  world_mem := by
    intro _ _ h _ t _
    change endingReceived early (t,actionPast t h) 0 ∈ Icc _ _
    exact endingReceived_bounds early t (actionPast t h) 0

theorem box_error (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (early : Bool) :
    (box G hG early).errorProbability = min 1 (8*Real.exp (-(5000/3:ℝ))) := by
  simp only [OwnBox.errorProbability]
  change min 1 (0+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
    2*Real.exp (-(small^2/(2*loading c^2*3)))) = _
  norm_num [Finset.sum_filter, loading, small, noise, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1
  ring

theorem finite_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (early : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-8*Real.exp (-(5000/3:ℝ)) ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment G hG early).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 3,
          InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
            (((experiment G hG early).supportHistory ω).state t) ∧
          ∀ c, |((experiment G hG early).supportHistory ω).driver t.toNNReal c| < small := by
  obtain ⟨good,hm,_,hp,hgood⟩ := (box G hG early).event (by rfl)
  rw [box_error] at hp
  refine ⟨good,hm,?_,hgood⟩
  change 1-min 1 (8*Real.exp (-(5000/3:ℝ))) ≤ G.μ.real good at hp
  have he := min_le_right (1:ℝ) (8*Real.exp (-(5000/3:ℝ)))
  linarith

/-- Union price for both original runs, including every nonzero raw
coordinate. Independence of the two protocols is neither assumed nor used. -/
theorem joint_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧
      1-16*Real.exp (-(5000/3:ℝ)) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ early : Bool,
        (experiment G hG early).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 3,
          InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
            (((experiment G hG early).supportHistory ω).state t) ∧
          ∀ c, |((experiment G hG early).supportHistory ω).driver t.toNNReal c| < small := by
  obtain ⟨A,hAm,hAp,hA⟩ := finite_event G hG true
  obtain ⟨B,hBm,hBp,hB⟩ := finite_event G hG false
  let := G.probability
  have hp : 1-16*Real.exp (-(5000/3:ℝ)) ≤ G.μ.real (A∩B) := by
    have hu := measureReal_union_add_inter (μ := G.μ) (s := A) (t := B) hBm
    have hU : G.μ.real (A∪B) ≤ 1 := measureReal_le_one
    linarith
  have he : 16*Real.exp (-(5000/3:ℝ)) < 1 := by
    have hb : 16 < Real.exp (5000/3:ℝ) := by
      linarith [Real.add_one_le_exp (5000/3:ℝ)]
    rw [Real.exp_neg, ← one_div]
    have hi := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<16) hb
    nlinarith
  refine ⟨A∩B,hAm.inter hBm,lt_of_lt_of_le (by linarith) hp,hp,?_⟩
  intro ω hω early
  cases early
  · exact hB ω hω.2
  · exact hA ω hω.1

end
end MindFormal.ExaminationEndings.EndingCandidate
