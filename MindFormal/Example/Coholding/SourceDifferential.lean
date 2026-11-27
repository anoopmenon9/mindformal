import MindFormal.Example.Coholding.SourceReads
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: identify the printed initial target-rate expression with the
derivative of the complete target in the actual deterministic drift
direction. This is not a derivative of a noisy trajectory. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory Filter RExpr
open scoped BigOperators NNReal Topology

def linearizedState (joint : Bool) (ε t : ℝ) : State := fun c ↦
  approximate joint ε 0 c+t*explicitDrift joint ε sourceFocus (approximate joint ε 0) c

def linearizedInput (joint : Bool) (ε t : ℝ) (i : Fin 3) : ℝ :=
  explicitInput joint ε sourceFocus (linearizedState joint ε t) i

def linearizedTarget (joint : Bool) (ε t : ℝ) : ℝ :=
  linearizedInput joint ε t 0/(1+∑ i, linearizedInput joint ε t i)-ε/6

theorem linearized_input_derivative (joint : Bool) (ε : ℝ) (i : Fin 3) :
    HasDerivAt (fun t ↦ linearizedInput joint ε t i) (initialRawRate joint ε i) 0 := by
  have hw (j : Fin 3) : HasDerivAt
      (fun t ↦ mindRelation (linearizedState joint ε t) i j)
      (explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inl (i,j))) 0 := by
    simpa [linearizedState,mindRelation] using
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inl (i,j)))).const_add
          (mindRelation (approximate joint ε 0) i j)
  have hx (j : Fin 3) : HasDerivAt
      (fun t ↦ mindActivity (linearizedState joint ε t) j)
      (explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inr (.inl j))) 0 := by
    simpa [linearizedState,mindActivity] using
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inr (.inl j)))).const_add
          (mindActivity (approximate joint ε 0) j)
  have hh := (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hw j).mul (hx j)).const_add
    (sourceDrive joint ε sourceFocus i)
  simpa [linearizedInput,explicitInput,initialRawRate,linearizedState,mindRelation,mindActivity] using hh

theorem linearized_input_zero (joint : Bool) (ε : ℝ) (i : Fin 3) :
    linearizedInput joint ε 0 i = initialInput joint ε i := by
  have hz : linearizedState joint ε 0 = approximate joint ε 0 := by
    funext c
    simp [linearizedState]
  unfold linearizedInput
  rw [hz]
  exact initial_input_formula joint ε i

theorem linearized_pool_zero (joint : Bool) (ε : ℝ) :
    1+∑ i, linearizedInput joint ε 0 i = initialPool joint ε := by
  simp only [linearized_input_zero]
  cases joint <;> norm_num [initialInput,initialPool,Fin.sum_univ_succ] <;> ring

theorem linearized_target_derivative (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    HasDerivAt (linearizedTarget joint ε) (initialTargetRate joint ε) 0 := by
  have hp : initialPool joint ε ≠ 0 := by
    cases joint <;> norm_num [initialPool] <;> linarith [hε.1]
  have hd : HasDerivAt (fun t ↦ 1+∑ i, linearizedInput joint ε t i)
      (∑ i, initialRawRate joint ε i) 0 := by
    simpa only [Finset.sum_apply] using (HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      linearized_input_derivative joint ε i).const_add 1
  have hh := ((linearized_input_derivative joint ε 0).div hd
    (by rw [linearized_pool_zero]; exact hp)).sub_const (ε/6)
  change HasDerivAt (linearizedTarget joint ε)
    ((initialRawRate joint ε 0*(1+∑ i, linearizedInput joint ε 0 i)-
      linearizedInput joint ε 0 0*(∑ i, initialRawRate joint ε i))/
        (1+∑ i, linearizedInput joint ε 0 i)^2) 0 at hh
  rw [linearized_pool_zero,linearized_input_zero] at hh
  simpa only [initialInput,↓reduceIte,initialTargetRate] using hh

theorem single_linearized_b {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (t : ℝ) : linearizedInput false ε t 1 = 0 := by
  unfold linearizedInput explicitInput
  simp only [linearizedState,mindRelation,mindActivity,initial_relation_field,initial_activity_field false hε]
  norm_num [sourceDrive,sourceInput,sourceFocus,initialRelationRate,initialActivityRate,
    approximate,coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ]

theorem complete_target_initial_derivative (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (hεp : 0 < ε) :
    HasDerivAt (fun t ↦ sourceTarget joint ε (linearizedState joint ε t)) (initialTargetRate joint ε) 0 := by
  have hd := linearized_target_derivative joint hε
  have hraw : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ linearizedInput joint ε t i := by
    intro i
    by_cases hz : joint = false ∧ i = 1
    · rcases hz with ⟨rfl,rfl⟩
      exact Eventually.of_forall fun t ↦ (single_linearized_b hε t).symm.le
    · have hp : 0 < initialInput joint ε i := by
        cases joint <;> fin_cases i <;> simp_all [initialInput]
        all_goals linarith
      have hp0 : 0 < linearizedInput joint ε 0 i := by simpa only [linearized_input_zero] using hp
      filter_upwards [(linearized_input_derivative joint ε i).continuousAt.tendsto
        (eventually_gt_nhds hp0)] with t ht
      exact ht.le
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 3, 0 ≤ linearizedInput joint ε t i :=
    eventually_all.mpr hraw
  have hpool := pool_bounds joint hε (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) (1/25000))
    sourceFocus source_focus_bounds
  rw [initial_pool_formula] at hpool
  have hpos0 : 0 < linearizedTarget joint ε 0 := by
    unfold linearizedTarget
    rw [linearized_pool_zero,linearized_input_zero]
    norm_num [initialInput]
    apply (lt_div_iff₀ (by linarith [hpool.1] : 0 < initialPool joint ε)).mpr
    nlinarith [hpool.2]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < linearizedTarget joint ε t :=
    hd.continuousAt.tendsto (eventually_gt_nhds hpos0)
  have heq : (fun t ↦ sourceTarget joint ε (linearizedState joint ε t)) =ᶠ[𝓝 0] linearizedTarget joint ε := by
    filter_upwards [hall,hpos] with t ht hp
    have hr (i : Fin 3) : positiveInput joint ε (linearizedState joint ε t) i = linearizedInput joint ε t i :=
      max_eq_left (ht i)
    simp only [sourceTarget,hr]
    exact max_eq_left hp.le
  exact hd.congr_of_eventuallyEq heq

end
end MindFormal.CoholdingSource
