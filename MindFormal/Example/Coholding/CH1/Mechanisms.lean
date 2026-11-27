import MindFormal.Example.Coholding.CH1.Outcome
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Identify the complete native reads and certify actual change of both
value elements and the residual gain in the very same noisy CH1 family. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def explicitGain (u : Fin 3 → ℝ) (z : State) : ℝ :=
  1+Saturation.ratio (|explicitResidual u z 0|+|explicitResidual u z 1|)

theorem assembled_inputs_explicit (joint : Bool) (e : ℝ) (u q : Fin 3 → ℝ) (z : State) :
    assembledInputs (mind joint epsilon epsilon_positive epsilon_admissible e).drift u q z =
      explicitInput epsilon u q z := by
  funext i
  have hR (j : Fin 3) : (mind joint epsilon epsilon_positive epsilon_admissible e).drift.residue
      (mindTrace z j) = (epsilon:ℝ)^2*mindTrace z j () :=
    (exact_coefficients joint epsilon epsilon_positive epsilon_admissible e (mindTrace z j) 0).2.2.1
  change max (rawInput (fun j ↦ drive epsilon (u j) (q j) (mindValue z j))
    (fun j ↦ (mind joint epsilon epsilon_positive epsilon_admissible e).drift.residue (mindTrace z j))
      (mindRelation z) (mindActivity z) i) 0 = _
  simp only [rawInput,hR,drive,explicitInput]

theorem assembled_residual_explicit (joint : Bool) (e : ℝ) (u : Fin 3 → ℝ)
    (z : State) (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (mind joint epsilon epsilon_positive epsilon_admissible e).drift u z () b =
      explicitResidual u z b := by
  let d := (mind joint epsilon epsilon_positive epsilon_admissible e).drift
  have hτ : d.τ () = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hrate (l : Unit) : d.rate l = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hp (r : Unit → ℝ) : d.presence r = r () :=
    (exact_coefficients joint epsilon epsilon_positive epsilon_admissible e r 0).2.2.2.1
  have hc (i : Fin 3) : d.presenceDerivative (mindTrace z i) () = 1 := by
    change ((data joint epsilon).drift (data_admissible joint epsilon epsilon_positive epsilon_admissible)).presenceDerivative (mindTrace z i) () = _
    simpa only [data,Rat.cast_one] using (data joint epsilon).presenceDerivative_eq
      (data_admissible joint epsilon epsilon_positive epsilon_admissible) (mindTrace z i) (hz.2 i) ()
  have hpr (i : Fin 3) : assembledPresenceRate d z i = mindActivity z i-mindTrace z i () := by
    simp only [assembledPresenceRate,Fintype.sum_unique,hrate,hc,one_mul]
  have hd : d.reward u b = if b = 0 then u 0+u 1 else 2*u 0+3*u 1 := by
    have hh := exact_delivery joint epsilon epsilon_positive epsilon_admissible e u
    fin_cases b
    · simpa using hh.1
    · simpa using hh.2
  change assembledResidual d u z () b = _
  simp only [assembledResidual,hd,hpr,hp,hτ,div_one,explicitResidual]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem assembled_gain_explicit (joint : Bool) (e : ℝ) (u : Fin 3 → ℝ)
    (z : State) (hz : PhysicalMindState z) :
    (mind joint epsilon epsilon_positive epsilon_admissible e).drift.gain
      (fun a b ↦ |assembledResidual (mind joint epsilon epsilon_positive epsilon_admissible e).drift u z a b|) =
        explicitGain u z := by
  change gain (fun a b ↦ |assembledResidual _ u z a b|) = _
  simp only [gain,explicitGain,abs_abs,assembled_residual_explicit joint e u z hz]

def gainReadE : RExpr Coord := gainE (fun c ↦ .var c) (inputOfE true (.const epsilon))
def gainBox (c : Coord) : ℚ × ℚ := localBox (.inl c)

set_option maxRecDepth 16000 in
theorem gain_read_check : (gainReadE.bound gainBox).ok = true ∧
    (gainReadE.bound gainBox).lip ≤ 10^25 := by decide +kernel

theorem eval_gainReadE (z : State) : gainReadE.eval z = explicitGain (rightInput true epsilon) z := by
  simp [gainReadE,gainE,residualE,ratioE,inputOfE,rightInput,RExpr.eval,RExpr.smul,
    explicitGain,explicitResidual,RationalMind.listSum_finRange,Saturation.ratio,
    mindActivity,mindTrace,mindValue,div_eq_mul_inv]

theorem gain_lipschitz (z y : State) (hz : PhysicalMindState z) (hy : PhysicalMindState y)
    (hnz : ‖z‖ ≤ 1) (hny : ‖y‖ ≤ 1) :
    |explicitGain (rightInput true epsilon) z-explicitGain (rightInput true epsilon) y| ≤
      (10:ℝ)^25*‖z-y‖ := by
  rw [←eval_gainReadE,←eval_gainReadE]
  have hz' := arguments_in_box (rightInput true epsilon) holdingFocus (right_input_bounds true)
    holding_focus_bounds z hz hnz
  have hy' := arguments_in_box (rightInput true epsilon) holdingFocus (right_input_bounds true)
    holding_focus_bounds y hy hny
  have hh := (RExpr.bound_sound gainBox gainReadE gain_read_check.1).2 z y ‖z-y‖
    (fun c ↦ hz' (.inl c)) (fun c ↦ hy' (.inl c)) (fun c ↦ norm_le_pi_norm (z-y) c)
  have hl : ((gainReadE.bound gainBox).lip:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast gain_read_check.2
  exact hh.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

def terminalQ (joint : Bool) (c : Coord) : ℚ :=
  qeval (coefficient0 joint c) epsilon+
    (40*epsilon)*(qeval (coefficient1 joint c) epsilon+coefficient2 joint c*(40*epsilon))

def leftInputQ : Fin 3 → ℚ := ![epsilon-epsilon^2,epsilon,0]
def rightInputQ : Fin 3 → ℚ := ![epsilon,epsilon,0]
def residualQ (u : Fin 3 → ℚ) (z : Coord → ℚ) (b : Fin 2) : ℚ :=
  (if b = 0 then u 0+u 1 else 2*u 0+3*u 1)+
    ∑ j, (z (.inr (.inl j))-2*z (.inr (.inr (.inr (j,())))))*z (.inr (.inr (.inl (j,b,()))))
def gainQ (u : Fin 3 → ℚ) (z : Coord → ℚ) : ℚ :=
  1+(|residualQ u z 0|+|residualQ u z 1|)/(1+|residualQ u z 0|+|residualQ u z 1|)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
-- Evaluate the two complete rational gain reads, retaining every value element.
theorem gain_gap_check : epsilon^2 <
    gainQ leftInputQ (initialQ true epsilon)-gainQ rightInputQ (terminalQ true) := by decide +kernel

theorem gainQ_cast (u : Fin 3 → ℚ) (z : Coord → ℚ) :
    (gainQ u z:ℝ) = explicitGain (fun i ↦ (u i:ℝ)) (fun c ↦ (z c:ℝ)) := by
  simp [gainQ,residualQ,explicitGain,explicitResidual,Saturation.ratio,
    mindActivity,mindTrace,mindValue,Rat.cast_abs,Rat.cast_sum]
  congr 1
  ring

theorem terminalQ_cast (joint : Bool) :
    (fun c ↦ (terminalQ joint c:ℝ)) = approximate joint epsilon lateTime := by
  funext c
  simp only [terminalQ,approximate,reval_cast,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  rfl

theorem reference_gain_gap : (epsilon:ℝ)^2 <
    explicitGain (fun i ↦ (leftInputQ i:ℝ)) (start true epsilon).val-
      explicitGain (rightInput true epsilon) ((reference true).path lateTime) := by
  have hh : (epsilon:ℝ)^2 < (gainQ leftInputQ (initialQ true epsilon):ℝ)-
      (gainQ rightInputQ (terminalQ true):ℝ) := by exact_mod_cast gain_gap_check
  rw [gainQ_cast,gainQ_cast,terminalQ_cast] at hh
  have hr : (fun i ↦ (rightInputQ i:ℝ)) = rightInput true epsilon := by
    funext i
    fin_cases i <;> norm_num [rightInputQ,rightInput]
  rw [hr] at hh
  simpa [start,reference,referencePath] using hh

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeTarget (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : ℝ :=
  let d := (mind joint epsilon epsilon_positive epsilon_admissible e).drift
  let X := (run joint e he G hG).supportHistory ω
  normalizedTarget d.activity.σ d.activity.g (assembledInputs d (X.input t) (X.pulse t) (X.state t)) 0

def nativeGain (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : ℝ :=
  let d := (mind joint epsilon epsilon_positive epsilon_admissible e).drift
  let X := (run joint e he G hG).supportHistory ω
  d.gain (fun a b ↦ |assembledResidual d (X.input t) (X.state t) a b|)

theorem native_input_right (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (ht : 0 < (t:ℝ)) :
    ((run joint e he G hG).supportHistory ω).input t = rightInput joint epsilon := by
  rw [actual_input joint epsilon epsilon_positive epsilon_admissible e he G hG ω hω t t.property]
  simp [ht,rightInput]

theorem native_target_eq (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (ht : 0 < (t:ℝ)) :
    nativeTarget joint e he G hG ω t = currentTarget joint epsilon (actualState joint e he G hG ω t) := by
  dsimp only [nativeTarget]
  rw [assembled_inputs_explicit,native_input_right joint e he G hG ω hω t ht,
    (native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 t t.property,
    held_mode_value]
  have hσ : (mind joint epsilon epsilon_positive epsilon_admissible e).drift.activity.σ = 1 := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hg : (mind joint epsilon epsilon_positive epsilon_admissible e).drift.activity.g = (epsilon:ℝ)/6 := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  rw [hσ,hg]
  rfl

theorem values_actually_change (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    (∀ b, mindValue (actualState true e he G hG ω 0) 0 b () = 0) ∧
    0 < mindValue (actualState true e he G hG ω lateTime) 0 0 () ∧
    mindValue (actualState true e he G hG ω lateTime) 0 0 () <
      mindValue (actualState true e he G hG ω lateTime) 0 1 () := by
  have hb (b : Fin 2) : |mindValue (actualState true e he G hG ω lateTime) 0 b ()-
      mindValue (approximate true epsilon lateTime) 0 b ()| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindValue,
      ContinuousMap.coe_mk] using
      (norm_le_pi_norm _ (.inr (.inr (.inl (0,b,()))))).trans (hc true lateTime)
  have hv (b : Fin 2) : mindValue (approximate true epsilon lateTime) 0 b () =
      if b = 0 then 8*(epsilon:ℝ)^2 else 40*(epsilon:ℝ)^2 := by
    change mindValue (approximate true epsilon (40*(epsilon:ℝ))) 0 b () = _
    fin_cases b <;> norm_num [mindValue,approximate,coefficient0,coefficient1,coefficient2,
      oldCoordinate,CoholdingSource.coefficient0,CoholdingSource.coefficient2,reval] <;> ring
  have h0 := hb 0
  have h1 := hb 1
  rw [hv] at h0 h1
  norm_num at h0 h1
  have hm : 2*errorCap < 8*(epsilon:ℝ)^2 := by norm_num [errorCap,epsilon]
  have hp : (0:ℝ) < (epsilon:ℝ)^2 := by norm_num [epsilon]
  refine ⟨?_,?_,?_⟩
  · intro b
    change mindValue (((run true e he G hG).supportHistory ω).state 0) 0 b () = 0
    rw [physicalGlobal_state_zero]
    exact (initial_rows true epsilon).2.2.2.2.2 0 b ()
  · linarith [(abs_le.mp h0).1]
  · linarith [(abs_le.mp h0).2,(abs_le.mp h1).1]

theorem gain_actually_changes (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run true e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (hc : Close e he G hG ω) :
    nativeGain true e he G hG ω lateTime < nativeGain true e he G hG ω 0 := by
  have hphy := (((run true e he G hG).supportHistory ω).realPath (lateTime:ℝ)).property
  change PhysicalMindState (actualState true e he G hG ω lateTime) at hphy
  have hh := window_box lateTime
  have hl := gain_lipschitz _ _ hphy (reference_physical true hh.1 hh.2)
    (tube_state_norm true e he G hG ω (hc true) lateTime)
    ((reference_norm_bound true lateTime).trans (by norm_num))
  change |explicitGain (rightInput true epsilon) (actualState true e he G hG ω lateTime)-
      explicitGain (rightInput true epsilon) ((reference true).path lateTime)| ≤
    (10:ℝ)^25*‖actualState true e he G hG ω lateTime-(reference true).path lateTime‖ at hl
  have hb := mul_le_mul_of_nonneg_left (hc true lateTime) (by positivity : (0:ℝ) ≤ (10:ℝ)^25)
  have hm : (10:ℝ)^25*errorCap < (epsilon:ℝ)^2 := by norm_num [errorCap,epsilon]
  have hleft : nativeGain true e he G hG ω 0 =
      explicitGain (fun i ↦ (leftInputQ i:ℝ)) (start true epsilon).val := by
    dsimp only [nativeGain]
    have hz : PhysicalMindState (((run true e he G hG).supportHistory ω).state 0) :=
      (((run true e he G hG).supportHistory ω).realPath 0).property
    rw [assembled_gain_explicit true e _ _ hz,
      physicalGlobal_state_zero,
      actual_input true epsilon epsilon_positive epsilon_admissible e he G hG ω hω 0
        (by exact ⟨le_rfl,finiteHorizon.coe_nonneg⟩)]
    norm_num only [lt_self_iff_false,ite_false]
    congr 1
    funext i
    fin_cases i <;> norm_num [leftInputQ]
  have hright : nativeGain true e he G hG ω lateTime =
      explicitGain (rightInput true epsilon) (actualState true e he G hG ω lateTime) := by
    dsimp only [nativeGain]
    rw [assembled_gain_explicit true e _ _ hphy,native_input_right true e he G hG ω hω lateTime
      (by change 0 < (finiteHorizon:ℝ); exact horizon_positive)]
  rw [hleft,hright]
  linarith [(abs_le.mp hl).2,reference_gain_gap]

end
end MindFormal.CoholdingCH1
