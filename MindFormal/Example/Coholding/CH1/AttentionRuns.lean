import MindFormal.Example.Coholding.CH1.OrderRuns
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete native attention comparisons. Only IV's attention threshold
changes. In the low-attention arm no focus is selected at zero; future IV
events remain endogenous. Equation V and its strict-past world response are
derived in both arms, and every full writer and innovation remains active. -/
namespace MindFormal.CoholdingCH1.Attention
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def run (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 2 Unit Unit Sources :=
  Order.experiment enabled e he G hG P.state P.input P.input_nonnegative P.input_bound

theorem action_guard (enabled : Bool) (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (Order.instance_ enabled e).reads.guards false z i =
      (Order.instance_ true e).reads.guards false z i := by rfl

theorem disabled_guard (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (Order.instance_ false e).reads.guards true z i =
      min (mindActivity z.val i-1/20)
        (mindActivity z.val i+(Order.scale:ℝ)^2*
          (mindValue z.val i 0 ()+mindValue z.val i 1 ())-10) := by
  simp [Order.instance_, RationalMind.toInstance, Order.data, CoholdingCH1.data,
    PhysicalNativeReads.guards, RationalMind.readMap, linearRead, physicalReadState,
    Fin.sum_univ_two]
  congr 1
  ring

theorem action_initial (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    ((((run enabled P e he G hG).supportHistory ω).native Order.horizon false).search 0).event = some (0,0) := by
  let X := (run enabled P e he G hG).supportHistory ω
  let S := X.native Order.horizon false
  have hx : X.state 0 = P.state.val := physicalGlobal_state_zero X
  have hg : 0 ≤ X.reads.guards false (X.realPath 0) 0 := by
    change 0 ≤ (Order.instance_ enabled e).reads.guards false (X.realPath 0) 0
    rw [action_guard, (Order.guards e (X.realPath 0) 0).2]
    change 0 ≤ if (0:Fin 3) ≠ 2 then mindActivity (X.state 0) 0+
      (Order.scale:ℝ)^2*(mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())-1/20 else -1
    rw [hx, P.initial.activity, P.initial.values, P.initial.values]
    norm_num
  have hm : ∀ i, 0 ≤ X.reads.guards false (X.realPath 0) i →
      X.reads.scores false (X.realPath 0) i ≤ X.reads.scores false (X.realPath 0) 0 := by
    intro i _
    change (Order.instance_ enabled e).reads.scores false (X.realPath 0) i ≤
      (Order.instance_ enabled e).reads.scores false (X.realPath 0) 0
    rw [Order.scores, Order.scores]
    change mindActivity (X.state 0) i+(Order.scale:ℝ)^2*
      (mindValue (X.state 0) i 0 ()+mindValue (X.state 0) i 1 ()) ≤
      mindActivity (X.state 0) 0+(Order.scale:ℝ)^2*
      (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())
    rw [hx, P.initial.activity, P.initial.values, P.initial.values, P.initial.values, P.initial.values]
    simpa using P.initial.maximal i
  have hf := native_search_at_release (S.search 0) 0
    (by rw [S.initial_release]; exact Order.horizon.coe_nonneg)
    (by simpa only [S.initial_release] using hg)
    (by simpa only [S.initial_release] using hm)
    (by intro i _ _; exact Fin.zero_le i)
  simpa only [S.initial_release] using hf

theorem focus_zero (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    ((run enabled P e he G hG).supportHistory ω).pulse 0 =
      heldMode (if enabled then some 0 else none) := by
  cases enabled
  · let X := (run false P e he G hG).supportHistory ω
    let S := X.native Order.horizon true
    have hx : X.state 0 = P.state.val := physicalGlobal_state_zero X
    have hg (i : Fin 3) : X.reads.guards true (X.realPath 0) i < 0 := by
      change (Order.instance_ false e).reads.guards true (X.realPath 0) i < 0
      rw [disabled_guard]
      change min (mindActivity (X.state 0) i-1/20)
        (mindActivity (X.state 0) i+(Order.scale:ℝ)^2*
          (mindValue (X.state 0) i 0 ()+mindValue (X.state 0) i 1 ())-10) < 0
      rw [hx, P.initial.values, P.initial.values]
      have hi := P.initial.maximal i
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    funext i
    rw [physicalGlobal_native_focus_field X Order.horizon 0 ⟨le_rfl, Order.horizon.coe_nonneg⟩]
    change nativeFocusPulse S 0 i = heldMode none i
    have hn : ¬ ∃ m s, (S.search m).event = some (s,i) ∧ s ≤ 0 ∧ 0 < s+X.pause true := by
      rintro ⟨m,s,hs,hs0,-⟩
      have ht := native_event_time_lower S m s i hs
      have ht0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le) ht
      have hs_eq : s = 0 := le_antisymm hs0 ht0
      subst s
      exact (not_le.mpr (hg i)) ((S.search m).attained 0 i hs).2.2
    simp only [nativeFocusPulse, hn, ite_false, heldMode, reduceCtorEq]
  · exact (Order.short_window P e he G hG ω).2 0 ⟨le_rfl, Order.horizon.coe_nonneg⟩

theorem action_history (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (k : ℕ) :
    ((((run enabled P e he G hG).supportHistory ω).toFinite Order.horizon).coupledHistory false).val.val k =
      if k = 0 then (0, Sum.inl 0) else emptyActionSlot (Fin 3) := by
  let X := (run enabled P e he G hG).supportHistory ω
  let D := X.toFinite Order.horizon
  have hh := congrArg (fun h : FiniteActionHistory (Fin 3) ↦ h.val k)
    ((physical_coupled_solution D).2 false)
  have hf : ((X.native Order.horizon false).search 0).event = some (0,0) :=
    action_initial enabled P e he G hG ω
  have hpause : X.pause false = 1 := by change ((1:ℚ):ℝ) = 1; norm_num
  have hp : (Order.horizon:ℝ) < X.pause false := by
    rw [hpause]; norm_num [Order.horizon]
  by_cases hk : k = 0
  · subst k
    have he : ((D.observe D.coupledPath false).search 0).event = some (0,0) :=
      (physicalGlobal_native_event X Order.horizon false 0).symm.trans hf
    simpa only [nativeActionHistory, he, ite_true] using hh
  · have he : ((D.observe D.coupledPath false).search k).event = none :=
      (physicalGlobal_native_event X Order.horizon false k).symm.trans
      ((native_short_records (X.native Order.horizon false) 0 hf hp).2 k (Nat.pos_of_ne_zero hk))
    simpa only [nativeActionHistory, he, hk, ite_false] using hh

theorem received (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run enabled P e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) Order.horizon) :
    ((run enabled P e he G hG).supportHistory ω).input t =
      fun i ↦ P.input i + if i = 0 ∧ 0 < t then (Order.scale:ℝ)^2 else 0 := by
  let X := (run enabled P e he G hG).supportHistory ω
  let D := X.toFinite Order.horizon
  have hh (k : ℕ) : (D.coupledHistory false).val.val k =
      if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3) := action_history enabled P e he G hG ω k
  have hp : CoholdingCH1.hasFirstAct (actionPast t (D.coupledHistory false).val) ↔ 0 < t := by
    by_cases ht' : 0 < t
    · exact iff_of_true ⟨0, by simp [actionPast, hh, ht']⟩ ht'
    · refine iff_of_false ?_ ht'
      rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst k; simp [actionPast, hh, ht', emptyActionSlot] at hk
      · simp [actionPast, hh, hk0, emptyActionSlot] at hk
  rw [physicalGlobal_input_eq X Order.horizon t ht]
  change (if (run enabled P e he G hG).own.data.toPhysicalNoiseData.Good ω then
    Order.inputRead P.input (actionPast (max t 0) (D.coupledHistory false).val) else 0) = _
  rw [ite_eq_left good, max_eq_left ht.1]
  funext i
  simp only [Order.inputRead, hp]

def actualTarget (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) (i : Fin 3) : ℝ :=
  let X := (run enabled P e he G hG).supportHistory ω
  normalizedTarget (Order.instance_ enabled e).activity.σ (Order.instance_ enabled e).activity.g
    (assembledInputs (Order.instance_ enabled e).drift (X.input t) (X.pulse t) (X.state t)) i

theorem initial_target (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run enabled P e he G hG).own.data.toPhysicalNoiseData.Good ω) (i : Fin 3) :
    actualTarget enabled P e he G hG ω 0 i =
      normalizedTarget 1 ((Order.scale:ℝ)/6)
        (assembledInputs (Order.instance_ true e).drift P.input
          (heldMode (if enabled then some 0 else none)) P.state.val) i := by
  have hσ : (Order.instance_ enabled e).activity.σ = 1 := by
    norm_num [Order.instance_, RationalMind.toInstance, Order.data, CoholdingCH1.data]
  have hg : (Order.instance_ enabled e).activity.g = (Order.scale:ℝ)/6 := by
    norm_num [Order.instance_, RationalMind.toInstance, Order.data, CoholdingCH1.data, Order.scale]
  have hd : (Order.instance_ enabled e).drift = (Order.instance_ true e).drift := by rfl
  have hu := received enabled P e he G hG ω good 0 ⟨le_rfl, Order.horizon.coe_nonneg⟩
  simp only [lt_self_iff_false, and_false, ite_false, add_zero] at hu
  dsimp only [actualTarget]
  rw [hσ, hg, hd, physicalGlobal_state_zero, hu, focus_zero]
  rfl

def good (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (run enabled P e he G hG).own.data.toPhysicalNoiseData.Good ω}

theorem good_measurable (enabled : Bool) (P : Order.Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    MeasurableSet (good enabled P e he G hG) :=
  ((run enabled P e he G hG).own.data.toPhysicalNoiseData.filtration.le 0) _
    (physicalBrownian_good_measurable _)

end
end MindFormal.CoholdingCH1.Attention
