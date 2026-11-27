import MindFormal.Example.Coholding.CH1.OrderBase
import MindFormal.Example.Coholding.CH1.Expressions
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.CoholdingCH1.Order
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

structure Preparation where
  state : PhysicalState 3 2 Unit Unit
  input : Fin 3 → ℝ
  input_nonnegative : 0 ≤ input
  input_bound : ∀ i, input i ≤ 5
  initial : InitialZero state

variable {Ω : Type*} [MeasurableSpace Ω]

def run (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 2 Unit Unit Sources :=
  experiment true e he G hG P.state P.input P.input_nonnegative P.input_bound

theorem initial (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (c : Bool) :
    ((((run P e he G hG).supportHistory ω).native horizon c).search 0).event = some (0,0) :=
  native_initial e he G hG P.state P.initial P.input P.input_nonnegative P.input_bound ω c

theorem short_window (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    (∀ c m, 0 < m → ((((run P e he G hG).supportHistory ω).native horizon c).search m).event = none) ∧
    ∀ t ∈ Icc (0:ℝ) horizon, ((run P e he G hG).supportHistory ω).pulse t = heldMode (some 0) := by
  let X := (run P e he G hG).supportHistory ω
  have hp (c : Bool) : X.pause c = 1 := by change ((1:ℚ):ℝ) = 1; norm_num
  have hh (c : Bool) : (horizon:ℝ) < X.pause c := by rw [hp]; norm_num [horizon]
  have hf (c : Bool) := initial P e he G hG ω c
  refine ⟨fun c m hm ↦ (native_short_records (X.native horizon c) 0 (hf c) (hh c)).2 m hm, ?_⟩
  intro t ht
  funext i
  rw [physicalGlobal_native_focus_field X horizon t ht i]
  exact congrFun (native_short_pulse (X.native horizon true) 0 (hf true) (hh true) t ht) i

theorem action_history (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (k : ℕ) :
    ((((run P e he G hG).supportHistory ω).toFinite horizon).coupledHistory false).val.val k =
      if k = 0 then (0, Sum.inl 0) else emptyActionSlot (Fin 3) := by
  let X := (run P e he G hG).supportHistory ω
  let D := X.toFinite horizon
  have hh := congrArg (fun h : FiniteActionHistory (Fin 3) ↦ h.val k)
    ((physical_coupled_solution D).2 false)
  by_cases hk : k = 0
  · subst k
    have hf : ((D.observe D.coupledPath false).search 0).event = some (0,0) :=
      (physicalGlobal_native_event X horizon false 0).symm.trans (initial P e he G hG ω false)
    simpa only [nativeActionHistory, hf, ite_true] using hh
  · have hf : ((D.observe D.coupledPath false).search k).event = none :=
      (physicalGlobal_native_event X horizon false k).symm.trans
        ((short_window P e he G hG ω).1 false k (Nat.pos_of_ne_zero hk))
    simpa only [nativeActionHistory, hf, hk, ite_false] using hh

theorem received (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run P e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :
    ((run P e he G hG).supportHistory ω).input t =
      fun i ↦ P.input i + if i = 0 ∧ 0 < t then (scale:ℝ)^2 else 0 := by
  let X := (run P e he G hG).supportHistory ω
  let D := X.toFinite horizon
  have hh (k : ℕ) : (D.coupledHistory false).val.val k =
      if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3) := action_history P e he G hG ω k
  have hp : CoholdingCH1.hasFirstAct (actionPast t (D.coupledHistory false).val) ↔ 0 < t := by
    by_cases ht' : 0 < t
    · exact iff_of_true ⟨0, by simp [actionPast, hh, ht']⟩ ht'
    · refine iff_of_false ?_ ht'
      rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst k; simp [actionPast, hh, ht', emptyActionSlot] at hk
      · simp [actionPast, hh, hk0, emptyActionSlot] at hk
  rw [physicalGlobal_input_eq X horizon t ht]
  change (if (run P e he G hG).own.data.toPhysicalNoiseData.Good ω then
    inputRead P.input (actionPast (max t 0) (D.coupledHistory false).val) else 0) = _
  rw [ite_eq_left good, max_eq_left ht.1]
  funext i
  simp only [inputRead, hp]

theorem received_zero (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run P e he G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((run P e he G hG).supportHistory ω).input 0 = P.input := by
  rw [received P e he G hG ω good 0 ⟨le_rfl, horizon.coe_nonneg⟩]
  simp

def actualTarget (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) (i : Fin 3) : ℝ :=
  let X := (run P e he G hG).supportHistory ω
  normalizedTarget (instance_ true e).activity.σ (instance_ true e).activity.g
    (assembledInputs (instance_ true e).drift (X.input t) (X.pulse t) (X.state t)) i

/-- Exact current target, evaluated only after the original run's native
focus and strict-past received input have been identified. -/
theorem initial_target (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run P e he G hG).own.data.toPhysicalNoiseData.Good ω) (i : Fin 3) :
    actualTarget P e he G hG ω 0 i =
      normalizedTarget 1 ((scale:ℝ)/6)
        (assembledInputs (instance_ true e).drift P.input (heldMode (some 0)) P.state.val) i := by
  have hσ : (instance_ true e).activity.σ = 1 := by
    norm_num [instance_, RationalMind.toInstance, data, CoholdingCH1.data]
  have hg : (instance_ true e).activity.g = (scale:ℝ)/6 := by
    norm_num [instance_, RationalMind.toInstance, data, CoholdingCH1.data, scale]
  dsimp only [actualTarget]
  rw [hσ, hg, physicalGlobal_state_zero, received_zero P e he G hG ω good,
    (short_window P e he G hG ω).2 0 ⟨le_rfl, horizon.coe_nonneg⟩]
  rfl

def good (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (run P e he G hG).own.data.toPhysicalNoiseData.Good ω}

theorem good_measurable (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    MeasurableSet (good P e he G hG) :=
  ((run P e he G hG).own.data.toPhysicalNoiseData.filtration.le 0) _
    (physicalBrownian_good_measurable _)

theorem good_mass (P : Preparation) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    G.μ.real (good P e he G hG) = 1 := by
  let S := (run P e he G hG).own.data.toPhysicalNoiseData
  have : IsProbabilityMeasure S.μ := G.probability
  change S.μ.real {ω | S.Good ω} = 1
  rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
  simp

end
end MindFormal.CoholdingCH1.Order
