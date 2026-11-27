import MindFormal.Run.PhysicalCausality
import MindFormal.Run.TraceSolution
import MindFormal.Tools.ScalarRestart
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A projection of the already installed physical solution. This contains
no solver or stationary conclusion. It permits estimates to consume native
residual preparations without imposing empty entering clocks or pulses. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

structure Evolution (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ] where
  data : MindDriftData (Fin N) n T Λ
  start : PhysicalState N n T Λ
  path : C(ℝ≥0, PhysicalState N n T Λ)
  driver : C(ℝ≥0, MindState (Fin N) n T Λ)
  driver_zero : driver 0 = 0
  driver_trace : ∀ t i l, mindTrace (driver t) i l = 0
  input : ℝ → Fin N → ℝ
  pulse : ℝ → Fin N → ℝ
  input_version : ∀ H : ℝ≥0, ∃ u : ℝ → Fin N → ℝ,
    Measurable u ∧ EqOn input u (Ico 0 (H : ℝ))
  input_nonneg : ∀ t i, 0 ≤ input t i
  pulse_mem : ∀ t i, pulse t i ∈ ({0, 1} : Set ℝ)
  solution : ∀ H : ℝ≥0,
    PhysicalFixedSolution H.coe_nonneg data input pulse start.val
      ⟨fun t ↦ driver ⟨t, t.property.1⟩, by fun_prop⟩
      ⟨fun t ↦ (path ⟨t, t.property.1⟩).val, by fun_prop⟩

namespace Evolution
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def realPath (R : Evolution N n T Λ) : C(ℝ, PhysicalState N n T Λ) :=
  ⟨fun t ↦ R.path t.toNNReal, by fun_prop⟩

def state (R : Evolution N n T Λ) : C(ℝ, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ (R.realPath t).val, by fun_prop⟩

def finitePath (R : Evolution N n T Λ) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ (R.path ⟨t, t.property.1⟩).val, by fun_prop⟩

def finiteDriver (R : Evolution N n T Λ) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ R.driver ⟨t, t.property.1⟩, by fun_prop⟩

theorem state_at (R : Evolution N n T Λ) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    R.state t = R.finitePath H t := by
  change (R.path (t : ℝ).toNNReal).val = (R.path ⟨t, t.property.1⟩).val
  exact congrArg (fun u : ℝ≥0 ↦ (R.path u).val)
    (Subtype.ext (Real.coe_toNNReal t t.property.1))

theorem state_finite (R : Evolution N n T Λ) (H : ℝ≥0)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    R.state t = (R.finitePath H).IccExtend H.coe_nonneg t := by
  change R.state t = Set.IccExtend H.coe_nonneg (R.finitePath H) t
  rw [Set.IccExtend_val H.coe_nonneg (R.finitePath H) ⟨t, ht⟩]
  exact R.state_at H ⟨t, ht⟩

theorem state_zero (R : Evolution N n T Λ) : R.state 0 = R.start.val :=
  (R.state_at 0 ⟨0, le_rfl, le_rfl⟩).trans (R.solution 0).1

theorem drift_integrable (R : Evolution N n T Λ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t ↦ assembledDrift R.data (R.input t) (R.pulse t) (R.state t)) volume a b := by
  let H : ℝ≥0 := ⟨b, ha.trans hab⟩
  have hi := (R.solution H).2.2.choose
  have hi' := hi.mono_set (show uIcc a b ⊆ uIcc 0 (H : ℝ) by
    rw [uIcc_of_le hab, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc ha le_rfl)
  change IntervalIntegrable (fun t ↦ assembledDrift R.data (R.input t) (R.pulse t)
    ((R.finitePath H).IccExtend H.coe_nonneg t)) volume a b at hi'
  apply hi'.congr
  intro t ht
  rw [uIoc_of_le hab] at ht
  dsimp only
  rw [← R.state_finite H t ⟨ha.trans ht.1.le, ht.2⟩]

theorem drift_coordinate_integrable (R : Evolution N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t ↦ assembledDrift R.data (R.input t) (R.pulse t) (R.state t) j) volume a b := by
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hi := R.drift_integrable ha hab
  exact ⟨proj.integrable_comp hi.1, proj.integrable_comp hi.2⟩

theorem unreflected_equation (R : Evolution N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false)
    (t : ℝ) (ht : 0 ≤ t) :
    R.state t j = R.state 0 j +
      (∫ s in (0 : ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j) +
      R.driver t.toNNReal j := by
  let H : ℝ≥0 := ⟨t, ht⟩
  let τ : HorizonTime (H : ℝ) := ⟨t, ht, le_rfl⟩
  obtain ⟨_, _, hi, he⟩ := R.solution H
  let f := fun s ↦ assembledDrift R.data (R.input s) (R.pulse s)
    ((R.finitePath H).IccExtend H.coe_nonneg s)
  change IntervalIntegrable f volume 0 (H : ℝ) at hi
  change reflectedForcing H.coe_nonneg mindFloor f hi R.start.val (R.finiteDriver H) =
    R.finitePath H at he
  have hh := (productReflection_coordinates mindFloor
    (forcingInput H.coe_nonneg f hi R.start.val (R.finiteDriver H)) τ j).2 hj
  change reflectedForcing H.coe_nonneg mindFloor f hi R.start.val (R.finiteDriver H) τ j =
    forcingInput H.coe_nonneg f hi R.start.val (R.finiteDriver H) τ j at hh
  rw [he] at hh
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..t, f s j) = (∫ s in (0 : ℝ)..t, f s) j at hc
  change R.finitePath H τ j = R.start.val j + (∫ s in (0 : ℝ)..t, f s) j +
    R.finiteDriver H τ j at hh
  rw [← hc] at hh
  rw [R.state_zero]
  have hp : R.state t = R.finitePath H τ := R.state_at H τ
  have hint : (∫ s in (0 : ℝ)..t,
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j) =
        ∫ s in (0 : ℝ)..t, f s j := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact congrArg (fun z ↦ assembledDrift R.data (R.input s) (R.pulse s) z j)
      (R.state_finite H s hs)
  have hw : R.driver t.toNNReal j = R.finiteDriver H τ j := by
    change R.driver t.toNNReal j = R.driver ⟨t, ht⟩ j
    exact congrArg (fun u : ℝ≥0 ↦ R.driver u j)
      (Subtype.ext (Real.coe_toNNReal t ht))
  rw [hp, hint, hw]
  exact hh

theorem increment (R : Evolution N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    R.state t j - R.state s j =
      (∫ u in s..t, assembledDrift R.data (R.input u) (R.pulse u) (R.state u) j) +
      (R.driver t.toNNReal j - R.driver s.toNNReal j) := by
  have ht := R.unreflected_equation j hj t (hs.trans hst)
  have h0 := R.unreflected_equation j hj s hs
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (R.drift_coordinate_integrable j le_rfl hs) (R.drift_coordinate_integrable j hs hst)
  linarith only [ht, h0, hi]

theorem trace_derivative (R : Evolution N n T Λ) (t : ℝ) (ht : 0 ≤ t)
    (i : Fin N) (l : Λ) :
    HasDerivWithinAt (fun s ↦ mindTrace (R.state s) i l)
      (R.data.rate l * (mindActivity (R.state t) i - mindTrace (R.state t) i l))
      (Ici 0) t := by
  let H : ℝ≥0 := ⟨t + 1, by positivity⟩
  have he : ∀ s ∈ Icc 0 (H : ℝ), mindTrace (R.state s) i l =
      mindTrace R.start.val i l + ∫ u in (0 : ℝ)..s,
        R.data.rate l * (mindActivity (R.state u) i - mindTrace (R.state u) i l) := by
    intro s hs
    have hh := R.unreflected_equation (.inr (.inr (.inr (i,l)))) rfl s hs.1
    change mindTrace (R.state s) i l = mindTrace (R.state 0) i l +
      (∫ u in (0 : ℝ)..s, R.data.rate l *
        (mindActivity (R.state u) i - mindTrace (R.state u) i l)) +
      mindTrace (R.driver s.toNNReal) i l at hh
    rw [R.state_zero, R.driver_trace, add_zero] at hh
    exact hh
  have hd := trace_integral_derivative
    (fun s ↦ mindActivity (R.state s) i) (fun s ↦ mindTrace (R.state s) i l)
    (by unfold mindActivity; fun_prop) (by unfold mindTrace; fun_prop) he t
    ⟨ht, by change t ≤ t + 1; linarith⟩
  apply hd.mono_of_mem_nhdsWithin
  exact Filter.inter_mem self_mem_nhdsWithin
    (Filter.mem_inf_of_left (Iic_mem_nhds (by change t < t + 1; linarith)))

def target (R : Evolution N n T Λ) (i : Fin N) (t : ℝ) : ℝ :=
  normalizedTarget R.data.activity.σ R.data.activity.g
    (assembledInputs R.data (R.input t) (R.pulse t) (R.state t)) i

theorem target_bounds (R : Evolution N n T Λ) (i : Fin N) (t : ℝ) :
    0 ≤ R.target i t ∧ R.target i t < 1 - R.data.activity.g :=
  assembledTarget_bounds _ _ _ _ i

end Evolution
end
end MindFormal.A617Settling
