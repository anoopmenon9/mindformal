import MindFormal.Tools.GroupsWorld.PathCode
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
set_option linter.style.header false

/-! Finite and infinite exit cuts of actual continuous paths. Infinite
duration retains the continuing path and creates no state at infinity. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Set
open scoped NNReal Topology

def clockStop (exit : WithTop ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if exit = ⊤ then t else min t (exit.untopD 0)

@[simp] theorem clockStop_top (t : ℝ≥0) : clockStop ⊤ t = t := by simp [clockStop]
@[simp] theorem clockStop_coe (e t : ℝ≥0) : clockStop e t = min t e := by
  simp only [clockStop, WithTop.coe_ne_top, ite_false, WithTop.untopD_coe]

theorem continuous_clockStop (exit : WithTop ℝ≥0) : Continuous (clockStop exit) := by
  cases exit using WithTop.recTopCoe with
  | top =>
    change Continuous fun t ↦ clockStop ⊤ t
    simp_rw [clockStop_top]
    exact continuous_id
  | coe e =>
    change Continuous fun t ↦ clockStop e t
    simp_rw [clockStop_coe]
    exact continuous_id.min continuous_const

theorem measurable_clockStop : Measurable fun p : WithTop ℝ≥0 × ℝ≥0 ↦ clockStop p.1 p.2 :=
  measurable_snd.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_snd.min (measurable_fst.untopD 0))

def offerTime (entry : ℝ≥0) (exit : WithTop ℝ≥0) (w : ℝ≥0) : ℝ≥0 :=
  clockStop exit (entry + w)

theorem measurable_offerTime : Measurable fun p : (ℝ≥0 × WithTop ℝ≥0) × ℝ≥0 ↦
    offerTime p.1.1 p.1.2 p.2 :=
  measurable_clockStop.comp (measurable_fst.snd.prodMk (measurable_fst.fst.add measurable_snd))

def offerDuration (entry : ℝ≥0) (exit : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  if exit = ⊤ then ⊤ else ((exit.untopD 0 - entry : ℝ≥0) : WithTop ℝ≥0)

theorem measurable_offerDuration : Measurable fun p : ℝ≥0 × WithTop ℝ≥0 ↦
    offerDuration p.1 p.2 :=
  measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (WithTop.measurable_coe.comp ((measurable_snd.untopD 0).sub measurable_fst))

@[simp] theorem offerDuration_top (a : ℝ≥0) : offerDuration a ⊤ = ⊤ := by
  simp only [offerDuration, ite_true]
@[simp] theorem offerDuration_coe (a e : ℝ≥0) : offerDuration a e = (e - a : ℝ≥0) := by
  simp only [offerDuration, WithTop.coe_ne_top, ite_false, WithTop.untopD_coe]

theorem offerDuration_infinite_iff (a : ℝ≥0) (e : WithTop ℝ≥0) :
    offerDuration a e = ⊤ ↔ e = ⊤ := by
  cases e using WithTop.recTopCoe with
  | top => simp only [offerDuration_top]
  | coe e =>
    rw [offerDuration_coe]
    exact iff_of_false WithTop.coe_ne_top WithTop.coe_ne_top

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

def offerPath (entry : ℝ≥0) (exit : WithTop ℝ≥0) (X : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun w ↦ X (offerTime entry exit w),
    X.continuous.comp ((continuous_clockStop exit).comp (continuous_const.add continuous_id))⟩

theorem measurable_offerPath : Measurable fun p :
    (ℝ≥0 × WithTop ℝ≥0) × C(ℝ≥0, E) ↦ offerPath p.1.1 p.1.2 p.2 := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact measurable_path_eval.comp
    ((measurable_offerTime.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)

def offerIncrement (entry : ℝ≥0) (exit : WithTop ℝ≥0)
    (L : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun w ↦ L (offerTime entry exit w) - L entry,
    (offerPath entry exit L).continuous.sub continuous_const⟩

theorem measurable_offerIncrement : Measurable fun p :
    (ℝ≥0 × WithTop ℝ≥0) × C(ℝ≥0, E) ↦ offerIncrement p.1.1 p.1.2 p.2 := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact ((ContinuousMap.measurable_eval w).comp measurable_offerPath).sub
    (measurable_path_eval.comp (measurable_fst.fst.prodMk measurable_snd))

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem offerPath_at (a e w : ℝ≥0) (X : C(ℝ≥0, E)) (hw : a + w ≤ e) :
    offerPath a e X w = X (a + w) := by
  change X (clockStop e (a + w)) = _
  rw [clockStop_coe, min_eq_left hw]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem offerPath_nonterminating (a w : ℝ≥0) (X : C(ℝ≥0, E)) :
    offerPath a ⊤ X w = X (a + w) := by simp [offerPath, offerTime]

end
end MindFormal.GroupsWorld
