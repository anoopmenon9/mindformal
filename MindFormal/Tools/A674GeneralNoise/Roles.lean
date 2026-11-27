import MindFormal.Tools.CarrierReads

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- External finite reads. Recognition tests the cue and a meaning carrier
in the same member at the same time; the label asserts no semantic acquisition. -/
inductive Role | cue | meaning | recognized
  deriving DecidableEq

def carriers {C : Type*} (role : Role) (cue : C) (meaning : Finset C) : Finset C :=
  match role with | .cue => {cue} | _ => meaning

def guard {C : Type*} (role : Role) (cue : C) (m : C → ℝ) (i : C) : ℝ :=
  match role with | .cue => m cue | .meaning => m i | .recognized => min (m cue) (m i)

def margin {C : Type*} (role : Role) (cue : C) (meaning : Finset C)
    (m : C → ℝ) : WithBot ℝ :=
  carrierMargin (carriers role cue meaning) (guard role cue m)

theorem signs {C : Type*} (cue : C) (meaning : Finset C) (m : C → ℝ) :
    ((0 : WithBot ℝ) ≤ margin .cue cue meaning m ↔ 0 ≤ m cue) ∧
    ((0 : WithBot ℝ) ≤ margin .meaning cue meaning m ↔ ∃ i ∈ meaning, 0 ≤ m i) ∧
    ((0 : WithBot ℝ) ≤ margin .recognized cue meaning m ↔
      0 ≤ m cue ∧ ∃ i ∈ meaning, 0 ≤ m i) := by
  classical
  simp only [margin, carrierMargin_nonneg, carriers, guard, Finset.mem_singleton,
    exists_eq_left, le_min_iff]
  tauto

theorem empty_meaning {C : Type*} (cue : C) (m : C → ℝ) :
    margin .meaning cue ∅ m = ⊥ ∧ margin .recognized cue ∅ m = ⊥ :=
  ⟨carrierMargin_empty _, carrierMargin_empty _⟩

theorem guard_mono {C : Type*} (role : Role) (cue i : C) {m m' : C → ℝ}
    (h : ∀ j, m j ≤ m' j) : guard role cue m i ≤ guard role cue m' i := by
  cases role
  · exact h cue
  · exact h i
  · exact min_le_min (h cue) (h i)

theorem margin_mono {C : Type*} (role : Role) (cue : C) (meaning : Finset C)
    {m m' : C → ℝ} (h : ∀ j, m j ≤ m' j) :
    margin role cue meaning m ≤ margin role cue meaning m' := by
  apply Finset.sup_mono_fun
  intro i _
  exact WithBot.coe_le_coe.mpr (guard_mono role cue i h)

theorem guard_continuous {C X : Type*} [TopologicalSpace X]
    (role : Role) (cue i : C) {m : X → C → ℝ} (h : ∀ j, Continuous fun x ↦ m x j) :
    Continuous fun x ↦ guard role cue (m x) i := by
  cases role
  · exact h cue
  · exact h i
  · exact (h cue).min (h i)

theorem guard_measurable {C X : Type*} [MeasurableSpace X]
    (role : Role) (cue i : C) {m : X → C → ℝ} (h : ∀ j, Measurable fun x ↦ m x j) :
    Measurable fun x ↦ guard role cue (m x) i := by
  cases role
  · exact h cue
  · exact h i
  · exact (h cue).min (h i)

end
end MindFormal.A674GeneralNoise
