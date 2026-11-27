import MindFormal.Equations.CompanionFoundations.Query
import MindFormal.Example.CompanionFoundations.Corners
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open Set
attribute [local instance] Classical.decEq
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

section Query
variable {N : ℕ} {J : Type*} [Fintype T] [Fintype J]
local instance queryDecEq : DecidableEq (Fin N) := Classical.decEq _

/-- 04.1.1. At a held physical state and nonnegative input, examination
strictly increases the selected drive. The activity-field identity retains
the selected transformed numerator and the entire changed pool, with I's
cutoff. As in the source derivation the pool changes when the transform
changes; no unconditional strict target change below the cutoff is claimed. -/
theorem result_04_1_1 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (hu : 0 ≤ u) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    0 < raw I.drift u (Function.update q i 1) s i -
      raw I.drift u (Function.update q i 0) s i ∧
    (let J₀ := assembledInputs I.drift u (Function.update q i 0) s
     let J₁ := assembledInputs I.drift u (Function.update q i 1) s
     let b := J₁ i - J₀ i
     (∀ j, J₁ j = J₀ j + if j = i then b else 0) ∧
       pool I.activity.σ J₁ = pool I.activity.σ J₀ + b ∧
       ∀ j, assembledDrift I.drift u (Function.update q i 1) s (.inr (.inl j)) =
         I.activity.ν * (max ((J₀ j + if j = i then b else 0) /
           (pool I.activity.σ J₀ + b) - I.activity.g) 0 - mindActivity s j)) := by
  classical
  constructor
  · simp only [raw, rawInput, drive, Function.update_self, add_sub_add_right_eq_sub]
    exact sub_pos.mpr (hI.drive_attended (u i) (hu i) (mindValue s i))
  · simpa only [EquationInstance.drift] using attention_field I.drift u q s i
end Query

/-- 04.1.2. Exact receiver prediction leaves the binding writer. Its
nonzero condition is explicit, and an actual admitted coefficient instance
at a physical state supplies a nonzero zero-error write. -/
@[clause "04.1" 2]
theorem result_04_1_2 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    (drive d u q s i = prediction s i →
      assembledDrift d u q s (.inl (i,j)) = gain d u s * d.β * mindActivity s i *
        (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    (∃ (I : EquationInstance 1 1 Unit Unit Unit) (z : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState z ∧
      drive I.drift (fun _ ↦ 0) (fun _ ↦ 0) z 0 = prediction z 0 ∧
      assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 0) z (.inl (0,0)) ≠ 0) := by
  refine ⟨zero_receiver_error d u q s i j,
    cornerInstance, cornerState, corner_admission, corner_physical, corner_zero_error_write.1, ?_⟩
  rw [corner_zero_error_write.2]
  norm_num

/-- Shared held-state countercase: one admitted instance, identical full
physical state, identical drive and full activity field, different II and
III writers. These are comparisons of the actual coefficients, not noisy
trajectories constrained to stay at the comparison state. -/
theorem coefficient_source_counterexample :
    ∃ (I : EquationInstance 1 1 Unit Unit Unit) (s : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState s ∧
      (∀ i, drive I.drift (fun _ ↦ 1) (fun _ ↦ 0) s i =
        drive I.drift (fun _ ↦ 0) (fun _ ↦ 1) s i) ∧
      (∀ i, assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inl i)) =
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inl i))) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inl (0,0)) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inl (0,0)) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inr (.inl (0,0,())))) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inr (.inl (0,0,())))) := by
  refine ⟨cornerInstance,cornerState,corner_admission,corner_physical,?_,
    corner_writers.2.1,?_,?_⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using corner_writers.1
  · rw [corner_writers.2.2.1, corner_writers.2.2.2.1]
    norm_num
  · rw [corner_writers.2.2.2.2.1, corner_writers.2.2.2.2.2]
    norm_num

/-- 04.3.4. Equal activity and value records of the held comparison do
not determine either writing coefficient. The witness even has the same
full state and activity drift, with original nonzero C2 rows. -/
theorem result_04_3_4 :
    ∃ (I : EquationInstance 1 1 Unit Unit Unit) (s : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState s ∧
      (∀ i, drive I.drift (fun _ ↦ 1) (fun _ ↦ 0) s i =
        drive I.drift (fun _ ↦ 0) (fun _ ↦ 1) s i) ∧
      (∀ i, assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inl i)) =
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inl i))) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inl (0,0)) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inl (0,0)) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inr (.inl (0,0,())))) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inr (.inl (0,0,())))) :=
  coefficient_source_counterexample

/-- 04.10.2. Activity does not screen off the source of a write. This
admitted reception/examination coefficient pair has the identical physical
state and complete activity drift but different primary delivery, hence
different surprise gain and both writing channels. No path is held. -/
@[clause "04.10" 2]
theorem result_04_10_2 :
    ∃ (I : EquationInstance 1 1 Unit Unit Unit) (s : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState s ∧
      (∀ i, drive I.drift (fun _ ↦ 1) (fun _ ↦ 0) s i =
        drive I.drift (fun _ ↦ 0) (fun _ ↦ 1) s i) ∧
      (∀ i, assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inl i)) =
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inl i))) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inl (0,0)) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inl (0,0)) ∧
      assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s (.inr (.inr (.inl (0,0,())))) ≠
        assembledDrift I.drift (fun _ ↦ 0) (fun _ ↦ 1) s (.inr (.inr (.inl (0,0,())))) :=
  coefficient_source_counterexample

/-- 02.7.6. At zero values III still reads positive primary delivery through
own presence and the common response. The admitted witness has every value
zero and an outward positive writer, excluding any compulsory common root
or default-directed fade. Innovations are retained by its admission. -/
@[clause "02.7" 6]
theorem result_02_7_6 :
    ∃ (I : EquationInstance 1 1 Unit Unit Unit) (s : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState s ∧
      (∀ i b a, mindValue s i b a = 0) ∧
      0 < assembledDrift I.drift (fun _ ↦ 1) (fun _ ↦ 0) s
        (.inr (.inr (.inl (0,0,())))) := by
  refine ⟨cornerInstance,cornerState,corner_admission,corner_physical,?_,?_⟩
  · intros
    rfl
  · rw [corner_writers.2.2.2.2.1]
    norm_num
end
end MindFormal.CompanionFoundations
