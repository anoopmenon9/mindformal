import MindFormal.Run.FrozenReference
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20: the continuing reference integrates the COMPLETE I--III/D4 drift;
all writers and traces evolve, with no reference innovations. -/
def learningForcing (d : MindDriftData (Fin N) n T Λ) {H : ℝ} (hH : 0 ≤ H)
    (u q : ℝ → Fin N → ℝ) (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (t : ℝ) : MindState (Fin N) n T Λ :=
  assembledDrift d (u t) (q t) (y.IccExtend hH t)

/-- 02.20 RP7--RP10: the stated DETERMINISTIC comparison, with physical
start/path, measurable nonnegative input, measurable binary prescribed focus,
integrable complete forcing and its verified reflected integral equation. This
contains no actual noisy path, probability event, box closure or corridor.
A closed-form comparison must verify this reference equation. Constant noise
applies to the actual run compared with it; reference innovations are zero. -/
structure LearningReference (d : MindDriftData (Fin N) n T Λ) (H : ℝ≥0) where
  start : PhysicalState N n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  input_measurable : Measurable input
  mode_measurable : Measurable mode
  input_nonnegative : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ input t
  mode_binary : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, mode t i ∈ ({0,1} : Set ℝ)
  path : C(HorizonTime H, MindState (Fin N) n T Λ)
  physical : ∀ t, PhysicalMindState (path t)
  integrable : IntervalIntegrable (learningForcing d H.coe_nonneg input mode path) volume 0 H
  equation : reflectedForcing H.coe_nonneg mindFloor _ integrable start.val 0 = path

/-- 02.20 RP7--RP9: the verified deterministic complete equation preserves
its supplied physical initial value. This follows from reflection and zero
integral/driver at zero, not an extra initial identity hypothesis. -/
theorem learningReference_initial {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : R.path ⟨0, le_rfl, H.coe_nonneg⟩ = R.start.val := by
  let F := forcingInput H.coe_nonneg _ R.integrable R.start.val 0
  have hF : F ⟨0, le_rfl, H.coe_nonneg⟩ = R.start.val := by
    change R.start.val+
      (∫ s in (0 : ℝ)..0, learningForcing d H.coe_nonneg R.input R.mode R.path s)+0 = _
    simp
  have hp : ∀ j, mindFloor j = true → 0 ≤ F ⟨0, le_rfl, H.coe_nonneg⟩ j := by
    intro j hj
    rw [hF]
    rcases j with ij | (i | (iba | il))
    · simp [mindFloor] at hj
    · exact R.start.property.1 i
    · simp [mindFloor] at hj
    · simp [mindFloor] at hj
  have he := productReflection_initial H.coe_nonneg mindFloor F hp
  change reflectedForcing H.coe_nonneg mindFloor _ R.integrable R.start.val 0 _ = _ at he
  rw [R.equation, hF] at he
  exact he

/-- 02.20, 04.24, 05.26: physical continuing reference at real times. -/
def LearningReference.realPath {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (t : ℝ) : PhysicalState N n T Λ :=
  ⟨R.path.IccExtend H.coe_nonneg t, R.physical _⟩

end
end MindFormal
