import MindFormal.Equations.BoxCoefficients
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Tools.ForcedCorridor
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP7--RP9: retain only the activity part of a full vector. This
operation is used exclusively for the deterministic frozen comparison. -/
def activityPart (s : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun j ↦ if mindFloor j then s j else 0

/-- 02.20 paragraph 4: omitting the writers and D4 in the reference costs
at most the norm of the COMPLETE drift vector. Finite indices and an arbitrary
vector suffice; no writer is deleted from the actual constant-noise path. -/
theorem activityPart_omission (s : MindState (Fin N) n T Λ) :
    ‖s-activityPart s‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro j
  simp only [Pi.sub_apply, activityPart]
  split_ifs
  · simp only [sub_self, norm_zero]
    exact norm_nonneg s
  · simpa only [sub_zero] using norm_le_pi_norm s j

/-- 02.20: the frozen reference integrates I, with its full self-including
pool and fixed non-activity coordinates, while actual writers are retained. -/
def frozenForcing (d : MindDriftData (Fin N) n T Λ) {H : ℝ} (hH : 0 ≤ H)
    (u q : ℝ → Fin N → ℝ) (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (t : ℝ) : MindState (Fin N) n T Λ :=
  activityPart (assembledDrift d (u t) (q t) (y.IccExtend hH t))

/-- 02.20 RP7--RP10: the stated DETERMINISTIC comparison, with physical
start/path, measurable nonnegative input, measurable binary prescribed focus,
integrable frozen forcing and its verified reflected integral equation. This
contains no actual noisy path, probability event, box closure or corridor.
A closed-form comparison must verify this reference equation. Constant noise
applies to the actual run compared with it; reference innovations are zero. -/
structure FrozenReference (d : MindDriftData (Fin N) n T Λ) (H : ℝ≥0) where
  start : PhysicalState N n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  input_measurable : Measurable input
  mode_measurable : Measurable mode
  input_nonnegative : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ input t
  mode_binary : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, mode t i ∈ ({0,1} : Set ℝ)
  path : C(HorizonTime H, MindState (Fin N) n T Λ)
  physical : ∀ t, PhysicalMindState (path t)
  integrable : IntervalIntegrable (frozenForcing d H.coe_nonneg input mode path) volume 0 H
  equation : reflectedForcing H.coe_nonneg mindFloor _ integrable start.val 0 = path

/-- 02.20 RP7--RP9: the verified deterministic frozen equation preserves
its supplied physical initial value. This follows from reflection and zero
integral/driver at zero, not an extra initial identity hypothesis. -/
theorem frozenReference_initial {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) : R.path ⟨0, le_rfl, H.coe_nonneg⟩ = R.start.val := by
  let F := forcingInput H.coe_nonneg _ R.integrable R.start.val 0
  have hF : F ⟨0, le_rfl, H.coe_nonneg⟩ = R.start.val := by
    change R.start.val+
      (∫ s in (0 : ℝ)..0, frozenForcing d H.coe_nonneg R.input R.mode R.path s)+0 = _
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

/-- 02.20 RP8--RP9: any finite binary array has maximum norm <=1. This
supplies the actual native-focus coefficient domain without matching modes. -/
theorem binary_array_norm {I : Type*} [Fintype I] (q : I → ℝ)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) : ‖q‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rcases (show q i = 0 ∨ q i = 1 by simpa using hq i) with h | h <;> simp [h]

/-- 02.20 RP9, constant-amplitude forcing: the norm discrepancy between
two measurable finite-vector inputs with norms bounded by U,V on H>=0 is
integrable. The bound is on primitive inputs, not on a solved state corridor. -/
theorem bounded_input_difference_integrable {I : Type*} [Fintype I]
    {H U V : ℝ} (hH : 0 ≤ H) (u v : ℝ → I → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (hub : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ U) (hvb : ∀ t ∈ Icc 0 H, ‖v t‖ ≤ V) :
    IntervalIntegrable (fun t ↦ ‖u t-v t‖) volume 0 H := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
  apply Integrable.of_bound (hu.sub hv).norm.aestronglyMeasurable.restrict (U+V)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Pi.sub_apply, norm_norm] using
    (norm_sub_le (u t) (v t)).trans (add_le_add (hub t ht) (hvb t ht))

end
end MindFormal
