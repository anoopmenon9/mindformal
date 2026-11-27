import MindFormal.Example.LearnedInstance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The complete one-content source family. Both writers, the linear
residue, the actual activity output and three independent noise rows remain. -/
def mind (γ ε : ℝ) : EquationInstance 1 1 Unit Unit (Fin 3) :=
  { learnedInstance ε with
    residue := fun r ↦ r ()
    delivery := fun u _ ↦ u ⟨0, by simp [learnedInstance, baseInstance]⟩
    gain := fun _ ↦ γ
    reads := { (learnedInstance ε).reads with
      output := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩ } }

theorem admission {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    InstanceAdmission (mind γ ε) := by
  let p : {i // i ∈ (learnedInstance ε).primary} := ⟨0, by
    simp [learnedInstance, baseInstance]⟩
  have hd : LipschitzWith 1 (fun u : ({i // i ∈ (learnedInstance ε).primary} → ℝ) ↦
      fun _ : Fin 1 ↦ u p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro b
    exact norm_le_pi_norm (x-y) p
  have hr : LipschitzWith 1 (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ u 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [dist_eq_norm, NNReal.coe_one, one_mul]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro b
      exact norm_le_pi_norm (x-y) 0
  have ho : LipschitzWith 1 (fun z : NativeReadState 1 Unit ↦ z.val.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist x.val.1 y.val.1 ≤ 1 * dist x.val y.val
    rw [one_mul]
    exact le_max_left _ _
  refine { learned_admission ε hε with
    regular := { learned_regular ε with
      residue := admitted_lipschitz_on_balls (LipschitzWith.eval ()) _
      reward := admitted_lipschitz_on_balls hr _
      reward_growth := ?_
      gain := admitted_lipschitz_on_balls (LipschitzWith.const _) _
      gain_bound := ⟨γ, hγ.le, fun _ _ ↦ by simp [mind, EquationInstance.drift, abs_of_pos hγ]⟩ }
    residue_growth := admitted_primitive_growth (LipschitzWith.eval ()) _
    delivery_lipschitz := admitted_lipschitz_on_balls hd _
    delivery_growth := admitted_primitive_growth hd _
    delivery_nonnegative := fun u hu _ ↦ hu p
    delivery_zero := rfl
    gain_positive := fun _ _ ↦ hγ
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    output_bounded_lipschitz := fun _ _ ↦ ⟨1, ho.lipschitzOnWith⟩
    output_lipschitz := ho.locallyLipschitz
    output_growth := ⟨1, by norm_num, fun z ↦ ?_⟩
    output_activity_monotone := fun _ _ _ h ↦ h
    output_value_monotone := fun _ _ ↦ Or.inl fun _ _ _ _ _ ↦ le_rfl }
  · refine ⟨1, by norm_num, fun u _ ↦ ?_⟩
    change ‖(fun _ : Fin 1 ↦ u 0)‖ ≤ 1 * (1 + ‖u‖)
    rw [one_mul]
    exact (pi_norm_const_le (u 0)).trans
      ((norm_le_pi_norm u 0).trans (by linarith [norm_nonneg u]))
  · change |z.val.1| ≤ 1 * (1 + ‖z.val‖)
    rw [one_mul, ← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (by linarith [norm_nonneg z.val])

def constantNoise (γ ε : ℝ) : ConstantInstanceNoise (mind γ ε) :=
  ⟨baseMatrix ε, fun _ ↦ rfl⟩

def start (negative : Bool) : PhysicalState 1 1 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => if negative then 1 else 0
    | .inr (.inl _) => 1/4
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/4,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

def input (negative : Bool) : ℝ := if negative then 1/2 else 3/4

end
end MindFormal.A630NativeMargins.Learning
