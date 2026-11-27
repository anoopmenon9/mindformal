import MindFormal.Run.A641Practice.Values
import MindFormal.Run.StateAdapter
import MindFormal.Equations.RationalMind

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {n : ℕ} {T : Type*} [Fintype T]

theorem bank_magnitude_nonnegative (v : Fin n → T → ℝ) : 0 ≤ bankMagnitude v :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))

theorem saturated_drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (v : Fin n → T → ℝ) :
    0 ≤ saturatedDrive u q v ∧ saturatedDrive u q v ≤ 2*(u+q) := by
  have hh : 0 ≤ min 1 (u+q+bankMagnitude v) := le_min zero_le_one (by linarith [bank_magnitude_nonnegative v])
  have h₁ := mul_nonneg (by linarith : 0 ≤ u+q) (by linarith : 0 ≤ 1+min 1 (u+q+bankMagnitude v))
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left 1 (u+q+bankMagnitude v)) (show 0 ≤ u+q by linarith)
  dsimp only [saturatedDrive]
  constructor <;> nlinarith only [h₁,h₂]

theorem saturated_drive_localLipschitz : LocallyLipschitz
    (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ saturatedDrive z.1 z.2.1 z.2.2) := by
  have hm : LocallyLipschitz (bankMagnitude (n:=n) (T:=T)) := by
    apply localLipschitz_vsum
    intro b
    apply localLipschitz_vsum
    intro a
    have hev : LipschitzWith (1*1) (fun v : Fin n → T → ℝ ↦ v b a) :=
      (LipschitzWith.eval a).comp (LipschitzWith.eval b)
    have habs : LipschitzWith 1 (fun x : ℝ ↦ |x|) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_abs_sub_abs_le_abs_sub x y
    exact habs.locallyLipschitz.comp hev.locallyLipschitz
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ z.1) := LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ z.2.2) :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  exact localLipschitz_real_mul (hu.add hq)
    ((LocallyLipschitz.const 1).add (((hu.add hq).add (hm.comp hv)).const_min 1))

variable {N : ℕ} {Λ J : Type*} [Fintype Λ] [Fintype J]

def saturationInstance (I : EquationInstance N n T Λ J) : EquationInstance N n T Λ J :=
  {I with drive := saturatedDrive}

/-- Replace just the drive by the concrete saturated function, proving
all its C1 and orientation requirements. Every other primitive, loading,
writer, clock and return interface is inherited literally. -/
theorem saturation_admission (I : EquationInstance N n T Λ J) (A : InstanceAdmission I) :
    InstanceAdmission (saturationInstance I) := by
  classical
  have hreg q : LipschitzOnBalls
      (fun z : ℝ × (Fin n → T → ℝ) ↦ saturatedDrive z.1 q z.2) {z | 0 ≤ z.1} := by
    apply lipschitzOnBalls_of_locallyLipschitz
    exact saturated_drive_localLipschitz.comp
      (LipschitzWith.prod_fst.prodMk ((LipschitzWith.const q).prodMk LipschitzWith.prod_snd)).locallyLipschitz
  have hgrowth : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v : Fin n → T → ℝ,
      |saturatedDrive u q v| ≤ K*(1+u+‖v‖) := by
    refine ⟨2,by norm_num,?_⟩
    intro u hu q hq v
    have hq₀ : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    have hq₁ : q ≤ 1 := by rcases hq with rfl|hq <;> simp_all
    have hh := saturated_drive_bounds hu hq₀ v
    rw [abs_of_nonneg hh.1]
    nlinarith [norm_nonneg v]
  refine {A with
    regular := {A.regular with drive := fun q _ ↦ hreg q, drive_growth := hgrowth}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz saturated_drive_localLipschitz _
    drive_nonnegative := ?_
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := ?_}
  · intro u hu q hq v
    apply (saturated_drive_bounds hu _ v).1
    rcases hq with rfl|hq <;> simp_all
  · intro q hq v u hu w hw huw
    change 0 ≤ u at hu
    change 0 ≤ w at hw
    have hq₀ : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    change saturatedDrive u q v ≤ saturatedDrive w q v
    unfold saturatedDrive
    apply mul_le_mul
    · linarith
    · apply add_le_add le_rfl (min_le_min le_rfl (by linarith))
    · have := bank_magnitude_nonnegative v
      exact add_nonneg zero_le_one (le_min zero_le_one (by linarith))
    · linarith
  · intro u hu v
    have hv := bank_magnitude_nonnegative v
    have hm : min 1 (u+bankMagnitude v) ≤ min 1 (u+1+bankMagnitude v) :=
      min_le_min le_rfl (by linarith)
    have hp : 0 ≤ min 1 (u+1+bankMagnitude v) := le_min zero_le_one (by linarith)
    have hprod := mul_nonneg hu (sub_nonneg.mpr hm)
    change saturatedDrive u 0 v < saturatedDrive u 1 v
    simp only [saturatedDrive,add_zero]
    nlinarith only [hp,hprod]
  · intro u hu q hq v w hvw
    have hq₀ : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    have hm : bankMagnitude v ≤ bankMagnitude w :=
      Finset.sum_le_sum (fun b _ ↦ Finset.sum_le_sum (fun a _ ↦ hvw b a))
    change saturatedDrive u q v ≤ saturatedDrive u q w
    unfold saturatedDrive
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_min le_rfl (by linarith)))
      (by linarith)
  · intro u hu q hq v b t
    have hq₀ : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    refine ⟨2*(u+q),fun r ↦ ?_⟩
    have hh := saturated_drive_bounds hu hq₀ (Function.update v b (Function.update (v b) t r))
    exact (abs_of_nonneg hh.1).le.trans hh.2
  · intro v
    change saturatedDrive 0 0 v=0
    simp only [saturatedDrive,zero_add,zero_mul]

end
end MindFormal.A641Practice
