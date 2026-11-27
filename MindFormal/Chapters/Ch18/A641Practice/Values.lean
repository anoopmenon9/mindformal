import MindFormal.Run.A641Practice.Values
import MindFormal.Run.A641Practice.BankComparison
import MindFormal.Run.A641Practice.SaturationAdmission
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- AS4.9: separate equal gain/cost elements have zero declared opponent
payoff. The strict attained drive/route straddle, rather than that scalar
payoff, decides support in the complete matched pool. -/
@[clause "23.8" 14]
theorem result_23_8_14_L646 (I : EquationInstance N 2 T Λ J) (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) 2 T Λ) (i : Fin N)
    {z V : ℝ} (hz : 0 < z) (hz1 : z < 1-I.activity.g)
    (hu : 0 ≤ u i) (hq : q i ∈ ({0,1} : Set ℝ))
    (r : RequiredRaw I.transform I.activity.g z (rivalPool I.drift u q s i))
    (hneutral : I.drive (u i) (q i) 0 < r.raw-valueRoute I.drift s i)
    (hvalued : r.raw-valueRoute I.drift s i ≤ I.drive (u i) (q i) (fun _ _ ↦ V)) :
    (∀ a : T, (fun (_ : Fin 2) (_ : T) ↦ V) 0 a-
      (fun (_ : Fin 2) (_ : T) ↦ V) 1 a = 0) ∧
    I.drive (u i) (q i) 0 ≤ I.drive (u i) (q i) (fun _ _ ↦ V) ∧
    valueTarget I.drift u q s i 0 < z ∧
    z ≤ valueTarget I.drift u q s i (fun _ _ ↦ V) ∧
    (∀ v, I.drive 0 0 v=0) := by
  refine ⟨fun _ ↦ sub_self V,
    A.drive_magnitude_monotone _ hu _ hq _ _ (fun _ _ ↦ by simp), ?_, ?_, A.drive_zero⟩
  · exact lt_of_not_ge (fun h ↦ not_le_of_gt hneutral
      ((value_target_requirement I.drift u q s i hz hz1 r 0).mp h))
  · exact (value_target_requirement I.drift u q s i hz hz1 r (fun _ _ ↦ V)).mpr hvalued

variable {C : Type*} {n : ℕ} [Fintype C]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The explicitly matched family computes the increase of the attained
value-minus-neutral drive gap. Every later target/deadline use keeps the
whole-pool inverse and the complete continuation conditions of AS4.9. -/
@[clause "23.8" 29]
theorem result_23_8_29_L646 (d : MindDriftData C n T Λ) (B : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → (Fin n → T → ℝ) → ℝ) (a a' : ℝ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (v : Fin n → T → ℝ)
    (hf0 : f (u i) (q i) 0=0) (hf : 0 < f (u i) (q i) v) (haa : a < a') :
    ((valueRoute d s i+responsiveDrive B f a (u i) (q i) v)-
      (valueRoute d s i+responsiveDrive B f a (u i) (q i) 0)) <
    ((valueRoute d s i+responsiveDrive B f a' (u i) (q i) v)-
      (valueRoute d s i+responsiveDrive B f a' (u i) (q i) 0)) := by
  have h := full_responsive_gap d B f a a' u q s i v hf0
  have hp := mul_pos (sub_pos.mpr haa) hf
  linarith

/-- The flat part of a concrete saturated magnitude drive removes the
input and target increment at the full matched background. -/
@[clause "23.8" 31]
theorem result_23_8_31_L646 (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N)
    (v : Fin n → T → ℝ) (h : 1 ≤ u i+q i) :
    InstanceAdmission (saturationInstance I) ∧
    (saturationInstance I).drive (u i) (q i) v-(saturationInstance I).drive (u i) (q i) 0=0 ∧
    valueTarget (saturationInstance I).drift u q s i v=
      valueTarget (saturationInstance I).drift u q s i 0 := by
  have he : (saturationInstance I).drive (u i) (q i) v=
      (saturationInstance I).drive (u i) (q i) 0 := by
    change saturatedDrive (u i) (q i) v=saturatedDrive (u i) (q i) 0
    rw [saturated_drive_flat h v,saturated_drive_flat h 0]
  exact ⟨saturation_admission I A,sub_eq_zero.mpr he,
    value_gap_saturates (saturationInstance I).drift u q s i v 0 he⟩

end
end MindFormal.A641Practice
