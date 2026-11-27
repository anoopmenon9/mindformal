import MindFormal.Example.A617Judgment.EpisodeAcquisitionParameters
import MindFormal.Tools.A617Judgment.EpisodeBound
set_option linter.style.header false

/-! All N+2N^2 computed Poisson correctors are paid once. A common
finite tolerance bounds the three occupation groups without dropping a
self, reverse or zero-frequency coordinate. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes
open scoped BigOperators
variable {N : ℕ} (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ) (U : ℝ)

def poissonBound : ℝ := ‖fun j : Forcing (Fin N) ↦
  Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν P.rate
    (amplitude P U) (forcing j)) (amplitude P U)‖

theorem corrector_bound (j : Forcing (Fin N)) :
    Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν P.rate
      (amplitude P U) (forcing j)) (amplitude P U) ≤ poissonBound P Q d U :=
  (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,poissonBound] using
      norm_le_pi_norm (fun j : Forcing (Fin N) ↦
        Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν P.rate
          (amplitude P U) (forcing j)) (amplitude P U)) j)

theorem occupationSample_bound {J : Type*} [Fintype J] (sample : J → Forcing (Fin N))
    (hA : 0 ≤ amplitude P U) {Z : ℝ} (hZ : 0 ≤ Z) :
    ‖fun j ↦ occupationSize P Q d U (fun _ ↦ Z) (sample j)‖ ≤ 2*poissonBound P Q d U+Z := by
  apply (pi_norm_le_iff_of_nonneg (by dsimp [poissonBound]; positivity)).mpr
  intro j
  have hlo := Quadratic.bound_nonneg
    (Quadratic.normalizedSolution Q d P.activity.ν P.rate (amplitude P U) (forcing (sample j))) hA
  have hhi := corrector_bound P Q d U (sample j)
  simp only [Real.norm_eq_abs,occupationSize]
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem occupation_groups_bound (hA : 0 ≤ amplitude P U) {Z : ℝ} (hZ : 0 ≤ Z) :
    occupationX P Q d U (fun _ ↦ Z) ≤ 2*poissonBound P Q d U+Z ∧
    occupationRX P Q d U (fun _ ↦ Z) ≤ 2*poissonBound P Q d U+Z ∧
    occupationRS P Q d U (fun _ ↦ Z) ≤ 2*poissonBound P Q d U+Z :=
  ⟨occupationSample_bound P Q d U Sum.inl hA hZ,
    occupationSample_bound P Q d U (fun ji ↦ .inr (.inl ji)) hA hZ,
    occupationSample_bound P Q d U (fun ji ↦ .inr (.inr ji)) hA hZ⟩

theorem full_occupation_bound (hA : 0 ≤ amplitude P U) (hU : 0 ≤ U)
    {Z : ℝ} (hZ : 0 ≤ Z) :
    forceOccupation P Q d U (fun _ ↦ Z)+
      2*matrixOccupation P Q d U (fun _ ↦ Z)*learnedCeiling P Q d U ≤
    ((1-P.β)*U+P.β+2*((N : ℝ)*(1-P.β)+P.β)*learnedCeiling P Q d U)*
      (2*poissonBound P Q d U+Z) := by
  obtain ⟨hX,hRX,hRS⟩ := occupation_groups_bound P Q d U hA hZ
  have hζ := sub_nonneg.mpr P.β_lt_one.le
  have hβ := P.β_pos.le
  have hF : forceOccupation P Q d U (fun _ ↦ Z) ≤
      ((1-P.β)*U+P.β)*(2*poissonBound P Q d U+Z) := by
    unfold forceOccupation
    calc
      _ ≤ (1-P.β)*U*(2*poissonBound P Q d U+Z)+
          P.β*(2*poissonBound P Q d U+Z) :=
        add_le_add (mul_le_mul_of_nonneg_left hRS (mul_nonneg hζ hU))
          (mul_le_mul_of_nonneg_left hRX hβ)
      _ = _ := by ring
  have hM : matrixOccupation P Q d U (fun _ ↦ Z) ≤
      ((N : ℝ)*(1-P.β)+P.β)*(2*poissonBound P Q d U+Z) := by
    unfold matrixOccupation
    calc
      _ ≤ (N : ℝ)*(1-P.β)*(2*poissonBound P Q d U+Z)+
          P.β*(2*poissonBound P Q d U+Z) :=
        add_le_add (mul_le_mul_of_nonneg_left hRX (by positivity))
          (mul_le_mul_of_nonneg_left hX hβ)
      _ = _ := by ring
  have hh := add_le_add hF (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ learnedCeiling P Q d U from norm_nonneg _))
  exact hh.trans_eq (by ring)

end
end MindFormal.A617Judgment.EpisodeFamily
