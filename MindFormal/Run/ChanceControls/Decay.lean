import MindFormal.Run.ChanceControls.Settling
import MindFormal.Tools.ChanceControls.Equilibrium
set_option linter.style.header false

/-! Explicit finite decay estimates for carried activities. These are
restrictions of the original reflected run, with its driver increments. -/
namespace MindFormal.ChanceControls
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem decay_two_hundred (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hν : R.data.activity.ν = 1) {a t b : ℝ} (ha : 0 ≤ a) (hat : a + 200 ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 10 ^ 20)
    (initial : mindActivity (R.state a) i ≤ 1)
    (target : ∀ s ∈ Ioc a t, R.target i s ≤ 1 / 10 ^ 12)
    (innovation : ∀ s ∈ Icc a t,
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    mindActivity (R.state t) i ≤ 1/10^10 := by
  have hst : a ≤ t := by linarith
  have hu := (R.activity_from_bounds i ha hst (lo := 0) (hi := 1/10 ^ 12)
    (by norm_num) (by norm_num) (by norm_num) hb
    (fun s hs ↦ ⟨(R.target_bounds i s).1, target s hs⟩) innovation).2
  rw [hν] at hu
  have he : Real.exp (-(t-a)) ≤ Real.exp (-200 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have he0 := (Real.exp_pos (-(t-a))).le
  have hp := mul_le_mul_of_nonneg_right initial he0
  dsimp only [referenceActivity] at hu
  norm_num only [one_mul, neg_one_mul] at hu
  nlinarith [Arithmetic.exp_two_hundred]

theorem decay_nine (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hν : R.data.activity.ν = 1) {a t b : ℝ} (ha : 0 ≤ a) (hat : a + 9 ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 10 ^ 20)
    (initial : mindActivity (R.state a) i ≤ 1)
    (target : ∀ s ∈ Ioc a t, R.target i s ≤ 1 / 10 ^ 12)
    (innovation : ∀ s ∈ Icc a t,
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    mindActivity (R.state t) i < 3/100 := by
  have hu := (R.activity_from_bounds i ha (by linarith : a ≤ t)
    (lo := 0) (hi := 1/10 ^ 12) (by norm_num) (by norm_num) (by norm_num) hb
    (fun s hs ↦ ⟨(R.target_bounds i s).1, target s hs⟩) innovation).2
  rw [hν] at hu
  have he : Real.exp (-(t-a)) ≤ Real.exp (-9 : ℝ) := Real.exp_le_exp.mpr (by linarith)
  have hp := mul_le_mul_of_nonneg_right initial (Real.exp_pos (-(t-a))).le
  dsimp only [referenceActivity] at hu
  norm_num only [one_mul, neg_one_mul] at hu
  nlinarith [Arithmetic.exp_nine, (Real.exp_pos (-(t-a))).le]

end
end MindFormal.ChanceControls
