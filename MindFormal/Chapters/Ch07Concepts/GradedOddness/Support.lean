import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Equations.SupportRead
import MindFormal.Run.SupportHistory
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.Concepts.GradedOddness
noncomputable section
open Set
open scoped BigOperators NNReal

/-- IL1.6 on two complete support vectors. The positive-branch hypotheses
are precisely the source's unclipped comparison, not fixed-bank assumptions. -/
theorem signed_support {C : Type*} [Fintype C] (σ g : ℝ)
    (J0 J1 : C → ℝ) (c : C)
    (hP0 : 0 < pool σ J0) (hP1 : 0 < pool σ J1)
    (h0 : g ≤ J0 c / pool σ J0) (h1 : g ≤ J1 c / pool σ J1) :
    normalizedTarget σ g J1 c-normalizedTarget σ g J0 c =
      (pool σ J0*(J1 c-J0 c)-J0 c*(pool σ J1-pool σ J0)) /
        (pool σ J0*pool σ J1) ∧
    (normalizedTarget σ g J0 c < normalizedTarget σ g J1 c ↔
      0 < pool σ J0*(J1 c-J0 c)-J0 c*(pool σ J1-pool σ J0)) := by
  have he := SupportRead.share_change (J0 c) (pool σ J0)
    (J1 c-J0 c) (pool σ J1-pool σ J0) hP0.ne'
    (by simpa only [add_sub_cancel] using hP1.ne')
  simp only [add_sub_cancel] at he
  have ht : normalizedTarget σ g J1 c-normalizedTarget σ g J0 c =
      J1 c/pool σ J1-J0 c/pool σ J0 := by
    rw [normalizedTarget,normalizedTarget,max_eq_left (sub_nonneg.mpr h1),
      max_eq_left (sub_nonneg.mpr h0)]
    ring
  refine ⟨ht.trans he,?_⟩
  rw [← sub_pos,ht]
  exact (share_change_sign hP0 hP1).1

/-- Same signed condition at the actual two own-noise states. Every
coordinate of both inputs, focus modes, writers and value banks enters J. -/
theorem own_signed_support {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω0 ω1 : Ω) (t0 t1 : ℝ) (c : Fin N)
    (h0 : E.mind.activity.g ≤ (E.supportHistory ω0).J t0 c /
      pool E.mind.activity.σ ((E.supportHistory ω0).J t0))
    (h1 : E.mind.activity.g ≤ (E.supportHistory ω1).J t1 c /
      pool E.mind.activity.σ ((E.supportHistory ω1).J t1)) :
    let J0 := (E.supportHistory ω0).J t0
    let J1 := (E.supportHistory ω1).J t1
    let P0 := pool E.mind.activity.σ J0
    let P1 := pool E.mind.activity.σ J1
    normalizedTarget E.mind.activity.σ E.mind.activity.g J1 c-
      normalizedTarget E.mind.activity.σ E.mind.activity.g J0 c =
      (P0*(J1 c-J0 c)-J0 c*(P1-P0))/(P0*P1) ∧
    (normalizedTarget E.mind.activity.σ E.mind.activity.g J0 c <
      normalizedTarget E.mind.activity.σ E.mind.activity.g J1 c ↔
      0 < P0*(J1 c-J0 c)-J0 c*(P1-P0)) := by
  apply signed_support
  · exact pool_pos _ _ E.mind.activity.σ_pos (fun j ↦ E.mind.transform.nonneg _)
  · exact pool_pos _ _ E.mind.activity.σ_pos (fun j ↦ E.mind.transform.nonneg _)
  · exact h0
  · exact h1

/-- The common learned scale's raw receiver order is nearest-anchor order;
this is ordinary affine input algebra, not a replacement output primitive. -/
theorem anchor_difference (K w d e z : ℝ) :
    (K+w*(2*e*z-e^2))-(K+w*(2*d*z-d^2)) = w*(e-d)*(2*z-d-e) := by ring

theorem crossed_midpoint {K w d e z : ℝ} (hw : 0 < w) (hde : d < e)
    (crossed : (d+e)/2 < z) : K+w*(2*d*z-d^2) < K+w*(2*e*z-e^2) := by
  have h := mul_pos (mul_pos hw (sub_pos.mpr hde))
    (show 0 < 2*z-d-e by linarith)
  rw [← anchor_difference K w d e z] at h
  linarith

/-- The source's activity-gap bill retains both innovations and every
entering/target allowance. This is a deterministic consequence after the
two enclosure bounds have been proved on their common event. -/
theorem activity_gap {x1 x0 b d ν h χ1 χ0 start1 start0 target1 target0 : ℝ}
    (hstart : b ≤ start1-start0) (htarget : d ≤ target1-target0)
    (hh : 0 ≤ ν*h)
    (upper : x0 ≤ start0*Real.exp (-ν*h)+target0*(1-Real.exp (-ν*h))+4*χ0)
    (lower : start1*Real.exp (-ν*h)+target1*(1-Real.exp (-ν*h))-4*χ1 ≤ x1) :
    b*Real.exp (-ν*h)+d*(1-Real.exp (-ν*h))-4*(χ1+χ0) ≤ x1-x0 := by
  have he := (Real.exp_pos (-ν*h)).le
  have he1 : Real.exp (-ν*h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := mul_le_mul_of_nonneg_right hstart he
  have ht := mul_le_mul_of_nonneg_right htarget (sub_nonneg.mpr he1)
  nlinarith

end
end MindFormal.Concepts.GradedOddness
