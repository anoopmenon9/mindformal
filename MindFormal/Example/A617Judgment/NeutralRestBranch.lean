import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap
import MindFormal.Tools.A617Judgment.ShareDerivative
import MindFormal.Tools.A617Judgment.ShareRestTaylor
import MindFormal.Tools.A617Judgment.ShareDifference
set_option linter.style.header false

namespace MindFormal.A617Judgment.NeutralRest
noncomputable section
open Set MeasureTheory Matrix ShareTaylor Filter
open scoped BigOperators Topology
variable {N : ℕ}

/-- The printed differentiable rest comparison and strict branch holds.
The derivative and the quantitative remainder are derived below. -/
structure Branch (σ g : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (u₀ E : Fin N → ℝ) (R : ℝ) where
  state : ℝ → Fin N → ℝ
  tangent : Fin N → ℝ
  rawMask : Fin N → Bool
  activeMask : Fin N → Bool
  radius_pos : 0 < R
  rest : ∀ y ∈ Icc (-R) R,
    VectorQuery.field σ g W (u₀+y • E) (state y)=state y
  raw_margin : ∀ y ∈ Icc (-R) R, ∀ i,
    if rawMask i then 0 < u₀ i+y*E i+∑ j, W i j*state y j
    else u₀ i+y*E i+∑ j, W i j*state y j < 0
  active_margin : ∀ y ∈ Icc (-R) R, ∀ i,
    let z := VectorQuery.raw W (u₀+y • E) (state y)
    if activeMask i then g < z i/total σ z else z i/total σ z < g
  differentiable : ∀ i, HasDerivAt (fun y ↦ state y i) (tangent i) 0

variable {σ g R : ℝ} {W : Matrix (Fin N) (Fin N) ℝ} {u₀ E : Fin N → ℝ}
    (B : Branch σ g W u₀ E R)

def Branch.support (y : ℝ) : Fin N → ℝ := VectorQuery.raw W (u₀+y • E) (B.state y)

include B in
theorem Branch.zero_mem : (0 : ℝ) ∈ Icc (-R) R :=
  ⟨by linarith [B.radius_pos],B.radius_pos.le⟩

theorem Branch.support_nonneg (y : ℝ) (i : Fin N) : 0 ≤ B.support y i := le_max_right _ _

theorem Branch.support_identity (y : ℝ) (hy : y ∈ Icc (-R) R) (i : Fin N) :
    B.support y i=if B.rawMask i then u₀ i+y*E i+∑ j, W i j*B.state y j else 0 := by
  have h := B.raw_margin y hy i
  change max (u₀ i+y*E i+∑ j, W i j*B.state y j) 0 = _
  by_cases hm : B.rawMask i
  · simp only [hm,ite_true] at h ⊢
    exact max_eq_left h.le
  · simp only [hm,Bool.false_eq_true,ite_false] at h ⊢
    exact max_eq_right h.le

theorem Branch.target_identity (y : ℝ) (hy : y ∈ Icc (-R) R) :
    B.state y=branchTarget σ g B.activeMask (B.support y) := by
  have he := B.rest y hy
  ext i
  have hi := congrFun he i
  change max (B.support y i/total σ (B.support y)-g) 0=B.state y i at hi
  rw [← hi]
  change _=if B.activeMask i then B.support y i/total σ (B.support y)-g else 0
  have hm := B.active_margin y hy i
  change (if B.activeMask i then g < B.support y i/total σ (B.support y)
    else B.support y i/total σ (B.support y) < g) at hm
  by_cases ha : B.activeMask i
  · simp only [ha,ite_true] at hm ⊢
    exact max_eq_left (by linarith)
  · simp only [ha,Bool.false_eq_true,ite_false] at hm ⊢
    exact max_eq_right (by linarith)

theorem Branch.support_difference (y : ℝ) (hy : y ∈ Icc (-R) R) :
    B.support y-B.support 0=masked B.rawMask (y • E+W.mulVecLin (B.state y-B.state 0)) := by
  ext i
  change B.support y i-B.support 0 i=_
  rw [B.support_identity y hy i,B.support_identity 0 B.zero_mem i]
  by_cases hm : B.rawMask i
  · simp only [hm,ite_true,masked,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.sub_apply,mul_sub,
      Finset.sum_sub_distrib,zero_mul,add_zero]
    ring
  · simp [masked,hm]

theorem Branch.support_derivative (i : Fin N) :
    HasDerivAt (fun y ↦ B.support y i)
      (masked B.rawMask (E+W.mulVecLin B.tangent) i) 0 := by
  have hn : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Icc (-R) R :=
    Icc_mem_nhds (by linarith [B.radius_pos]) B.radius_pos
  by_cases hm : B.rawMask i
  · have hw := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ ↦ (B.differentiable j).const_mul (W i j))
    have hu := (hasDerivAt_id (0 : ℝ)).const_mul (E i)
    have hh := (hu.const_add (u₀ i)).add hw
    have heq : (fun y ↦ B.support y i) =ᶠ[𝓝 0]
        (fun y ↦ u₀ i+E i*y+∑ j, W i j*B.state y j) := by
      filter_upwards [hn] with y hy
      rw [B.support_identity y hy i]
      simp only [hm,ite_true,mul_comm]
    simpa only [masked,hm,ite_true,Pi.add_apply,Matrix.mulVecLin_apply,Matrix.mulVec,
      dotProduct,mul_one] using hh.congr_of_eventuallyEq heq
  · have heq : (fun y ↦ B.support y i) =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hn] with y hy
      rw [B.support_identity y hy i]
      simp [hm]
    simpa [masked,hm] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq

theorem Branch.tangent_equation (hσ : 0 < σ) :
    B.tangent=branchLinear σ B.activeMask B.rawMask (B.support 0)
      (E+W.mulVecLin B.tangent) := by
  have hP : total σ (B.support 0) ≠ 0 :=
    ne_of_gt (hσ.trans_le (total_ge (B.support_nonneg 0)))
  have hn : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Icc (-R) R :=
    Icc_mem_nhds (by linarith [B.radius_pos]) B.radius_pos
  ext i
  have hh := branch_derivative σ g B.activeMask B.support
    (masked B.rawMask (E+W.mulVecLin B.tangent)) 0 B.support_derivative hP i
  have heq : (fun y ↦ B.state y i) =ᶠ[𝓝 0]
      (fun y ↦ branchTarget σ g B.activeMask (B.support y) i) := by
    filter_upwards [hn] with y hy
    exact congrFun (B.target_identity y hy) i
  exact (B.differentiable i).unique (hh.congr_of_eventuallyEq heq)

end
end MindFormal.A617Judgment.NeutralRest
