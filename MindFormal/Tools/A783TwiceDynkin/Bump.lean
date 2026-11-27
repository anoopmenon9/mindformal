import MindFormal.Tools.GroupsWorld.FiniteCalculus
import MindFormal.Tools.GroupsWorld.SecondTaylor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option linter.style.header false

/-! **Bounded C² copies of a C² read near a compact set, and coordinate derivatives from lines.**
A C² read agrees, on a neighborhood of a compact set, with a C² read of compact support; the
copy is bounded with bounded first and second coordinate derivatives, and has the read's
derivatives on the set. A coordinate derivative is read off a coordinate line along which the
read is affine; a second coordinate derivative is the first derivative of a first one. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open Set Filter GroupsWorld
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem bounded_of_compactSupport {g : (I → ℝ) → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ M, ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hs
  exact ⟨M, fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hM x)⟩

omit [Fintype I] [DecidableEq I] in
theorem bounded_family {ι : Type*} [Finite ι] {g : ι → (I → ℝ) → ℝ}
    (h : ∀ i, ∃ M, ∀ x, |g i x| ≤ M) : ∃ M, ∀ x i, |g i x| ≤ M := by
  have := Fintype.ofFinite ι
  choose M hM using h
  exact ⟨∑ i, |M i|, fun x i ↦ (hM i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |M i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)))⟩

/-- **A bounded C² copy of a C² read near a compact set.** -/
theorem exists_local_copy {U : Set (I → ℝ)} (hU : IsCompact U) {F : (I → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) :
    ∃ φ : (I → ℝ) → ℝ, ContDiff ℝ 2 φ ∧ (∃ M, ∀ x, |φ x| ≤ M) ∧
      (∃ C₁, ∀ x i, |stateFirst φ x i| ≤ C₁) ∧ (∃ C₂, ∀ x i k, |stateSecond φ x i k| ≤ C₂) ∧
      ∀ x ∈ U, φ x = F x ∧ (∀ i, stateFirst φ x i = stateFirst F x i) ∧
        ∀ i k, stateSecond φ x i k = stateSecond F x i k := by
  obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : I → ℝ) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  set φ : (I → ℝ) → ℝ := fun x ↦ b x * F x with hφdef
  have hφ : ContDiff ℝ 2 φ := b.contDiff.mul hF
  have hsupp : HasCompactSupport φ := b.hasCompactSupport.mul_right
  have h1 : ∀ i, HasCompactSupport (fun x ↦ stateFirst φ x i) := fun i ↦
    hsupp.fderiv (𝕜 := ℝ) |>.comp_left (g := fun L : (I → ℝ) →L[ℝ] ℝ ↦ L (stateBasis i)) rfl
  have h2 : ∀ i k, HasCompactSupport (fun x ↦ stateSecond φ x i k) := fun i k ↦
    (hsupp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ) |>.comp_left
      (g := fun L : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ ↦ L (stateBasis i) (stateBasis k)) rfl
  refine ⟨φ, hφ, bounded_of_compactSupport hφ.continuous hsupp,
    bounded_family fun i ↦ bounded_of_compactSupport (stateFirst_continuous hφ i) (h1 i), ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨M, hM⟩ := bounded_family (ι := I × I) (g := fun p x ↦ stateSecond φ x p.1 p.2)
      fun p ↦ bounded_of_compactSupport (stateSecond_continuous hφ p.1 p.2) (h2 p.1 p.2)
    exact ⟨M, fun x i k ↦ hM x (i, k)⟩
  · have hev : φ =ᶠ[𝓝 x] F := by
      have hx' : x ∈ Metric.ball (0 : I → ℝ) (max R 0 + 1) := by
        have := mem_closedBall_zero_iff.mp (hR hx)
        rw [mem_ball_zero_iff]
        linarith [le_max_left R 0]
      filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
      simp only [hφdef, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
    refine ⟨hev.eq_of_nhds, fun i ↦ ?_, fun i k ↦ ?_⟩
    · simp only [stateFirst, hev.fderiv_eq]
    · simp only [stateSecond, secondFDeriv, hev.fderiv.fderiv_eq]

set_option linter.unusedFintypeInType false in
/-- **A coordinate derivative from a coordinate line along which the read is affine.** -/
theorem first_of_line {F : (I → ℝ) → ℝ} {x : I → ℝ} (hF : DifferentiableAt ℝ F x) (k : I)
    {c : ℝ} (hline : ∀ t : ℝ, F (x + t • stateBasis k) = F x + t * c) :
    stateFirst F x k = c := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • stateBasis k) (stateBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stateBasis k)).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ F (x + t • stateBasis k)) (fderiv ℝ F x (stateBasis k)) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • stateBasis k) := by
      simpa using hF.hasFDerivAt
    exact hF'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ ↦ F (x + t • stateBasis k)) c 0 := by
    have : (fun t : ℝ ↦ F (x + t • stateBasis k)) = fun t ↦ F x + t * c := funext hline
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (F x)
  exact h1.unique h2

/-- **A second coordinate derivative is a first derivative of a first one.** -/
theorem second_eq_first {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (x : I → ℝ) (i k : I) :
    stateSecond F x i k = stateFirst (fun y ↦ stateFirst F y k) x i := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  simp only [stateFirst, stateSecond, secondFDeriv]
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply]
  simp

end
end MindFormal.A783TwiceDynkin
