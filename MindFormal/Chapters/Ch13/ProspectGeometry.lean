import MindFormal.Chapters.Ch13.ProspectDirections
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set Filter
open scoped BigOperators Topology

/-- The actual clipped target agrees locally with its positive branch. -/
theorem active_quotient_derivative {z p : ℝ → ℝ} {dz dp g : ℝ}
    (hz : HasDerivAt z dz 0) (hp : HasDerivAt p dp 0)
    (hp0 : 0 < p 0) (ha : g < z 0 / p 0) :
    HasDerivAt (fun r ↦ max (z r / p r-g) 0)
      ((p 0*dz-z 0*dp)/(p 0)^2) 0 := by
  have hd := (Judgment.share_derivative hz hp hp0.ne').sub_const g
  have he : (fun r ↦ max (z r/p r-g) 0) =ᶠ[𝓝 0] (fun r ↦ z r/p r-g) := by
    filter_upwards [hd.continuousAt.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr ha))] with r hr
    exact max_eq_left hr.le
  simpa using hd.congr_of_eventuallyEq he

/-- Extra own support changes both numerator and the full pool; extra
rival support changes only the full pool. These are local branch derivatives. -/
theorem support_directions {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
    (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N)
    (hactive : I.activity.g < assembledInputs I.drift u q s i /
      pool I.activity.σ (assembledInputs I.drift u q s)) :
    let z := assembledInputs I.drift u q s
    let P := pool I.activity.σ z
    HasDerivAt (fun r ↦ normalizedTarget I.activity.σ I.activity.g
      (fun k ↦ z k + if k=i then r else 0) i) ((P-z i)/P^2) 0 ∧
    0 < (P-z i)/P^2 ∧
    (∀ j, j ≠ i → HasDerivAt (fun r ↦ normalizedTarget I.activity.σ I.activity.g
      (fun k ↦ z k + if k=j then r else 0) i) (-(z i)/P^2) 0) ∧
    -(z i)/P^2 < 0 := by
  classical
  intro z P
  have hP : 0 < P := pool_pos _ _ I.activity.σ_pos (fun k ↦ I.transform.nonneg _)
  have hpool (j : Fin N) (r : ℝ) :
      pool I.activity.σ (fun k ↦ z k + if k=j then r else 0) = P+r := by
    simp [pool, P, Finset.sum_add_distrib, add_assoc]
  have hown : 0 < P-z i := by
    have hs : 0 ≤ ∑ k ∈ Finset.univ.erase i, z k :=
      Finset.sum_nonneg (fun k _ ↦ I.transform.nonneg _)
    have hh := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
    dsimp [P, pool]
    linarith [I.activity.σ_pos]
  have hzi : 0 < z i := by
    have := (lt_div_iff₀ hP).mp hactive
    nlinarith [mul_pos I.activity.g_pos hP]
  refine ⟨?_, div_pos hown (sq_pos_of_pos hP), ?_,
    div_neg_of_neg_of_pos (neg_neg_of_pos hzi) (sq_pos_of_pos hP)⟩
  · simp only [normalizedTarget, hpool]
    convert active_quotient_derivative ((hasDerivAt_id 0).const_add (z i))
      ((hasDerivAt_id 0).const_add P) (by simpa using hP) (by simpa using hactive) using 1 <;> simp
  · intro j hji
    simp only [normalizedTarget, hpool, ite_eq_right (Ne.symm hji), add_zero]
    convert active_quotient_derivative (hasDerivAt_const 0 (z i))
      ((hasDerivAt_id 0).const_add P) (by simpa using hP) (by simpa using hactive) using 1 <;> simp

end
end MindFormal.Prospect
