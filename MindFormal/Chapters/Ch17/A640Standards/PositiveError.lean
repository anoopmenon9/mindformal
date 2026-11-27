import MindFormal.Chapters.Ch17.A640Standards.GameLimits
import MindFormal.Chapters.Ch17.A640Standards.NativeNoiseFloor
import MindFormal.Chapters.Ch17.A640Standards.NativeRegret

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open FiniteDecision

/-- Every positive numerical allowance contains a nonzero error. A
majority response may have positive wrong-act mass. A strictly positive
regret may fit any positive allowance and still fail best response.
These exact finite tests are the tests applied to native record laws. -/
@[clause "19.62" 5]
theorem result_19_62_5_L641 {ε : ℝ} (hε : 0 < ε) :
    (∃ r p : ℝ, |r-p| ≤ ε ∧ r≠p) ∧
    (∃ q : Bool → ℝ, Probability q ∧ 1/2<q true ∧ 0<q false) ∧
    (∃ q u : Bool → ℝ, Probability q ∧
      0 < Finset.univ.sup' Finset.univ_nonempty u-mean q u ∧
      Finset.univ.sup' Finset.univ_nonempty u-mean q u ≤ ε ∧ ¬ BestReply q u) := by
  refine ⟨⟨ε/2,0,?_,by linarith⟩,?_,?_⟩
  · rw [sub_zero,abs_of_pos (half_pos hε)]; linarith
  · refine ⟨fun a ↦ if a then 3/4 else 1/4,?_,by norm_num,by norm_num⟩
    constructor
    · intro a; cases a <;> norm_num
    · norm_num [Fintype.sum_bool]
  · let q : Bool → ℝ := fun a ↦ if a then 0 else 1
    let u : Bool → ℝ := fun a ↦ if a then ε/2 else 0
    have hp : Probability q := by
      constructor
      · intro a; cases a <;> norm_num [q]
      · norm_num [q,Fintype.sum_bool]
    have hm : mean q u=0 := by norm_num [mean,q,u,Fintype.sum_bool]
    have hmax : Finset.univ.sup' Finset.univ_nonempty u=ε/2 := by
      apply le_antisymm
      · apply (Finset.sup'_le_iff _ _).mpr
        intro a _
        cases a
        · simp [u]; linarith
        · simp [u]
      · exact Finset.le_sup' u (Finset.mem_univ true)
    refine ⟨q,u,hp,by rw [hm,hmax]; linarith,by rw [hm,hmax]; linarith,?_⟩
    intro hb
    have := (bestReply_iff q u).mp hb true
    simp only [u,ite_true,hm] at this
    linarith

end
end MindFormal.A640Standards
