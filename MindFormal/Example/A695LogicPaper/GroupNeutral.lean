import MindFormal.Example.A695LogicPaper.GroupWorld
import MindFormal.Example.A695LogicPaper.TeachingRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily NativeCore
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {G J m : ℕ} [NeZero G] [NeZero J] {allow : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord (G*J))) (hB : CompletedEquationGround B)
    (A : Bank G J m allow)
    (clock : ClockRealization B ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
      ((generator (G := G) (J := J) A.fast_pos A.slow_pos).markLaw
        (A.fast+A.slow) (add_pos A.fast_pos A.slow_pos) (rate_cap A.fast_pos A.slow_pos)))

def neutralWord (w : Word G J m) :=
  experimentWorld A.C.P B hB (NativeRead.horizon A.C) (wordWorld B A clock w)

/-- The actual neutral training stream qualifies a native event early
enough for its strict-past return, including when the query is empty. -/
theorem neutral_word_certificate (w : Word G J m) :
    ∃ S : Set Ω,MeasurableSet S ∧
      1-A.C.price ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩ ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ s ∈ Icc (0:ℝ) (NativeRead.horizon A.C),
          ‖coreState (((neutralWord B hB A clock w).supportHistory ω).state s)‖ ≤ 4) ∧
        (∀ s ∈ Icc (0:ℝ) (NativeRead.horizon A.C),
          ((neutralWord B hB A clock w).supportHistory ω).pulse s=0) ∧
        (∀ i,if decide (represented (wordSet w) i) then
          A.alpha+A.alpha/4 ≤ mindActivity
            (((neutralWord B hB A clock w).supportHistory ω).state (NativeRead.horizon A.C)) i
        else mindActivity
          (((neutralWord B hB A clock w).supportHistory ω).state (NativeRead.horizon A.C)) i+
            A.alpha/4 ≤ A.alpha) ∧
        ∃ i,A.alpha+2*(A.alpha/4) ≤ mindActivity
          (((neutralWord B hB A clock w).supportHistory ω).state
            (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
  obtain ⟨S,hSm,hSp,hS⟩ := neutral_group_event B hB A.fast_pos A.slow_pos clock A.C m
    A.budgets A.amplitude_low A.amplitude_high A.positive (fun i j ↦ (A.gap i j).le)
    A.read_error A.query_M A.query_K A.query_X A.training_K (wordSet w) (wordSet_card w)
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hg,hs,hnoise,hcore,hquiet,hread⟩ := hS ω hω
  refine ⟨hcore,hquiet,?_,?_⟩
  · simpa only [decide_eq_true_eq,Bank.alpha,neutralWord,wordWorld,
      NativeRead.experiment] using hread
  · exact NativeRead.teaching_qualification B hB _ _
      ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
      (add_pos A.fast_pos A.slow_pos) (rate_cap A.fast_pos A.slow_pos) clock A.C 0
      (display A.C.P.activity.σ (wordSet w)) (display_nonneg A.C.P.activity.σ_pos.le _)
      (display_le A.C.P.activity.σ_pos.le _) A.input_rate A.training_time A.fast_activity
      A.raw_error A.amplitude_low A.alpha_small ω hg hs hcore hnoise

omit B hB clock in
theorem teaching_before_end :
    0 ≤ A652Semantic.teachingTime A.C.P.activity.ν ∧
      A652Semantic.teachingTime A.C.P.activity.ν+1/24 ≤ NativeRead.horizon A.C := by
  have hn : (1:ℝ) ≤ (G*J:ℕ)+1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (G*J)]
  have hi : A.C.P.activity.ν⁻¹ < (1/2:ℝ) := A.fast_activity.trans_le (by
    apply (div_le_iff₀ (by positivity : 0 < 1024*((G*J:ℕ)+1:ℝ)^3)).mpr
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn 3])
  have hl : Real.log (2:ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have ht : A652Semantic.teachingTime A.C.P.activity.ν < 1/2 := by
    exact (div_le_div_of_nonneg_right hl A.C.P.activity.ν_pos.le).trans_lt
      (by simpa only [one_div] using hi)
  have hTH : A.C.T ≤ NativeRead.horizon A.C :=
    (le_add_of_nonneg_right A.C.J.Lq.coe_nonneg).trans
      (le_add_of_nonneg_right A.C.J.H.coe_nonneg)
  exact ⟨(A652Semantic.teachingTime_pos A.C.P.activity.ν_pos).le,by
    have hh : (A.C.T:ℝ) ≤ NativeRead.horizon A.C := by exact_mod_cast hTH
    linarith [A.training_time]⟩

end
end MindFormal.A695LogicPaper.Grouped
