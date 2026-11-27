import MindFormal.Example.A695LogicPaper.GroupNeutral

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily NativeCore
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {G J m : ℕ} [NeZero G] [NeZero J] {allow : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord (G*J))) (hB : CompletedEquationGround B)
    (A : Bank G J m allow)
    (clock : ClockRealization B ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
      ((generator (G := G) (J := J) A.fast_pos A.slow_pos).markLaw
        (A.fast+A.slow) (add_pos A.fast_pos A.slow_pos) (rate_cap A.fast_pos A.slow_pos)))

def comparisonError (ε : ℝ) : ℝ :=
  2*(Live.transferF (N := G*J) A.C.P (max A.C.D.U A.C.P.activity.σ) (4+1)*ε*
    NativeRead.horizon A.C)*Real.exp
      (2*Live.transferL (N := G*J) A.C.P (max A.C.D.U A.C.P.activity.σ) (4+1)*
        NativeRead.horizon A.C)

omit B hB clock in
theorem live_parameter : ∃ ε : ℝ,0 < ε ∧ ε < 1 ∧ 2*ε < A.alpha/4 ∧
    comparisonError A ε < min 1 (A.alpha/4) :=
  Live.finite_parameter (N := G*J) A.C.P (NativeRead.horizon A.C)
    (U := max A.C.D.U A.C.P.activity.σ) (R := 4) (d := A.alpha/4)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4)
    (div_pos A.alpha_pos (by norm_num))

def NativeTeaching (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (w : Word G J m) (ω : Ω) : Prop :=
  let R := (wordExperiment B hB A clock ε he he1 w).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (NativeRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (NativeRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < NativeRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=wordInput B A clock w ω (ta+1/48) iact+ε

omit B hB A clock [NeZero G] [NeZero J] in
theorem represented_entails (S : Finset (Port G J)) (i : Port G J) :
    represented S i ↔ entails (S : Set (Port G J)) i := by
  rw [entails_iff_closure]
  constructor <;> rintro ⟨j,hj,he⟩ <;> exact ⟨j,hj,he.symm⟩

/-- A live trial is derived from the original acquired event and its
uniform finite path budget. Its awareness bits and both native events
refer to its actual history, with the consequent return on that history. -/
theorem live_word_event (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < A.alpha/4) (herr : comparisonError A ε < min 1 (A.alpha/4))
    (w : Word G J m) :
    ∃ S : Set Ω,MeasurableSet S ∧
      1-A.C.price ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩ ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ i,A.alpha ≤ mindActivity
          (((wordExperiment B hB A clock ε he he1 w).supportHistory ω).state
            (NativeRead.horizon A.C)) i ↔ entails (wordSet w : Set (Port G J)) i) ∧
        NativeTeaching B hB A clock ε he he1 w ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := neutral_word_certificate B hB A clock w
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := G*J) A.C.P A.alpha A.alpha_pos ε he he1
    B hB (NativeRead.horizon A.C) (wordWorld B A clock w) (wordInput B A clock w)
    (U := max A.C.D.U A.C.P.activity.σ) (R := 4) (d := A.alpha/4)
    (wordWorld_input B A clock w) (A.C.D.U_pos.le.trans (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 4) he2 herr (wordInput_bounds B A clock w)
    (fun _ : Port G J ↦ ⟨NativeRead.horizon A.C,(NativeRead.horizon A.C).coe_nonneg,le_rfl⟩)
    id (fun i ↦ decide (represented (wordSet w) i)) (fun _ ↦ A.alpha)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    (teaching_before_end A).1 (teaching_before_end A).2 S hSm hSp hS
  refine ⟨V,hVm,hVp,?_⟩
  intro ω hω
  obtain ⟨hread,hreturn⟩ := hV ω hω
  refine ⟨?_,hreturn⟩
  intro i
  exact (hread i).trans (by
    rw [decide_eq_true_eq]
    exact represented_entails (wordSet w) i)

/-- The complete finite presentation battery pays the sum of the actual
acquisition/read prices. All words share one fixed live mind. -/
theorem live_battery (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < A.alpha/4) (herr : comparisonError A ε < min 1 (A.alpha/4)) :
    ∃ S : Set Ω,MeasurableSet S ∧
      1-Fintype.card (Word G J m)*A.C.price
        ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩ ≤ B.μ.real S ∧
      ∀ ω ∈ S,∀ w : Word G J m,
        (∀ i,A.alpha ≤ mindActivity
          (((wordExperiment B hB A clock ε he he1 w).supportHistory ω).state
            (NativeRead.horizon A.C)) i ↔ entails (wordSet w : Set (Port G J)) i) ∧
        NativeTeaching B hB A clock ε he he1 w ω := by
  let := B.probability
  choose S hm hp hS using live_word_event B hB A clock ε he he1 he2 herr
  have hb := battery_probability B.μ m S hm (fun _ ↦ A.C.price
    ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩) hp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  exact ⟨⋂ w,S w,hb.1,hb.2,fun ω hω w ↦ hS w ω (mem_iInter.mp hω w)⟩

end
end MindFormal.A695LogicPaper.Grouped
