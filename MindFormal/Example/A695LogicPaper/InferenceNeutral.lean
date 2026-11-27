import MindFormal.Example.A695LogicPaper.InferenceWorld

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
namespace Bank
variable {allow : ℝ} (A : Bank allow)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 10 (generator.markLaw 10 (by norm_num) rate_cap))

/-- One actual acquired history per premise serves all three deadlines.
The twelve signed read margins and the teaching event are outputs. -/
theorem neutral_trial_certificate (i : Fin 4) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 10 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ s ∈ Icc (0:ℝ) (NativeRead.horizon A.C),
          ‖NativeCore.coreState (((A.neutralTrial B hB clock i).supportHistory ω).state s)‖ ≤ 4) ∧
        (∀ s ∈ Icc (0:ℝ) (NativeRead.horizon A.C),
          ((A.neutralTrial B hB clock i).supportHistory ω).pulse s=0) ∧
        (∀ j : Fin 3,if decide (i.val ≤ j.val) then
          A.alpha+A.alpha/100 ≤ mindActivity
            (((A.neutralTrial B hB clock i).supportHistory ω).state (A.read j)) (receiver i)
        else mindActivity (((A.neutralTrial B hB clock i).supportHistory ω).state
          (A.read j)) (receiver i)+A.alpha/100 ≤ A.alpha) ∧
        ∃ k,A.alpha+2*(A.alpha/100) ≤ mindActivity
          (((A.neutralTrial B hB clock i).supportHistory ω).state
            (A652Semantic.teachingTime A.C.P.activity.ν)) k := by
  have hrow : ∀ a,∑ b,|A.C.G a b| ≤ 2 := by
    simpa only [A.query_M,TrainingRead.G] using A.C.J.row_bound
  have hg : A.C.P.activity.g < 1/2 := by
    rw [A.cutoff]
    nlinarith [A.v_pos,A.v_small]
  obtain ⟨x,hx,he⟩ := ShortQuery.physical_expansion_100 A.C.P.activity.ν_pos
    A.C.P.activity.g_pos hg A.C.J.H A.C.G (premise i) hrow
    (fun a b ↦ (A.positive a b).le)
  have hx' : ∀ t ∈ Icc (0:ℝ) A.C.J.H,∀ k,
      x t k=expConv A.C.P.activity.ν 0
        (fun s ↦ PageReductions.Query.field A.C.P.activity.σ A.C.P.activity.g
          A.C.G (premise i) (x s) k) t := by simpa only [A.sigma] using hx
  obtain ⟨S,hSm,hSp,hS⟩ := NativeRead.short_query_event B hB generator irreducible
    occupancy stationary occupancy_sum occupancy_pos 10 (by norm_num) rate_cap
    clock A.C 0 (premise i) (by rw [A.training_K]; norm_num)
    (by rw [A.query_K]) (by rw [A.query_X]; norm_num) x hx'
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hgood,hsimple,hnoise,hcore,hquiet,happrox⟩ := hS ω hω
  refine ⟨hcore,hquiet,?_,?_⟩
  · intro j
    have ht : A.duration j ∈ Icc (0:ℝ) A.C.J.H :=
      ⟨(A.duration_pos j).le,by simpa only [A.query_H,NNReal.coe_one] using A.duration_le_one j⟩
    have h1 := happrox (A.duration j) ht (receiver i)
    have h2 := he (A.duration j) ht (receiver i) (receiver_ne_premise i)
    have h3 := A.bank_quadratic_error i j
    have hd := (A.deadlines j).2
    rw [← A.duration_scale j] at hd
    have hread := A.read_error
    have htriangle1 := abs_sub_le
      (mindActivity (((A.neutralTrial B hB clock i).supportHistory ω).state
        (A.read j)) (receiver i)) (x (A.duration j) (receiver i))
      (A.C.G (receiver i) (premise i)/800*(A.C.P.activity.ν*A.duration j)^2)
    have htriangle2 := abs_sub_le
      (mindActivity (((A.neutralTrial B hB clock i).supportHistory ω).state
        (A.read j)) (receiver i))
      (A.C.G (receiver i) (premise i)/800*(A.C.P.activity.ν*A.duration j)^2)
      (A.alpha*(link i/cut j))
    apply A.ratio_sides i j
    change |mindActivity (((A.neutralTrial B hB clock i).supportHistory ω).state
      (A.C.T+A.C.J.Lq+A.duration j)) (receiver i)-x (A.duration j) (receiver i)| ≤ _ at h1
    dsimp only [read] at htriangle1 htriangle2 ⊢
    linarith [A.error_budget]
  · obtain ⟨k,hk⟩ := NativeRead.teaching_qualification (α := A.alpha) B hB generator occupancy 10
      (by norm_num) rate_cap clock A.C 0 (Pi.single (premise i) A.C.P.activity.σ)
      (NativeRead.single_nonneg A.C (premise i)) (NativeRead.single_le A.C (premise i))
      A.input_rate A.training_time (by convert A.fast_activity using 1; norm_num)
      (by convert A.raw_error using 1; norm_num) A.amplitude_bounds.1
      (by convert A.alpha_small using 1; norm_num) ω hgood hsimple hcore hnoise
    change A.alpha+2*(A.alpha/4) ≤ mindActivity
      (((A.neutralTrial B hB clock i).supportHistory ω).state
        (A652Semantic.teachingTime A.C.P.activity.ν)) k at hk
    exact ⟨k,by linarith [A.alpha_pos]⟩

end Bank
end
end MindFormal.A695LogicPaper.Inferences
