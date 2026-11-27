import MindFormal.Chapters.Ch13.A767MarkedReset.Preparation
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A767MarkedReset
noncomputable section
open Set MeasureTheory A617Judgment A617Choice A617Choice.TrainingFamily
  A617Choice.TrainingFamily.General
open scoped NNReal

/-- 16.15.2; ORDER L767. The explicit attainable common-preparation
construction at PI6.2's printed numbers: options L, M, H, F (indices 0 to
3) with supports 1/10, 1, 8/5, 8/5 and requirements 1, 1/10, 1/5, 1,
σ* = 3/10, g = 1/10, ν = 1, deadline 3. First, for every p > 0 such a plan
exists. Then, for every plan (it carries both full finite certificates,
the printed training and blank/query tests, as hypotheses), every
completed original Brownian ground and every clock source with the plan's
constructed marked Poisson reset law: the mind has unequal kind rates and
nonconstant gain; QM and QE, the printed bills of the first menu {L, M, H}
and the second menu {M, H, F}, are below p (both menus' certificates carry
the plan's one read bill); the certificate's score error is below 1/400;
both menus' runs start from zero and almost surely agree at every time
through the whole training on the same sources and reset stream. There
are measurable certificate events of mass at least 1 - QM and 1 - QE on
which the profile is acquired, every option's native action score stays
within that error of the noise-free held comparison throughout the query,
and the actual next native action is M in the first menu and H in the
second. Hence M's absolute choice share is at least 1 - QM in the first
menu and at most QE in the second, the difference is at least 1 - QM - QE,
and it is positive when QM + QE < 1. Nothing about which option is in the
middle enters beyond these pairs and pools. -/
@[clause "16.15" 2]
theorem result_16_15_2_L767 :
    (∀ p : ℝ, 0 < p → Nonempty (ChoicePlan (9 / 10) compromiseZ compromiseNeed (3 / 10)
      1 1 (1 / 400) (1 / 10) p 3)) ∧
    ∀ {p : ℝ}
      (C : ChoicePlan (9 / 10) compromiseZ compromiseNeed (3 / 10) 1 1 (1 / 400) (1 / 10) p 3)
      {Ω : Type*} [MeasurableSpace Ω]
      (B : EquationGround Ω (PageFamily.Coord 7)) (hB : CompletedEquationGround B)
      (clock : ClockSource B C.clockRate C.clockLaw),
      let u := fun m : Fin 2 ↦ menuInput C.σ (3 / 10) C.recipe.ε 0 (compromiseMenu m)
      ∃ hu : ∀ m, 0 ≤ u m,
        let QM := bill C ()
        let QE := bill C ()
        (mind C.parameters).η 0 ≠ (mind C.parameters).η 1 ∧
        (mind C.parameters).gain 0 < (mind C.parameters).gain (fun _ _ ↦ 1) ∧
        QM < p ∧ QE < p ∧ (C.read ()).data.deterministicError < 1 / 400 ∧
        (∀ m ω, ((C.queryExperiment B hB clock () (u m) (hu m)).supportHistory ω).state 0 =
          0) ∧
        (∀ᵐ ω ∂B.μ, ∀ t ∈ Icc (0 : ℝ) C.horizon,
          ((C.queryExperiment B hB clock () (u 0) (hu 0)).supportHistory ω).state t =
            ((C.queryExperiment B hB clock () (u 1) (hu 1)).supportHistory ω).state t) ∧
        (∃ good : Fin 2 → Set Ω, (∀ m, MeasurableSet (good m)) ∧
          1 - QM ≤ B.μ.real (good 0) ∧ 1 - QE ≤ B.μ.real (good 1) ∧
          ∀ m, ∀ ω ∈ good m,
            C.Acquired () ((C.queryExperiment B hB clock () (u m) (hu m)).supportHistory ω) ∧
              ScoresWithin C B hB clock () (u m) (hu m) 0 (compromiseMenu m) ω ∧
              C.Wins B hB clock () (u m) (hu m) (compromiseWinner m) ω) ∧
        1 - QM ≤ share C B hB clock () (u 0) (hu 0) 1 ∧
        share C B hB clock () (u 1) (hu 1) 1 ≤ QE ∧
        1 - QM - QE ≤
          share C B hB clock () (u 0) (hu 0) 1 - share C B hB clock () (u 1) (hu 1) 1 ∧
        (QM + QE < 1 →
          share C B hB clock () (u 1) (hu 1) 1 < share C B hB clock () (u 0) (hu 0) 1) := by
  refine ⟨fun p hp ↦ choice_plan_exists (A := 9 / 10) (σstar := 3 / 10) (Qu := 1)
    (δ := 1) (tol := 1 / 400) (bmin := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp 3 (by norm_num) compromiseZ compromiseNeed
    (by intro j i; fin_cases i <;> norm_num [compromiseZ])
    (by intro j i; fin_cases i <;> norm_num [compromiseNeed]), ?_⟩
  intro p C Ω _ B hB clock
  obtain ⟨hstart, hagree, ⟨good, hgm, hgμ, _, hgood⟩, hlow, hhigh, hdiff⟩ :=
    common_preparation C B hB clock (by norm_num) () (fun _ ↦ 0) (fun _ ↦ le_rfl)
      compromiseMenu (by intro i; fin_cases i <;> norm_num [compromiseZ]) le_rfl
      (fun _ ↦ by simp) (by intro i; fin_cases i <;> norm_num [compromiseNeed])
      (by intro i; fin_cases i <;> norm_num [compromiseNeed])
      compromiseWinner (fun m ↦ (compromise_margins m).1) (fun m ↦ (compromise_margins m).2)
  have hw : compromiseWinner 0 ≠ compromiseWinner 1 := by decide
  have hM : share C B hB clock () _ _ 1 ≤ bill C () :=
    hhigh 1 1 (by decide)
  refine ⟨_, rates_differ C.parameters, gain_not_constant C.parameters, bill_lt C (),
    bill_lt C (), C.read_error (), hstart, hagree,
    ⟨good, hgm, hgμ 0, hgμ 1, hgood⟩, hlow 0, hM, hdiff hw, ?_⟩
  intro hQ
  have hd := hdiff hw
  rw [show compromiseWinner 0 = 1 from rfl] at hd
  linarith

end
end MindFormal.A767MarkedReset
