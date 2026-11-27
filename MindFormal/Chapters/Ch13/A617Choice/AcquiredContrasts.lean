import MindFormal.Example.A617Choice.TrainingSellingChoice
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory TrainingFamily TrainingFamily.General
open scoped NNReal

/-- 16.12.19; ORDER L621. The printed direct cancellation reversal is
acquired from zero by one two-kind unequal-rate mind. Only the background
pool load changes, from 1/10 to 8/5. The original native winners are option
2 and option 1, on the two complete finite query certificates. The coupled
preparations agree through training on the same original sources, both
native clocks and action returns included. Each failure is below p; their
joint event pays 2p without independence. Identification of that load with
a changed outside consequence remains a presentation condition. -/
@[clause "16.12" 19]
theorem result_16_12_19_L621 {p : ℝ} (hp : 0 < p) :
    ∃ Qu : ℝ, ∃ C : ChoicePlan (9 / 10) reversalZ pairNeed (3 / 10)
        Qu 1 (1 / 400) (1 / 10) p 3,
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (B : EquationGround Ω (PageFamily.Coord 5)) (hB : CompletedEquationGround B)
        (clock : ClockSource B C.clockRate C.clockLaw),
        C.PairedWorks B hB clock () reversalBackground (fun _ _ ↦ true) reversalWinner := by
  obtain ⟨R⟩ := Training.GeneralTuning.profile_recipe_exists
    (by norm_num : (0 : ℝ) < 9 / 10) reversalZ pairNeed
    (by intro j i; fin_cases i <;> norm_num [reversalZ])
    (by intro j i; fin_cases i <;> norm_num [pairNeed])
  let Qu := 1 + 2 / R.ε
  have hQu : 1 ≤ Qu := by
    have he := R.ε_pos
    dsimp [Qu]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) he.le]
  obtain ⟨C, hC⟩ := choice_plan_from_recipe (σstar := 3 / 10) (Qu := Qu)
    (δ := 1) (tol := 1 / 400) (bmin := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) hp 3 (by norm_num) R
  refine ⟨Qu, C, ?_⟩
  intro Ω _ B hB clock
  apply C.paired_works B hB clock
  intro m
  apply C.menu_works B hB clock (by norm_num) () (reversalBackground m)
    (by fin_cases m <;> norm_num [reversalBackground]) (fun _ ↦ true)
    (by intro i; fin_cases i <;> norm_num [reversalZ]) hQu
    (by
      rw [hC]
      have hh := div_le_div_of_nonneg_right
        (show reversalBackground m ≤ 2 by fin_cases m <;> norm_num [reversalBackground])
        R.ε_pos.le
      dsimp [Qu]
      linarith)
    (by intro i; fin_cases i <;> norm_num [pairNeed])
    (by intro i; fin_cases i <;> norm_num [pairNeed])
    (reversalWinner m) (reversal_margins m).1 (reversal_margins m).2

/-- 16.12.24; ORDER L621. The printed support/requirement pair is
actually acquired and gives original native choice 1. A separately
calibrated increasing selling report orders option 2 higher whenever its
full price/inter-task error is below half the calibrated gap. The joint
event pays the choice and instrument failures once each. No equality of
an uncalibrated reported price and a latent bank is inferred. -/
@[clause "16.12" 24]
theorem result_16_12_24_L621 {p : ℝ} (hp : 0 < p) :
    ∃ C : ChoicePlan (9 / 10) sellingZ pairNeed 1 1 1 (1 / 400) (1 / 10) p 3,
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (B : EquationGround Ω (PageFamily.Coord 5)) (hB : CompletedEquationGround B)
        (clock : ClockSource B C.clockRate C.clockLaw), C.SellingWorks B hB clock := by
  obtain ⟨C⟩ := choice_plan_exists (A := 9 / 10) (σstar := 1) (Qu := 1)
    (δ := 1) (tol := 1 / 400) (bmin := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp 3 (by norm_num) sellingZ pairNeed
    (by intro j i; fin_cases i <;> norm_num [sellingZ])
    (by intro j i; fin_cases i <;> norm_num [pairNeed])
  refine ⟨C, ?_⟩
  intro Ω _ B hB clock
  apply C.selling_works B hB clock
  apply C.menu_works B hB clock (by norm_num) () 0 (by norm_num) (fun _ ↦ true)
    (by intro i; fin_cases i <;> norm_num [sellingZ]) le_rfl (by simp)
    (by intro i; fin_cases i <;> norm_num [pairNeed])
    (by intro i; fin_cases i <;> norm_num [pairNeed])
    0 selling_margins.1 selling_margins.2

/-- 16.12.25; ORDER L621. One acquired four-option profile, with the
printed fixed supports and requirements, has native middle then high
winners in the two printed menus. The two actual preparations agree at
every time through their shared zero-start training; only the subsequent
offered menu differs. Both errors are below 1/400, each finite failure
below p, and a shared measurable event pays 2p. In particular choosing
2p<1 gives the strict attainable compromise contrast. -/
@[clause "16.12" 25]
theorem result_16_12_25_L621 {p : ℝ} (hp : 0 < p) :
    ∃ C : ChoicePlan (9 / 10) compromiseZ compromiseNeed (3 / 10)
        1 1 (1 / 400) (1 / 10) p 3,
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (B : EquationGround Ω (PageFamily.Coord 7)) (hB : CompletedEquationGround B)
        (clock : ClockSource B C.clockRate C.clockLaw),
        C.PairedWorks B hB clock () (fun _ ↦ 0) compromiseMenu compromiseWinner := by
  obtain ⟨C⟩ := choice_plan_exists (A := 9 / 10) (σstar := 3 / 10) (Qu := 1)
    (δ := 1) (tol := 1 / 400) (bmin := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp 3 (by norm_num) compromiseZ compromiseNeed
    (by intro j i; fin_cases i <;> norm_num [compromiseZ])
    (by intro j i; fin_cases i <;> norm_num [compromiseNeed])
  refine ⟨C, ?_⟩
  intro Ω _ B hB clock
  apply C.paired_works B hB clock
  intro m
  apply C.menu_works B hB clock (by norm_num) () 0 (by norm_num) (compromiseMenu m)
    (by intro i; fin_cases i <;> norm_num [compromiseZ]) le_rfl (by simp)
    (by intro i; fin_cases i <;> norm_num [compromiseNeed])
    (by intro i; fin_cases i <;> norm_num [compromiseNeed])
    (compromiseWinner m) (compromise_margins m).1 (compromise_margins m).2

end
end MindFormal.A617Choice
