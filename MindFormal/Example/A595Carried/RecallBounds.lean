import MindFormal.Example.A595Carried.RecallStarts
import MindFormal.Example.A595Carried.InitialPool

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Recall
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 3))
  (hB : CompletedEquationGround B) (high : Bool) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experiment B hB high) ω

def WindowNoise : Prop := ∀ t ∈ Icc (0 : ℝ) horizon,∀ d : Billed 3,
  |(G).driver t.toNNReal (billedRow d)| ≤ allowance

theorem window_caps (hn : WindowNoise B hB high ω) :
    ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,
      (0 ≤ mindActivity ((G).state t) i ∧ mindActivity ((G).state t) i ≤ 1) ∧
      (0 ≤ mindTrace ((G).state t) i () ∧ mindTrace ((G).state t) i () ≤ 1) := by
  exact entered_caps parameters B hB horizon (world B) (preparation high) ω
    (by norm_num [allowance])
    (by intro i; fin_cases i <;> norm_num [preparation,initial,mindActivity,allowance])
    (by intro i; fin_cases i <;> norm_num [preparation,initial,mindTrace])
    (by norm_num [parameters,allowance]) (fun t ht i ↦ hn t ht (.inr i))

theorem window_rows (hn : WindowNoise B hB high ω)
    (hu : ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,(G).input t i ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) horizon,∀ i j,
      |mindRelation ((G).state t) i j-mindRelation (initial high) i j| ≤ rowAllowance := by
  have h := entered_row_enclosure parameters B hB horizon (world B) (preparation high) ω rfl
    (Xcap := 1) (Q := 5) (δ := rowAllowance) (b := allowance)
    (by norm_num [allowance]) (by norm_num [rowAllowance]) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [preparation,initial,mindActivity,allowance])
    (by intro i; fin_cases i <;> norm_num [preparation,initial,mindTrace])
    (by norm_num [parameters,allowance])
    (by intro i j; cases high <;> fin_cases i <;> fin_cases j <;>
        norm_num [preparation,initial,mindRelation,rowAllowance])
    (by intro t ht i; exact (hu t ht i).trans (by norm_num [parameters])) hn
    (by norm_num [roleQueryRate,roleLoss,parameters,horizon,allowance,rowAllowance])
  intro t ht i j
  exact (h t ht i j).trans (by
    have ht' := ht.2
    norm_num [roleQueryRate,roleLoss,parameters,horizon,allowance,rowAllowance] at ht' ⊢
    linarith)

theorem window_activity_change (hn : WindowNoise B hB high ω) :
    ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,
      |mindActivity ((G).state t) i-mindActivity (initial high) i| ≤
        (horizon : ℝ)+2*allowance := by
  intro t ht i
  have h := activity_short_change (G) rfl i ht.1 (by norm_num [allowance])
    (by rw [initial_state]; fin_cases i <;> norm_num [initial,mindActivity])
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans ht.2⟩ (.inr i))
  rw [initial_state] at h
  exact h.trans (by linarith [ht.2])

end
end MindFormal.A595Carried.Recall
