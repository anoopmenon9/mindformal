import MindFormal.Example.A640SharedReports.BlankClosure
import MindFormal.Example.A640SharedReports.PositiveTraining
import MindFormal.Tools.A640SharedReports.DecayNumerics

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def prepareEnd:ℝ:=1+1/5000

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem preparation_clears (hstart:R.start.val=0) (hH:prepareEnd≤H)
    (hxstart:∀ i,refX R 1 i≤3/25) (hrstart:∀ i,refR R 1 i≤3/25)
    (hWstart:∀ i j,|refW R 1 i j|≤11/1000000)
    (hu:∀ s∈Ioo (1:ℝ) prepareEnd,R.input s=0):
    ∀ i,refX R prepareEnd i<(1:ℝ)/10^12 ∧ refR R prepareEnd i<(1:ℝ)/10^12:=by
  have hx:=preparation_blank_activity R hstart hH hxstart hrstart hWstart hu
    (1/5000) ⟨by norm_num,le_rfl⟩
  have hr:=preparation_blank_trace R hstart hH hxstart hrstart hWstart hu
    (1/5000) ⟨by norm_num,le_rfl⟩
  intro i
  have hn:0≤Real.exp (-1000000*(1-3*(1/50000))*(1/5000)):= (Real.exp_pos _).le
  change refX R (1+1/5000) i<(1:ℝ)/10^12 ∧ refR R (1+1/5000) i<(1:ℝ)/10^12
  constructor
  · nlinarith [hx i,preparation_decay_numeric]
  · exact (hr i).trans_lt preparation_decay_numeric

section Lower
variable {H:ℝ≥0} (R:LearningReference (comparisonData false) H)
  (hstart:R.start.val=0) (hH:prepareEnd≤H)
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
  (hblank:∀ s∈Ioo (1:ℝ) prepareEnd,R.input s=0)
include hstart hH hu hblank

/-- The lower-floor bank at the actual query entry, with the blank's full
II write included in the printed six-nanounit acquisition allowance. -/
theorem acquired_preparation:
    (∀ i j,|refW R prepareEnd i j-1/100000|≤6/1000000000) ∧
    (∀ i,refX R prepareEnd i<(1:ℝ)/10^12 ∧ refR R prepareEnd i<(1:ℝ)/10^12):=by
  have hH1:1≤(H:ℝ):=by dsimp [prepareEnd] at hH;linarith
  have bank:=acquisition_training R hstart hH1 hu
  have bounds:=stopped_training_bounds R hstart hH1 hu (t:=1) ⟨by norm_num,le_rfl⟩
    (fun s hs i j ↦ (bank.1 s hs i j).le)
  have hx:∀ i,refX R 1 i≤3/25:=fun i ↦ (le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).1
  have hr:∀ i,refR R 1 i≤3/25:=fun i ↦ (le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).2
  have hw:∀ i j,|refW R 1 i j|≤11/1000000:=by
    intro i j
    have hh:=abs_add_le (refW R 1 i j-1/100000) (1/100000:ℝ)
    rw [sub_add_cancel] at hh
    norm_num at hh
    linarith [bank.2.2 i j]
  refine ⟨?_,preparation_clears R hstart hH hx hr hw hblank⟩
  have hc:=preparation_blank_closed R hstart hH hx hr hw hblank
  intro i j
  have hh:=abs_add_le (refW R prepareEnd i j-refW R 1 i j)
    (refW R 1 i j-1/100000)
  rw [sub_add_sub_cancel] at hh
  have hd:=hc.2 (1/5000) ⟨by norm_num,le_rfl⟩ i j
  change |refW R prepareEnd i j-refW R 1 i j|≤1187/1000000000000 at hd
  linarith [bank.2.2 i j]

end Lower

section Higher
variable {H:ℝ≥0} (R:LearningReference (comparisonData true) H)
  (hstart:R.start.val=0) (hH:prepareEnd≤H)
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
  (hblank:∀ s∈Ioo (1:ℝ) prepareEnd,R.input s=0)
include hstart hH hu hblank

theorem b_acquired_preparation:
    (∀ t∈Icc (0:ℝ) 1,∀ i j,0≤refW R t i j ∧ |refW R t i j|≤8/10000000) ∧
    (∀ i j,|refW R prepareEnd i j|≤802/1000000000) ∧
    (∀ i,refX R prepareEnd i<(1:ℝ)/10^12 ∧ refR R prepareEnd i<(1:ℝ)/10^12):=by
  have hH1:1≤(H:ℝ):=by dsimp [prepareEnd] at hH;linarith
  have bank:=b_training_bank R hstart hH1 hu
  have bounds:=stopped_b_training R hstart hH1 hu (t:=1) ⟨by norm_num,le_rfl⟩
    (fun s hs i j ↦ (bank.1 s hs i j).le)
  have hx:∀ i,refX R 1 i≤3/25:=fun i ↦
    ((le_abs_self _).trans (bounds 1 ⟨by norm_num,le_rfl⟩ i).1).trans (by norm_num)
  have hr:∀ i,refR R 1 i≤3/25:=fun i ↦
    ((le_abs_self _).trans (bounds 1 ⟨by norm_num,le_rfl⟩ i).2).trans (by norm_num)
  have hw:∀ i j,|refW R 1 i j|≤11/1000000:=fun i j ↦
    (bank.2 1 ⟨by norm_num,le_rfl⟩ i j).trans (by norm_num)
  refine ⟨fun t ht i j ↦ ⟨b_training_nonnegative R hstart hH1 hu ht i j,bank.2 t ht i j⟩,
    ?_,preparation_clears R hstart hH hx hr hw hblank⟩
  have hc:=preparation_blank_closed R hstart hH hx hr hw hblank
  intro i j
  have hh:=abs_add_le (refW R prepareEnd i j-refW R 1 i j) (refW R 1 i j)
  rw [sub_add_cancel] at hh
  have hd:=hc.2 (1/5000) ⟨by norm_num,le_rfl⟩ i j
  change |refW R prepareEnd i j-refW R 1 i j|≤1187/1000000000000 at hd
  linarith [bank.2 1 ⟨by norm_num,le_rfl⟩ i j]

end Higher

end
end MindFormal.A640SharedReports.Source
