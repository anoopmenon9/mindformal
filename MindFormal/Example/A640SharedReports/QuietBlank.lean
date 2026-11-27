import MindFormal.Example.A640SharedReports.Preparation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

/-- A whole late blank interval is quiet. The cut is made on the actual
continuing trajectory, with every earlier action still in its clock. -/
theorem late_blank_quiet (hstart:R.start.val=0) (hH:prepareEnd≤H)
    (hxstart:∀ i,refX R 1 i≤3/25) (hrstart:∀ i,refR R 1 i≤3/25)
    (hwstart:∀ i j,|refW R 1 i j|≤11/1000000)
    (hu:∀ s∈Ioo (1:ℝ) prepareEnd,R.input s=0):
    ∀ s∈Icc (1+1/10000:ℝ) prepareEnd,∀ i,refX R s i<(1:ℝ)/10^12:=by
  intro s hs i
  have ht:s-1∈Icc (0:ℝ) (1/5000):=by
    dsimp only [prepareEnd] at hs
    constructor <;> linarith [hs.1,hs.2]
  have hb:=preparation_blank_activity R hstart hH hxstart hrstart hwstart hu (s-1) ht i
  simp only [add_sub_cancel] at hb
  have he:Real.exp (-1000000*(1-3*(1/50000))*(s-1))≤Real.exp (-99:ℝ):=
    Real.exp_le_exp.mpr (by linarith [hs.1])
  have hp:Real.exp (-99:ℝ)≤(2/5:ℝ)^99:=by
    have hh:Real.exp (-99:ℝ)=Real.exp (-1:ℝ)^99:=by
      rw [←Real.exp_nat_mul];norm_num
    rw [hh]
    exact pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper 99
  have hbound:=he.trans hp
  norm_num at hbound ⊢
  nlinarith

end
end MindFormal.A640SharedReports.Source
