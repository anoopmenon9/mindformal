import MindFormal.Example.A640SharedReports.PairBounds
import MindFormal.Example.A640SharedReports.QuietBlank

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem training_end (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    (∀ i,refX (reference L floor a ω) 1 i ≤ 3/25 ∧ refR (reference L floor a ω) 1 i ≤ 3/25) ∧
    (∀ i j,|refW (reference L floor a ω) 1 i j| ≤ 11/1000000):=by
  have hH:(1:ℝ) ≤ deadline:=by change (1:ℝ) ≤ 100028/100000;norm_num
  cases floor
  · let R:=reference L false a ω
    have bank:=acquisition_training R rfl hH (fun s hs ↦ training_input L false a ω hs)
    have bounds:=stopped_training_bounds R rfl hH (fun s hs ↦ training_input L false a ω hs)
      (t:=1) ⟨by norm_num,le_rfl⟩ (fun s hs i j ↦ (bank.1 s hs i j).le)
    refine ⟨fun i ↦ ⟨(le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).1,
      (le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).2⟩,?_⟩
    intro i j
    have hh:=abs_add_le (refW R 1 i j-1/100000) (1/100000:ℝ)
    rw [sub_add_cancel] at hh
    norm_num at hh
    linarith [bank.2.2 i j]
  · let R:=reference L true a ω
    have bank:=b_training_bank R rfl hH (fun s hs ↦ training_input L true a ω hs)
    have bounds:=stopped_b_training R rfl hH (fun s hs ↦ training_input L true a ω hs)
      (t:=1) ⟨by norm_num,le_rfl⟩ (fun s hs i j ↦ (bank.1 s hs i j).le)
    exact ⟨fun i ↦ ⟨((le_abs_self _).trans (bounds 1 ⟨by norm_num,le_rfl⟩ i).1).trans (by norm_num),
      ((le_abs_self _).trans (bounds 1 ⟨by norm_num,le_rfl⟩ i).2).trans (by norm_num)⟩,
      fun i j ↦ (bank.2 1 ⟨by norm_num,le_rfl⟩ i j).trans (by norm_num)⟩

theorem quiet_before (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ s∈Icc (1+1/10000:ℝ) prepareEnd,∀ i,refX (reference L floor a ω) s i<(1:ℝ)/10^12:=by
  exact late_blank_quiet (reference L floor a ω) rfl
    (by change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (fun i ↦ (training_end L floor a ω).1 i |>.1)
    (fun i ↦ (training_end L floor a ω).1 i |>.2)
    (training_end L floor a ω).2 (fun s hs ↦ blank_input L floor a ω hs)

theorem blank_bank (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ s∈Icc A640SharedReports.Pair.exportEnd A640SharedReports.Pair.queryEntry,∀ i j,
      |refW (reference L floor a ω) s i j| ≤ 3/100000:=by
  intro s hs i j
  have hd:=blank_change L floor a ω (s-A640SharedReports.Pair.exportEnd)
    ⟨by linarith [hs.1],by have hse:s ≤ A640SharedReports.Pair.exportEnd+1/25000:=hs.2;linarith⟩ i j
  simp only [add_sub_cancel] at hd
  have hh:=abs_add_le (refW (reference L floor a ω) s i j-
    refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j)
    (refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j)
  rw [sub_add_cancel] at hh
  have hw:=export_bank L floor a ω _ ⟨by
    norm_num [prepareEnd,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry],le_rfl⟩ i j
  norm_num [stageWriteAllowance] at hd
  linarith

theorem final_quiet (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ i,refX (reference L floor a ω) A640SharedReports.Pair.queryEntry i<(1:ℝ)/10^12 ∧
      refR (reference L floor a ω) A640SharedReports.Pair.queryEntry i<(1:ℝ)/10^12:=by
  let R:=reference L floor a ω
  have ha:0 ≤ A640SharedReports.Pair.exportEnd:=by
    norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hH:A640SharedReports.Pair.exportEnd+1/25000 ≤ (deadline:ℝ):=by
    change A640SharedReports.Pair.exportEnd+1/25000 ≤ (100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hs:A640SharedReports.Pair.exportEnd∈Icc (0:ℝ) deadline:=⟨ha,by linarith⟩
  have hx:=ref_blank_activity R (X:=1) (K:=3/100000) ha (by norm_num) hH
    (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (le_abs_self _).trans (ref_activity_unit R rfl hs i))
    (fun s ht ↦ export_blank_input L floor a ω ht)
    (fun s ht ↦ blank_bank L floor a ω s ⟨ht.1.le,ht.2.le⟩)
  have hr:=ref_blank_trace R rfl (X:=1) (K:=3/100000) ha (by norm_num) hH
    (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (le_abs_self _).trans (ref_activity_unit R rfl hs i))
    (fun i ↦ (le_abs_self _).trans (ref_trace_unit R rfl hs i))
    (fun s ht ↦ export_blank_input L floor a ω ht)
    (fun s ht ↦ blank_bank L floor a ω s ⟨ht.1.le,ht.2.le⟩)
  have he:Real.exp (-1000000*(1-3*(3/100000))*(1/25000:ℝ)) ≤ (2/5:ℝ)^39:=by
    have hle:Real.exp (-1000000*(1-3*(3/100000))*(1/25000:ℝ)) ≤ Real.exp (-39:ℝ):=
      Real.exp_le_exp.mpr (by norm_num)
    have heq:Real.exp (-39:ℝ)=Real.exp (-1:ℝ)^39:=by rw [←Real.exp_nat_mul];norm_num
    rw [heq] at hle
    exact hle.trans (pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper 39)
  intro i
  have hxi:=hx (1/25000) ⟨by norm_num,le_rfl⟩ i
  have hri:=hr (1/25000) ⟨by norm_num,le_rfl⟩ i
  change refX R A640SharedReports.Pair.queryEntry i ≤ _ at hxi
  change refR R A640SharedReports.Pair.queryEntry i ≤ _ at hri
  norm_num at hxi hri he ⊢
  constructor <;> nlinarith

end
end MindFormal.A640SharedReports.Source.Pair
