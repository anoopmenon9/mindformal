import MindFormal.Example.A640SharedReports.NativePair
import MindFormal.Example.A640SharedReports.HeldStage
import MindFormal.Example.A640SharedReports.QueryCaps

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

theorem preparationA (L:r.Regulator) (a:Fin 2) (ω:Ω):
    (∀ i j,|refW (reference L false a ω) prepareEnd i j-1/100000| ≤ 6/1000000000) ∧
    (∀ i,refX (reference L false a ω) prepareEnd i<(1:ℝ)/10^12 ∧
      refR (reference L false a ω) prepareEnd i<(1:ℝ)/10^12):=by
  exact acquired_preparation (reference L false a ω) rfl
    (by change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (fun _ ht ↦ training_input L false a ω ht) (fun _ ht ↦ blank_input L false a ω ht)

theorem preparationB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    (∀ t∈Icc (0:ℝ) 1,∀ i j,0 ≤ refW (reference L true a ω) t i j ∧
      |refW (reference L true a ω) t i j| ≤ 8/10000000) ∧
    (∀ i j,|refW (reference L true a ω) prepareEnd i j| ≤ 802/1000000000) ∧
    (∀ i,refX (reference L true a ω) prepareEnd i<(1:ℝ)/10^12 ∧
      refR (reference L true a ω) prepareEnd i<(1:ℝ)/10^12):=by
  exact b_acquired_preparation (reference L true a ω) rfl
    (by change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (fun _ ht ↦ training_input L true a ω ht) (fun _ ht ↦ blank_input L true a ω ht)

theorem entering (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    (∀ i j,|refW (reference L floor a ω) prepareEnd i j| ≤ 101/10000000) ∧
    (∀ i,refX (reference L floor a ω) prepareEnd i<(1:ℝ)/10^12 ∧
      refR (reference L floor a ω) prepareEnd i<(1:ℝ)/10^12):=by
  cases floor
  · refine ⟨?_,(preparationA L a ω).2⟩
    intro i j
    have hh:=abs_add_le (refW (reference L false a ω) prepareEnd i j-1/100000) (1/100000:ℝ)
    rw [sub_add_cancel] at hh
    norm_num at hh
    linarith [(preparationA L a ω).1 i j]
  · exact ⟨fun i j ↦ ((preparationB L a ω).2.1 i j).trans (by norm_num),
      (preparationB L a ω).2.2⟩

theorem export_change (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (3/200000),∀ i j,
      |refW (reference L floor a ω) (prepareEnd+t) i j-
        refW (reference L floor a ω) prepareEnd i j| ≤ stageWriteAllowance (3/200000) 3:=by
  exact (short_write_closed (reference L floor a ω) rfl (by norm_num [prepareEnd])
    (by norm_num) (by change prepareEnd+3/200000 ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (by norm_num) (by norm_num [stageWriteAllowance])
    (fun i j ↦ ((entering L floor a ω).1 i j).trans (by norm_num))
    (fun s _ i ↦ input_bound s.toNNReal ω a i)).2

theorem export_bank (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ s∈Icc prepareEnd A640SharedReports.Pair.exportEnd,∀ i j,
      |refW (reference L floor a ω) s i j| ≤ 11/1000000:=by
  intro s hs i j
  have hd:=export_change L floor a ω (s-prepareEnd)
    ⟨by linarith [hs.1],by
      have hse:s ≤ prepareEnd+3/200000:=hs.2
      linarith⟩ i j
  simp only [add_sub_cancel] at hd
  have hh:=abs_add_le (refW (reference L floor a ω) s i j-
    refW (reference L floor a ω) prepareEnd i j) (refW (reference L floor a ω) prepareEnd i j)
  rw [sub_add_cancel] at hh
  norm_num [stageWriteAllowance] at hd
  linarith [(entering L floor a ω).1 i j]

theorem export_blank_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ}
    (hs:s∈Ioo A640SharedReports.Pair.exportEnd A640SharedReports.Pair.queryEntry):
    (reference L floor a ω).input s=0:=by
  rw [reference_input,actual_stream s.toNNReal s.toNNReal le_rfl ω]
  have hs0:0 ≤ s:=by
    have hp:0 ≤ A640SharedReports.Pair.exportEnd:=by
      norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
    linarith [hs.1]
  rw [Real.coe_toNNReal s hs0]
  have h1:¬s<1:=by
    dsimp [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry] at hs;linarith [hs.1]
  have he:¬s<A640SharedReports.Pair.entry:=by
    dsimp [A640SharedReports.Pair.exportEnd] at hs;linarith [hs.1]
  have hx:¬s<A640SharedReports.Pair.exportEnd:=not_lt.mpr hs.1.le
  funext i
  simp only [A640SharedReports.Pair.stream,h1,he,hx,hs.2,ite_false,ite_true,Pi.zero_apply]

theorem blank_change (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (1/25000),∀ i j,
      |refW (reference L floor a ω) (A640SharedReports.Pair.exportEnd+t) i j-
        refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j|
        ≤ stageWriteAllowance (1/25000) 0:=by
  exact (short_write_closed (reference L floor a ω) rfl
    (by norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]) (by norm_num)
    (by change A640SharedReports.Pair.exportEnd+1/25000 ≤ (100028/100000:ℝ)
        norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry])
    (by norm_num) (by norm_num [stageWriteAllowance])
    (export_bank L floor a ω _ ⟨by
      norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry,prepareEnd],le_rfl⟩)
    (fun s hs i ↦ by rw [export_blank_input L floor a ω hs];rfl)).2

theorem export_blank_retention (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) (i j:Fin 3):
    |refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j-
      refW (reference L floor a ω) prepareEnd i j|<413/10000000000:=by
  have he:=export_change L floor a ω (3/200000) ⟨by norm_num,le_rfl⟩ i j
  have hb:=blank_change L floor a ω (1/25000) ⟨by norm_num,le_rfl⟩ i j
  have hh:=abs_sub_le (refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j)
    (refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j)
    (refW (reference L floor a ω) prepareEnd i j)
  change |refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j-
    refW (reference L floor a ω) prepareEnd i j| ≤ _ at he
  change |refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j-
    refW (reference L floor a ω) A640SharedReports.Pair.exportEnd i j| ≤ _ at hb
  norm_num [stageWriteAllowance] at he hb
  linarith

end
end MindFormal.A640SharedReports.Source.Pair
