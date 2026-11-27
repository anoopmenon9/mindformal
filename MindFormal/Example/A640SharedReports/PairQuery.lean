import MindFormal.Example.A640SharedReports.PairReports
import MindFormal.Example.A640SharedReports.QueryEnclosure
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
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0< epsilon} {hn:0< noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

/-- On every history the final word copies the selected actual labels,
including a wrong or absent label. This exact channel needs no good event. -/
theorem query_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ}
    (hs:s∈Icc A640SharedReports.Pair.queryEntry A640SharedReports.Pair.readTime):
    (reference L floor a ω).input s=queryWord (sentP (r:=r) ω 0) (sentQ (r:=r) ω 1):=by
  have hs0:0 ≤ s:=by
    have hp:0 ≤ A640SharedReports.Pair.queryEntry:=by
      norm_num [A640SharedReports.Pair.queryEntry,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
    exact hp.trans hs.1
  have hsH:s ≤ (deadline:ℝ):=hs.2.trans_eq (by
    change A640SharedReports.Pair.readTime=(100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
      A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry])
  rw [reference_input,actual_stream s.toNNReal deadline
    (Real.toNNReal_le_iff_le_coe.mpr hsH) ω,Real.coe_toNNReal s hs0]
  have hlate:A640SharedReports.Pair.exportEnd< s:=by
    have hxs:A640SharedReports.Pair.exportEnd+1/25000 ≤ s:=hs.1
    linarith
  have hp:A640SharedReports.Pair.pSent (actionPast s (r.records deadline ω 0 false).val) ↔
      A640SharedReports.Pair.pSent (r.records deadline ω 0 false).val:=
    Buffer.marked_past _ _ _ _ _ hlate
  have hq:A640SharedReports.Pair.qSent (actionPast s (r.records deadline ω 1 false).val) ↔
      A640SharedReports.Pair.qSent (r.records deadline ω 1 false).val:=
    Buffer.marked_past _ _ _ _ _ (by
      have hx:A640SharedReports.Pair.qEnd ≤ A640SharedReports.Pair.exportEnd:=by
        norm_num [A640SharedReports.Pair.qEnd,A640SharedReports.Pair.exportEnd]
      exact hx.trans_lt hlate)
  have h1:¬s<1:=by
    dsimp [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry] at hlate
    linarith
  have he:¬s< A640SharedReports.Pair.entry:=by
    dsimp [A640SharedReports.Pair.exportEnd] at hlate
    linarith
  have hx:¬s< A640SharedReports.Pair.exportEnd:=not_lt.mpr hlate.le
  have hqr:¬s< A640SharedReports.Pair.queryEntry:=not_lt.mpr hs.1
  funext i
  simp only [A640SharedReports.Pair.stream,h1,he,hx,hqr,ite_false,hp,hq,queryWord,sentP,sentQ]
  fin_cases i <;> norm_num

theorem query_entering (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) (i j:Fin 3):
    |refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j| ≤ 11/1000000:=by
  have hh:=abs_add_le
    (refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j-
      refW (reference L floor a ω) prepareEnd i j)
    (refW (reference L floor a ω) prepareEnd i j)
  rw [sub_add_cancel] at hh
  have he:=(entering L floor a ω).1 i j
  linarith [export_blank_retention L floor a ω i j]

/-- Every bank and activity continues to evolve during the query. -/
theorem query_closed (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refX (reference L floor a ω)
      (A640SharedReports.Pair.queryEntry+t) i| ≤ 1/5) ∧
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW (reference L floor a ω)
      (A640SharedReports.Pair.queryEntry+t) i j-
      refW (reference L floor a ω) A640SharedReports.Pair.queryEntry i j| ≤ queryWriteAllowance) ∧
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW (reference L floor a ω)
      (A640SharedReports.Pair.queryEntry+t) i j| ≤ 1/50000):=by
  have ha:0 ≤ A640SharedReports.Pair.queryEntry:=by
    norm_num [A640SharedReports.Pair.queryEntry,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hH:A640SharedReports.Pair.queryEntry+1/40000 ≤ (deadline:ℝ):=by
    change A640SharedReports.Pair.readTime ≤ (100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
      A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hx:∀ i,refX (reference L floor a ω) A640SharedReports.Pair.queryEntry i ≤ 1/5:=
    fun i ↦ ((final_quiet L floor a ω i).1.le.trans (by norm_num))
  have hr:∀ i,refR (reference L floor a ω) A640SharedReports.Pair.queryEntry i ≤ 1/5:=
    fun i ↦ ((final_quiet L floor a ω i).2.le.trans (by norm_num))
  have hu:∀ s∈Ioo A640SharedReports.Pair.queryEntry (A640SharedReports.Pair.queryEntry+1/40000),
      ∀ i,(reference L floor a ω).input s i ≤ 1/10:=by
    intro s hs i
    rw [query_input L floor a ω ⟨hs.1.le,hs.2.le⟩]
    exact (query_word_bounds _ _ i).2
  exact ⟨query_activity _ rfl ha hH hx hr (query_entering L floor a ω) hu,
    (query_write_closed _ rfl ha hH hx hr (query_entering L floor a ω) hu).2,
    query_pool _ rfl ha hH hx hr (query_entering L floor a ω) hu⟩

theorem query_bankA (L:r.Regulator) (a:Fin 2) (ω:Ω)
    {s:ℝ} (hs:s∈Icc A640SharedReports.Pair.queryEntry A640SharedReports.Pair.readTime) (i j:Fin 3):
    |refW (reference L false a ω) s i j-1/100000| ≤ pairBankAllowance:=by
  have hsr:s ≤ A640SharedReports.Pair.queryEntry+1/40000:=hs.2
  have hc:=(query_closed L false a ω).2.1 (s-A640SharedReports.Pair.queryEntry)
    ⟨by linarith [hs.1],by linarith [hsr]⟩ i j
  simp only [add_sub_cancel] at hc
  have hp:=(preparationA L a ω).1 i j
  have hb:=export_blank_retention L false a ω i j
  have hh:=abs_sub_le (refW (reference L false a ω) s i j)
    (refW (reference L false a ω) A640SharedReports.Pair.queryEntry i j)
    (refW (reference L false a ω) prepareEnd i j)
  have hh':=abs_sub_le (refW (reference L false a ω) s i j)
    (refW (reference L false a ω) prepareEnd i j) (1/100000)
  unfold pairBankAllowance
  linarith

end
end MindFormal.A640SharedReports.Source.Pair
