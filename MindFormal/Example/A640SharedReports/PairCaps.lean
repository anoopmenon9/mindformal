import MindFormal.Example.A640SharedReports.PairEarly

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem scalar_cap {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)
    (i:Fin 3) {a h C:ℝ} (ha:0 ≤ a) (hH:a+h ≤ H)
    (hx:refX R a i ≤ C) (hT:∀ s∈Ioo a (a+h),R.target i s ≤ C):
    ∀ t∈Icc 0 h,refX R (a+t) i ≤ C:=by
  intro t ht
  rw [ref_activity_from R i ha ht.1 (by linarith [ht.2])]
  have hi:=ref_target_shift_integrable R i ha ht.1 (by linarith [ht.2])
  have hb:=expConv_mono_open (comparisonData floor).activity.ν_pos ht.1 hx
    _ (fun _ ↦ C) hi intervalIntegrable_const
    (fun s hs ↦ hT (a+s) ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩)
  have he:expConv (comparisonData floor).activity.ν C (fun _ ↦ C) t=C:=by
    rw [RedundantPrice.convolution_held (comparisonData floor).activity.ν_pos]
    simp only [RedundantPrice.held]
    ring
  exact hb.trans_eq he

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem export_cap (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) (i:Fin 3) {C:ℝ}
    (hC:(1:ℝ)/10^12 ≤ C) (hT:∀ q,exportTarget floor P Q q i ≤ C-1/2500):
    ∀ t∈Icc (0:ℝ) (3/200000),refX (reference L floor a ω) (prepareEnd+t) i ≤ C:=by
  apply scalar_cap (reference L floor a ω) i (by norm_num [prepareEnd])
    (by change prepareEnd+3/200000 ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (((entering L floor a ω).2 i).1.le.trans hC)
  intro s hs
  have hs':s∈Ioo prepareEnd A640SharedReports.Pair.exportEnd:=hs
  obtain ⟨q,hu⟩:=export_input L floor a ω hs'
  have he:=export_error L floor a ω hs' hu i
  linarith [(abs_le.mp he).2,hT q]

theorem export_caps (L:r.Regulator) (a:Fin 2) (ω:Ω):
    (∀ t∈Icc (0:ℝ) (3/200000),refX (reference L false a ω) (prepareEnd+t) 1 ≤ 751/1000) ∧
    (P=false → ∀ t∈Icc (0:ℝ) (3/200000),
      refX (reference L false a ω) (prepareEnd+t) 0 ≤ 401/1000000) ∧
    (∀ t∈Icc (0:ℝ) (3/200000),refX (reference L true a ω) (prepareEnd+t) 0 ≤ 78/1000) ∧
    (Q=false → ∀ t∈Icc (0:ℝ) (3/200000),
      refX (reference L true a ω) (prepareEnd+t) 1 ≤ 144/1000):=by
  refine ⟨?_,?_,?_,?_⟩
  · apply export_cap L false a ω 1 (by norm_num)
    intro q
    linarith [(export_target_table P Q q).2.2.1]
  · intro hP
    apply export_cap L false a ω 0 (by norm_num)
    intro q
    rw [(export_target_table P Q q).2.2.2.1 hP]
    norm_num
  · apply export_cap L true a ω 0 (by norm_num)
    intro q
    linarith [(export_target_table P Q q).2.2.2.2.2.2.1]
  · intro hQ
    apply export_cap L true a ω 1 (by norm_num)
    intro q
    have hb:exportTarget true P Q q 1 ≤ 1/7:=by
      rw [hQ]
      cases P <;> cases q <;> norm_num [exportTarget,normalizedTarget,pool,
        A640SharedReports.Pair.exportWord,Fin.sum_univ_three]
    linarith

end
end MindFormal.A640SharedReports.Source.Pair
