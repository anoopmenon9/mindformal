import MindFormal.Example.A640SharedReports.PairRead

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The full high-floor h share is below g even at the loose printed
bank cap. This is a moving-pool calculation, not a frozen target. -/
theorem high_floor_h_zero (u x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ)
    (hu:u 2=0) (hx:∀ i,|x i| ≤ 9/1000) (hw:∀ i j,|W i j| ≤ 3/100000):
    fullTarget 12 u x W 2=0:=by
  have hs:(∑ j,W 2 j*x j) ≤ 3*(3/100000)*(9/1000):=by
    calc
      _ ≤ ∑ j,|W 2 j*x j|:=Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ _j:Fin 3,(3/100000)*(9/1000):=Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw 2 j) (hx j) (abs_nonneg _) (by norm_num)
      _ = _:=by simp;ring
  have hz:fullInputs u x W 2 ≤ 3*(3/100000)*(9/1000):=by
    unfold fullInputs
    rw [hu,zero_add]
    exact max_le hs (by norm_num)
  have hp:(12:ℝ) ≤ pool 12 (fullInputs u x W):=by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  have hd:=div_le_div₀ (by norm_num : (0:ℝ) ≤ 3*(3/100000)*(9/1000)) hz
    (by norm_num : (0:ℝ)<12) hp
  change max (fullInputs u x W 2/pool 12 (fullInputs u x W)-1/10000000) 0=0
  apply max_eq_right_iff.mpr
  linarith

namespace Pair
variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0< epsilon} {hn:0< noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem query_capsB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (1/40000),∀ i,
      |refX (reference L true a ω) (A640SharedReports.Pair.queryEntry+t) i| ≤ 9/1000:=by
  apply ref_query_activity_cap (reference L true a ω) rfl
    (by norm_num [A640SharedReports.Pair.queryEntry,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry])
    (by norm_num) (by
      change A640SharedReports.Pair.readTime ≤ (100028/100000:ℝ)
      norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
        A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry])
    (K:=1/50000) (E:=1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (final_quiet L true a ω i).1.le.trans (by norm_num))
    (by
      intro s hs i
      rw [query_input L true a ω ⟨hs.1.le,hs.2.le⟩]
      exact (query_word_bounds _ _ i).2)
  intro s hs i j
  have hsr:s ≤ A640SharedReports.Pair.queryEntry+1/40000:=hs.2.le
  have hh:=(query_closed L true a ω).2.2 (s-A640SharedReports.Pair.queryEntry)
    ⟨by linarith [hs.1],by linarith [hsr]⟩ i j
  simpa only [add_sub_cancel] using hh

theorem reference_readB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    refX (reference L true a ω) A640SharedReports.Pair.readTime 2<(1:ℝ)/10^12:=by
  let R:=reference L true a ω
  have ha:0 ≤ A640SharedReports.Pair.queryEntry:=by
    norm_num [A640SharedReports.Pair.queryEntry,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hH:A640SharedReports.Pair.readTime ≤ (deadline:ℝ):=by
    change A640SharedReports.Pair.readTime ≤ (100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
      A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have ht0:A640SharedReports.Pair.queryEntry ≤ A640SharedReports.Pair.readTime:=by
    change A640SharedReports.Pair.queryEntry ≤ A640SharedReports.Pair.queryEntry+1/40000
    linarith
  have hb:refX R A640SharedReports.Pair.readTime 2 ≤
      referenceActivity 1000000 0 (refX R A640SharedReports.Pair.queryEntry 2)
        (A640SharedReports.Pair.readTime-A640SharedReports.Pair.queryEntry):=by
    apply (learningReference_activity_bounds R 2 ha ht0 hH).2
    intro s hs
    rw [ref_full_target]
    change fullTarget 12 (R.input s) (refX R s) (refW R s) 2 ≤ 0
    have hs':s∈Icc A640SharedReports.Pair.queryEntry A640SharedReports.Pair.readTime:=⟨hs.1.le,hs.2⟩
    have hsr:s ≤ A640SharedReports.Pair.queryEntry+1/40000:=hs.2
    have hzero:fullTarget 12 (R.input s) (refX R s) (refW R s) 2=0:=by
      apply high_floor_h_zero
      · rw [query_input L true a ω hs']
        norm_num [queryWord]
      · have hc:=query_capsB L a ω (s-A640SharedReports.Pair.queryEntry)
          ⟨by linarith [hs.1],by linarith [hsr]⟩
        simpa only [add_sub_cancel] using hc
      · have hc:=(query_closed L true a ω).2.2 (s-A640SharedReports.Pair.queryEntry)
          ⟨by linarith [hs.1],by linarith [hsr]⟩
        intro i j
        have hh:=hc i j
        simp only [add_sub_cancel] at hh
        exact hh.trans (by norm_num)
    exact hzero.le
  have he:Real.exp (-1000000*(A640SharedReports.Pair.readTime-A640SharedReports.Pair.queryEntry)) ≤ 1:=
    Real.exp_le_one_iff.mpr (by linarith)
  have hn:=ref_activity_nonnegative R A640SharedReports.Pair.queryEntry 2
  unfold referenceActivity at hb
  have hh:=mul_le_mul_of_nonneg_left he hn
  linarith [(final_quiet L true a ω 2).1]

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω)
include C

theorem native_readB (ha:floors 0=true):
    mindActivity (r.path 0 deadline ω) 2<87/100000000 ∧ useBit (r:=r) ω=false:=by
  have hr:=reference_readB L 0 ω
  have hc:=C.activity_error 0 true ha
  have hh:mindActivity (r.path 0 deadline ω) 2<87/100000000:=by
    norm_num at hr
    linarith [(abs_le.mp hc).2]
  refine ⟨hh,?_⟩
  simp only [useBit,decide_eq_false_iff_not]
  linarith

end Certified
end Pair
end
end MindFormal.A640SharedReports.Source
