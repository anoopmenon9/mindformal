import MindFormal.Example.A640SharedReports.PairQuery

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

def useBit (ω:Ω):Bool:=decide (1/1000000 ≤ mindActivity (r.path 0 deadline ω) 2)

theorem reference_readA (L:r.Regulator) (a:Fin 2) (ω:Ω):
    ((sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=true →
      115/100000000< refX (reference L false a ω) A640SharedReports.Pair.readTime 2) ∧
    ((sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=false →
      refX (reference L false a ω) A640SharedReports.Pair.readTime 2<86/100000000):=by
  have ha:0 ≤ A640SharedReports.Pair.queryEntry:=by
    norm_num [A640SharedReports.Pair.queryEntry,A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hH:A640SharedReports.Pair.queryEntry+1/40000 ≤ (deadline:ℝ):=by
    change A640SharedReports.Pair.readTime ≤ (100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
      A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hh:=ref_conjunction_read (reference L false a ω) ha (by norm_num) hH (by norm_num)
    (sentP (r:=r) ω 0) (sentQ (r:=r) ω 1)
    (fun i ↦ ((final_quiet L false a ω i).1.le.trans (by norm_num)))
    (fun s hs ↦ query_input L false a ω ⟨hs.1.le,hs.2.le⟩)
    (by
      intro s hs i
      have hsr:s ≤ A640SharedReports.Pair.queryEntry+1/40000:=hs.2.le
      have hc:=(query_closed L false a ω).1 (s-A640SharedReports.Pair.queryEntry)
        ⟨by linarith [hs.1],by linarith [hsr]⟩ i
      simpa only [add_sub_cancel] using hc)
    (fun s hs i j ↦ query_bankA L a ω ⟨hs.1.le,hs.2.le⟩ i j)
  exact hh.2

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000)
include C

theorem activity_error (a:Fin 2) (floor:Bool) (hf:floors a=floor):
    |mindActivity (r.path a deadline ω) 2-
      refX (reference L floor a ω) A640SharedReports.Pair.readTime 2| ≤ 1/200000000:=by
  have htt:A640SharedReports.Pair.readTime.toNNReal=deadline:=by
    ext
    rw [Real.coe_toNNReal _ (by
      norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
        A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry])]
    change A640SharedReports.Pair.readTime=(100028/100000:ℝ)
    norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
      A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
  have hc:=C.error_at a floor hf (t:=A640SharedReports.Pair.readTime) ⟨by
      norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
        A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry],by
      change A640SharedReports.Pair.readTime ≤ (100028/100000:ℝ)
      norm_num [A640SharedReports.Pair.readTime,A640SharedReports.Pair.queryEntry,
        A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]⟩
  have hh:=(norm_le_pi_norm (r.path a A640SharedReports.Pair.readTime.toNNReal ω-
    refState (reference L floor a ω) A640SharedReports.Pair.readTime) (.inr (.inl 2))).trans hc
  rw [htt] at hh
  exact hh

include he1

theorem native_readA (ha:floors 0=false):
    ((sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=true →
      114/100000000< mindActivity (r.path 0 deadline ω) 2) ∧
    ((sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=false →
      mindActivity (r.path 0 deadline ω) 2<87/100000000) ∧
    useBit (r:=r) ω=(sentP (r:=r) ω 0 && sentQ (r:=r) ω 1):=by
  have hr:=reference_readA L 0 ω
  have hc:=C.activity_error 0 false ha
  have ht:(sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=true →
      114/100000000< mindActivity (r.path 0 deadline ω) 2:=by
    intro h;linarith [(abs_le.mp hc).1,hr.1 h]
  have hf:(sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=false →
      mindActivity (r.path 0 deadline ω) 2<87/100000000:=by
    intro h;linarith [(abs_le.mp hc).2,hr.2 h]
  refine ⟨ht,hf,?_⟩
  by_cases hh:(sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=true
  · have hu:useBit (r:=r) ω=true:=by
      simp only [useBit,decide_eq_true_eq]
      linarith [ht hh]
    exact hu.trans hh.symm
  · have hh0:(sentP (r:=r) ω 0 && sentQ (r:=r) ω 1)=false:=Bool.eq_false_iff.mpr hh
    have hu:useBit (r:=r) ω=false:=by
      simp only [useBit,decide_eq_false_iff_not]
      linarith [hf hh0]
    exact hu.trans hh0.symm

end Certified
end
end MindFormal.A640SharedReports.Source.Pair
