import MindFormal.Example.A595Carried.NonidentificationCurve
import MindFormal.Example.A595Carried.NonidentificationMechanisms
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory Filter Nonidentification
open scoped NNReal Topology

/-- 12.30.3. P: any positive independent original innovation scale and
completed finite Brownian ground. H: no favorable event or future state is
data. C: the source's exact three-content instance, nonconstant surprise
gain, bounded value-sensitive drive, two unequal III rates and distinct Y/O
reads are admitted. Two preparations share W, x, r, primary values, initial
release clocks, input rule, pairing count and delay data; only one output
value differs. Their output scores are 6/5 and -4/5, their full residual
vectors are (1/5,1/10) and (2/5,1/10), and both natively focus the output at
zero. The first preparation actually acts at zero and receives its act's
returned input. The other's actual act probability tends to zero on shrinking
windows; hence their curves differ on a positive finite window despite the
same reduced summaries and conditional stream rule. All original noise,
both II writers, III, D4 and the activity floor remain; no arbitrary-C1
closed-form impossibility is asserted. Supplied proof steps: none. -/
@[clause "12.30" 3]
theorem result_12_30_3_L598 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    {ε : ℝ} (hε : 0<ε) :
    InstanceAdmission (mind ε) ∧
    (experiment B hB ε hε true).mind=(experiment B hB ε hε false).mind ∧
    (experiment B hB ε hε true).world.world=(experiment B hB ε hε false).world.world ∧
    (∀ i j,mindRelation (initial true).val i j=mindRelation (initial false).val i j) ∧
    (∀ i,mindActivity (initial true).val i=mindActivity (initial false).val i) ∧
    (∀ i l,mindTrace (initial true).val i l=mindTrace (initial false).val i l) ∧
    (∀ i b t,i≠0 → mindValue (initial true).val i b t=mindValue (initial false).val i b t) ∧
    mindValue (initial true).val 0 0 ()=1 ∧ mindValue (initial false).val 0 0 ()=0 ∧
    ((mind ε).reads.output (physicalReadState 0 (initial true))=6/5) ∧
    ((mind ε).reads.output (physicalReadState 0 (initial false))= -4/5) ∧
    (assembledResidual (mind ε).drift ![1/5,2/5,3/10] (initial true).val ()=![1/5,1/10] ∧
      assembledResidual (mind ε).drift ![1/5,2/5,3/10] (initial false).val ()=![2/5,1/10]) ∧
    (mind ε).gain 0<(mind ε).gain (fun _ _ ↦ 1) ∧
    (∀ high : Bool,∀ ω,
      ((((experiment B hB ε hε high).supportHistory ω).native 1 true).search 0).event=some (0,0)) ∧
    (∀ H : ℝ,0≤H → B.μ.real (act B hB hε true H)=1) ∧
    Tendsto (fun k : ℕ ↦ B.μ.real (act B hB hε false (1/(k+1:ℝ)))) atTop (𝓝 0) ∧
    (∃ H : ℝ,0<H ∧ H≤1 ∧ B.μ.real (act B hB hε false H)<1/2 ∧
      B.μ.real (act B hB hε true H)=1) ∧
    (∀ᵐ ω ∂B.μ,∀ t ∈ Ioc (0:ℝ) (1/5),
      ((experiment B hB ε hε true).supportHistory ω).input t=![1/5,1/5,1/10]) := by
  obtain ⟨hw,hx,hr,hv,hhi,hlo,_⟩ := matching_coordinates
  refine ⟨admitted hε,rfl,rfl,hw,hx,hr,hv,hhi,hlo,
    (initial_scores (ε := ε) true).2.1,(initial_scores (ε := ε) true).2.2,
    surprise ε,moving_gain ε,?_,fun _ hH ↦ strong_curve B hB hε hH,
    weak_curve B hB hε,unequal_curves B hB hε,strong_return B hB hε⟩
  exact fun high ω ↦ initial_focus B hB hε high ω 1 (by norm_num)

end
end MindFormal.A595Carried
