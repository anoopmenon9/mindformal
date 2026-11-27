import MindFormal.Example.A640SharedReports.LocalCoefficient
import MindFormal.Example.A640SharedReports.NativeNoise
import MindFormal.Example.A640SharedReports.GlobalBank
import MindFormal.Run.A640SharedReports.NativeComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
    (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB)

def receivedInput (a:A) (ω:Ω) (t:ℝ):Fin 3→ℝ:=E.observed.input t.toNNReal ω a

theorem receivedInput_measurable (a:A) (ω:Ω):Measurable (receivedInput E a ω):=
  (measurable_pi_apply a).comp ((measurable_progressive_joint
    E.observed.input_progressive).comp
    (measurable_id.real_toNNReal.prodMk measurable_const))

variable (hu:∀ t ω a i,E.observed.input t ω a i≤3)

/-- The comparison is solved from zero along the actual received input,
including unsuccessful counterfactual words. No answer is prescribed. -/
def actualReference (hu:∀ t ω a i,E.observed.input t ω a i≤3)
    (floor:Bool) (H:ℝ≥0) (a:A) (ω:Ω):
    LearningReference (comparisonData floor) H:=
  comparison floor H (receivedInput E a ω) (receivedInput_measurable E a ω)
    (by norm_num : (0:ℝ)≤3)
    (fun t _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      change |E.observed.input t.toNNReal ω a i|≤3
      rw [abs_of_nonneg (E.observed.input_nonnegative _ _ a i)]
      exact hu _ _ _ _)
    (fun _ _ ↦ E.observed.input_nonnegative _ _ a)

theorem actualReference_start (floor:Bool) (H:ℝ≥0) (a:A) (ω:Ω):
    (actualReference E hu floor H a ω).start.val=0:=rfl

theorem actualReference_input (floor:Bool) (H:ℝ≥0) (a:A) (ω:Ω) (t:ℝ):
    (actualReference E hu floor H a ω).input t=E.observed.input t.toNNReal ω a:=rfl

/-- The complete original-noise enclosure. The loose unit bank used in
the coefficient calculation is proved from full II; the small acquired
bank is established separately from the actual teaching history. -/
theorem native_enclosure (H:ℝ≥0) (hH:0<H) (hH2:(H:ℝ)≤2)
    (floor flip fanout:A→Bool) (epsilon:A→ℝ) (noise L:ℝ)
    (hL:100000000≤L)
    (he:∀ a,0≤epsilon a)
    (hemax:∀ a,epsilon a≤perturbationScale (1/100000000) L L H)
    (hm:∀ a,E.observed.member a=mind a (floor a) (flip a) (fanout a) (epsilon a) noise)
    (hf:∀ a,OrdinaryFloor E a)
    (hz:∀ᵐ ω ∂μ,∀ a,E.observed.path a 0 ω=0):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B H noise (innovationScale (1/100000000) L H) →
      ∀ a (t:HorizonTime (H:ℝ)),
        ‖E.observed.path a ⟨t,t.property.1⟩ ω-
          (actualReference E hu (floor a) H a ω).path t‖≤1/200000000:=by
  have hLp:0<L:=by linarith
  have hHr:0<(H:ℝ):=by exact_mod_cast hH
  have hb:=innovationScale_positive (L:=L) (H:=(H:ℝ)) (by norm_num : (0:ℝ)<1/100000000)
  have hi:=native_innovation_bound E H floor flip fanout epsilon noise
    (innovationScale (1/100000000) L H) hb.le hm
  have hn:=ae_all_iff.mpr fun a ↦ native_comparison E a (hf a) H
  filter_upwards [hi,hn,hz] with ω hi hn hz hg a t
  let R:=actualReference E hu (floor a) H a ω
  have hr0:R.start.val=0:=rfl
  have hbound:=perturbation_budget (L:=L) (by norm_num : (0:ℝ)<1/100000000)
    hLp hHr (hemax a)
  have hbound':2*(innovationScale (1/100000000) L H+L*epsilon a*H)*
      Real.exp (2*L*H)≤1/200000000:=by
    nlinarith only [hbound]
  apply (hn a R (L:=L) (K:=L) (epsilon:=epsilon a)
    (b:=innovationScale (1/100000000) L H) (C:=1/1000000)
    hLp.le hLp.le (he a) hb.le (by norm_num)
    (by rw [hz a,hr0])
    (fun s c ↦ hi hg a ⟨s,s.property.1⟩ (by exact_mod_cast s.property.2) c)
    (by
      intro s z hphys hdist
      have he1:epsilon a≤1:=(hemax a).trans ((min_le_left _ _).trans (by norm_num))
      have hinput:(R.input s)=E.observed.input ⟨s,s.property.1⟩ ω a:=by
        change E.observed.input (s:ℝ).toNNReal ω a=_
        congr 1
        ext
        exact Real.coe_toNNReal _ s.property.1
      rw [hm a,mind_drift,←hinput]
      have hh:=native_local_difference (floor a) (flip a) (he a) he1
        (R.input s) (E.observed.rawMode ⟨s,s.property.1⟩ ω a)
        (R.input_nonnegative s s.property)
        (fun i ↦ hu _ _ _ i) (E.observed.rawMode_binary _ _ a)
        z (R.path s) hphys (R.physical s)
        (fun i ↦ by simpa only [refX,refState_at R s.property] using
          ref_activity_unit R hr0 s.property i)
        (fun i ↦ by simpa only [refR,refState_at R s.property] using
          ref_trace_unit R hr0 s.property i)
        (fun i j ↦ by simpa only [refW,refState_at R s.property] using
          (reference_bank_unit R hr0 hH2 (fun u _ i ↦ hu _ _ _ i) s s.property i j).le)
        (fun i b ↦ by
          have hv:=congrFun (comparison_values_zero R hr0 s.property) (i,b)
          simpa only [refV,refState_at R s.property,Pi.zero_apply] using hv)
        hdist
      have hmode:R.mode s=0:=rfl
      rw [hmode]
      exact hh.trans (add_le_add
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hL (he a))))
    (hbound'.trans_lt (by norm_num)) t).trans hbound'

end
end MindFormal.A640SharedReports.Source
