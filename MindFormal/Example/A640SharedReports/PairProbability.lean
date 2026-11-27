import MindFormal.Example.A640SharedReports.PairFamily
import MindFormal.Tools.A640SharedReports.PairRisk
import MindFormal.Tools.A640SharedReports.RiskTransfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def configuration (k:Fin 3) (a:Fin 2):Bool:=
  if k=0 then false else if k=1 then decide (a=1) else true

def idealAnswer (k:Fin 3) (P Q:Bool):ℝ:=
  if k=0 then bit P else if k=1 then conjunction P Q else 0

theorem ideal_config (k:Fin 3) (P Q:Bool):
    bit (ideal (configuration k) P Q)=idealAnswer k P Q:=by
  fin_cases k <;> cases P <;> cases Q <;>
    norm_num [configuration,ideal,idealAnswer,bit,conjunction]

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}

abbrev Bundle (he:0<epsilon) (hn:0<noise) (hB:BrownianFiltration μ ℱ B):=
  ∀ (k:Fin 3) (P Q:Bool),Family (configuration k) P Q he hn hB

theorem bundle (he:0<epsilon) (hemax:epsilon ≤ perturbation) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude,Nonempty (Bundle he hn hB):=by
  have hf:=family (configuration 0) false false he hemax hB hnull
  refine ⟨hf.choose,⟨fun k P Q ↦ ?_⟩⟩
  exact Classical.choice (family (configuration k) P Q he hemax hB hnull).choose_spec

variable {floors:Fin 2→Bool} {P Q:Bool}

theorem measurable_useBit (F:Family floors P Q he hn hB):Measurable (useBit (r:=F.run)):=by
  apply measurable_to_bool
  change MeasurableSet {ω | useBit (r:=F.run) ω=true}
  simp only [useBit,decide_eq_true_eq]
  have hx:Measurable (fun ω ↦ mindActivity (F.run.path 0 deadline ω) 2):=
    (show Measurable (fun z:State ↦ mindActivity z 2) from
      measurable_pi_apply (show Coord from Sum.inr (Sum.inl (2:Fin 3)))).comp
      ((F.run.adapted 0 deadline).measurable.mono (ℱ.le _) le_rfl)
  exact measurableSet_le measurable_const hx

theorem measurable_sentP (F:Family floors P Q he hn hB) (a:Fin 2):
    Measurable (sentP (r:=F.run) · a):=by
  apply measurable_to_bool
  change MeasurableSet {ω | sentP (r:=F.run) ω a=true}
  simp only [sentP,decide_eq_true_eq]
  apply (Buffer.measurable_marked A640SharedReports.Pair.entry A640SharedReports.Pair.exportEnd 0).preimage
  exact measurable_subtype_coe.comp ((measurable_pi_apply false).comp
    ((measurable_pi_apply a).comp ((F.run.measurable_records deadline).mono (ℱ.le _) le_rfl)))

theorem measurable_sentQ (F:Family floors P Q he hn hB) (a:Fin 2):
    Measurable (sentQ (r:=F.run) · a):=by
  apply measurable_to_bool
  change MeasurableSet {ω | sentQ (r:=F.run) ω a=true}
  simp only [sentQ,decide_eq_true_eq]
  apply (Buffer.measurable_marked A640SharedReports.Pair.entry A640SharedReports.Pair.qEnd 1).preimage
  exact measurable_subtype_coe.comp ((measurable_pi_apply false).comp
    ((measurable_pi_apply a).comp ((F.run.measurable_records deadline).mono (ℱ.le _) le_rfl)))

theorem Family.bad_bill (F:Family floors P Q he hn hB):μ.real F.goodᶜ ≤ 1/256:=by
  rw [measureReal_compl F.measurable,probReal_univ]
  linarith [F.probability]

theorem Family.bounded_transfer (F:Family floors P Q he hn hB)
    (z:ℝ) (hz:z∈Icc (0:ℝ) 1) (f:Ω→ℝ) (hf:Measurable f)
    (bf:∀ ω,f ω∈Icc (0:ℝ) 1) (g:ℝ) (bg:g∈Icc (0:ℝ) 1)
    (couple:∀ ω∈F.good,f ω=g):
    |(∫ ω,(z-f ω)^2 ∂μ)-(z-g)^2| ≤ 1/256:=by
  have hh:=risk_transfer μ (fun _ ↦ z) f (fun _ ↦ g) measurable_const hf measurable_const
    (fun _ ↦ hz) bf (fun _ ↦ bg) (fun _:Unit ↦ F.goodᶜ) (fun _ ↦ F.measurable.compl)
    (fun _ ↦ 1/256) (fun _ ↦ F.bad_bill) (e:=0) (by norm_num) (by
      intro ω hω
      rw [couple ω (not_not.mp (hω ()))]
      simp)
  simpa only [integral_const,probReal_univ,one_smul,mul_zero,zero_add,
    Finset.univ_unique,Finset.sum_singleton] using hh

def nativeRisk (F:Bundle he hn hB) (k:Fin 3) (Z:Bool→Bool→ℝ):ℝ:=
  (∑ P,∑ Q,∫ ω,(Z P Q-bit (useBit (r:=(F k P Q).run) ω))^2 ∂μ)/4

theorem bit_unit (b:Bool):bit b∈Icc (0:ℝ) 1:=by cases b <;> norm_num [bit]

theorem native_risk_transfer (F:Bundle he hn hB) (k:Fin 3) (Z:Bool→Bool→ℝ)
    (hZ:∀ P Q,Z P Q∈Icc (0:ℝ) 1):
    |nativeRisk F k Z-loss4 Z (idealAnswer k)| ≤ 1/256:=by
  have hc:∀ P Q,|(∫ ω,(Z P Q-bit (useBit (r:=(F k P Q).run) ω))^2 ∂μ)-
      (Z P Q-idealAnswer k P Q)^2| ≤ 1/256:=by
    intro P Q
    have hm:Measurable (fun ω ↦ bit (useBit (r:=(F k P Q).run) ω)):=
      (measurable_of_finite bit).comp (measurable_useBit (F k P Q))
    have hh:=(F k P Q).bounded_transfer (Z P Q) (hZ P Q) _ hm
      (fun ω ↦ bit_unit _) (bit (ideal (configuration k) P Q)) (bit_unit _) (by
        intro ω hw
        rw [(F k P Q).read ω hw])
    simpa only [ideal_config] using hh
  have h00:=abs_le.mp (hc false false)
  have h01:=abs_le.mp (hc false true)
  have h10:=abs_le.mp (hc true false)
  have h11:=abs_le.mp (hc true true)
  unfold nativeRisk loss4
  simp only [Fintype.sum_bool]
  rw [abs_le]
  constructor <;> linarith [h00.1,h00.2,h01.1,h01.2,h10.1,h10.2,h11.1,h11.2]

end
end MindFormal.A640SharedReports.Source.Pair
