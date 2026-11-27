import MindFormal.Example.A595Carried.CT1Field
import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarGrowth

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

def fullBank (s : CoholdingExample.State N) : RelationBank N := fun ij ↦ mindRelation s ij.1 ij.2

theorem fullBank_continuous : Continuous (fullBank (N := N)) := by
  apply continuous_pi
  intro ij
  exact continuous_apply _

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x u : ℝ → Fin N → ℝ} (B : ControlledBank P H S x u)

include B in
theorem activity_continuous : Continuous x := by
  have he : x=fun t ↦ mindActivity (B.state t) := by
    funext t i
    exact (B.activity t i).symm
  rw [he]
  apply continuous_pi
  intro i
  exact (continuous_apply (.inr (.inl i))).comp B.continuous

theorem trace_continuous : Continuous (fun t i ↦ mindTrace (B.state t) i ()) := by
  apply continuous_pi
  intro i
  exact (continuous_apply _).comp B.continuous

theorem bank_equation (hu : Continuous u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    fullBank (B.state t)=fullBank S.val+
      ∫ z in (0 : ℝ)..t,calendarRelation P x (fun z i ↦ mindTrace (B.state z) i ()) u z
        (fullBank (B.state z)) := by
  have hc : Continuous (fun z ↦ calendarRelation P x (fun z i ↦ mindTrace (B.state z) i ()) u z
      (fullBank (B.state z))) :=
    (calendarRelation_continuous P B.activity_continuous B.trace_continuous hu).comp
      (continuous_id.prodMk (fullBank_continuous.comp B.continuous))
  funext ij
  have hi := (ContinuousLinearMap.proj ij : RelationBank N →L[ℝ] ℝ).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 t)
  change (∫ z in (0 : ℝ)..t,calendarRelation P x (fun z i ↦ mindTrace (B.state z) i ()) u z
      (fullBank (B.state z)) ij)=
    (∫ z in (0 : ℝ)..t,calendarRelation P x (fun z i ↦ mindTrace (B.state z) i ()) u z
      (fullBank (B.state z))) ij at hi
  simp only [Pi.add_apply]
  rw [← hi]
  have he := B.relation ⟨t,ht⟩ ij.1 ij.2
  change mindRelation (B.state t) ij.1 ij.2=mindRelation S.val ij.1 ij.2+_ at he ⊢
  convert he using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only [calendarRelation,rowField,fullBank]
  norm_num

theorem trace_unit (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    mindTrace (B.state t) i () ∈ Icc 0 1 := by
  rw [B.trace]
  have hp : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  simpa only [mem_Icc,max_eq_right (hS i),Function.comp_def] using expConv_bounds hp ht.1 (S.property.2 i ())
    (((continuous_apply i).comp B.activity_continuous).intervalIntegrable 0 t)
    (fun z hz ↦ (hx z ⟨hz.1,hz.2.trans ht.2⟩ i).1)
    (fun z hz ↦ (hx z ⟨hz.1,hz.2.trans ht.2⟩ i).2)

theorem bank_bound (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    (hu : Continuous u) {U : ℝ} (hU : 0 ≤ U)
    (huB : ∀ t ∈ Icc (0 : ℝ) H,∀ i,|u t i| ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ‖fullBank (B.state t)‖ ≤
      (‖fullBank S.val‖+calendarRelationM P 1 1 U*H)*
        Real.exp (calendarRelationL N P 1 1*t) := by
  exact calendar_bank_growth P (by norm_num) (by norm_num) hU x
    (fun t i ↦ mindTrace (B.state t) i ()) u B.activity_continuous B.trace_continuous hu
    (fun t ↦ fullBank (B.state t)) (fullBank_continuous.comp B.continuous) (fullBank S.val)
    (fun z hz i ↦ by rw [abs_of_nonneg (hx z hz i).1]; exact (hx z hz i).2)
    (fun z hz i ↦ by rw [abs_of_nonneg (B.trace_unit hS hx hz i).1]; exact (B.trace_unit hS hx hz i).2)
    huB (fun _ hz ↦ B.bank_equation hu hz) t ht

/-- A finite total learning dose bounds the entire bank independently
of how slowly the physical preparation is run. -/
theorem dose_bound (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    (hu : Continuous u) (hu₀ : ∀ t,u t=0) {D : ℝ}
    (hD : (P.m : ℝ)*H ≤ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ‖fullBank (B.state t)‖ ≤
      (‖fullBank S.val‖+(9/10)*D)*Real.exp (((1/10)*(N : ℝ)+9/10)*D) := by
  have hm : 0 < (P.m : ℝ) := by exact_mod_cast P.m_pos
  have hD₀ : 0 ≤ D := (mul_nonneg hm.le H.coe_nonneg).trans hD
  have hb := B.bank_bound hS hx hu (by norm_num : (0 : ℝ) ≤ 0)
    (fun z _ i ↦ by rw [hu₀]; simp) ht
  have hexp : calendarRelationL N P 1 1*t ≤ ((1/10)*(N : ℝ)+9/10)*D := by
    unfold calendarRelationL
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hm.le]
  have hfront : ‖fullBank S.val‖+calendarRelationM P 1 1 0*H ≤
      ‖fullBank S.val‖+(9/10)*D := by
    dsimp only [calendarRelationM]
    nlinarith
  exact hb.trans (mul_le_mul hfront (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
    (by positivity))

end ControlledBank
end
end MindFormal.A595Carried.CT1
