import MindFormal.Chapters.Ch07.A595Carried.CT1BankPhase

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal

variable {N : ℕ}

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x u : ℝ → Fin N → ℝ} (B : ControlledBank P H S x u)

/-- A read of the same integrated path under inputs equal on its
closed horizon. This changes no coordinate or entering state. -/
def changeInput (v : ℝ → Fin N → ℝ) (hv : EqOn u v (Icc (0 : ℝ) H)) :
    ControlledBank P H S x v where
  state := B.state
  continuous := B.continuous
  initial := B.initial
  physical := B.physical
  activity := B.activity
  trace := B.trace
  value := B.value
  ac := B.ac
  relation := by
    intro t i j
    rw [B.relation]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    dsimp only
    rw [hv ⟨hs.1,hs.2.trans t.property.2⟩]

theorem transition_bound (hu : Continuous u)
    (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {U K a b : ℝ} (hU : 0 ≤ U)
    (huB : ∀ t ∈ Icc (0 : ℝ) H,∀ i,|u t i| ≤ U)
    (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    (ha : a ∈ Icc (0 : ℝ) H) (hb : b ∈ Icc a H) :
    ‖fullBank (B.state b)-fullBank (B.state a)‖ ≤
      (b-a)*(calendarRelationL N P 1 1*K+calendarRelationM P 1 1 U) := by
  exact calendar_transition_bound P (H := H) (by norm_num) (by norm_num) hU
    x (fun t i ↦ mindTrace (B.state t) i ()) u B.activity_continuous B.trace_continuous hu
    (fun t ↦ fullBank (B.state t)) (fullBank_continuous.comp B.continuous) (fullBank S.val)
    (fun t ht i ↦ by
      rw [abs_of_nonneg (hx t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩ i).1]
      exact (hx t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩ i).2)
    (fun t ht i ↦ by
      have hr := B.trace_unit hS hx ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩ i
      rw [abs_of_nonneg hr.1]
      exact hr.2)
    (fun t ht ↦ huB t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩)
    (fun t ht ↦ hW t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩)
    (fun t ht ↦ B.bank_equation hu ht) ha hb

end ControlledBank
end
end MindFormal.A595Carried.CT1
