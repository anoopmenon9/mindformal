import MindFormal.Chapters.Ch07.A595Carried.CT1BlockError

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ} {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x u : ℝ → Fin N → ℝ}

namespace ControlledBank
variable (B : ControlledBank P H S x u)

/-- A shorter horizon keeps the same global path and original entry. -/
def truncate (h : ℝ≥0) (hh : h ≤ H) : ControlledBank P h S x u where
  state := B.state
  continuous := B.continuous
  initial := B.initial
  physical := fun t ht ↦ B.physical t ⟨ht.1,ht.2.trans (by exact_mod_cast hh)⟩
  activity := B.activity
  trace := B.trace
  value := B.value
  relation := fun t i j ↦ B.relation ⟨t,t.property.1,t.property.2.trans (by exact_mod_cast hh)⟩ i j
  ac := fun c ↦ (B.ac c).mono (by
    rw [uIcc_of_le h.coe_nonneg,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hh))

theorem phase_trace (a t : ℝ) (i : Fin N) :
    mindTrace (B.state (a+t)) i ()=
      expConv (P.rate : ℝ) (mindTrace (B.state a) i ()) (fun z ↦ x (a+z) i) t := by
  rw [B.trace,B.trace]
  exact expConv_restart (fun z ↦ x z i)
    (((continuous_apply i).comp B.activity_continuous).intervalIntegrable 0 a)
    (((continuous_apply i).comp B.activity_continuous).intervalIntegrable a (a+t))

variable {U : Fin N → ℝ} (C : ControlledBank P H S x (fun _ ↦ U))

theorem phase_row_equation (e : ℝ) {a T : ℝ} (ha : 0 ≤ a) (haT : a+T ≤ H)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    euclideanLift (relationRow (C.state (a+t)) i)=
      euclideanLift (relationRow (C.state a) i)+
        ∫ z in (0 : ℝ)..t,writerVector P e U (C.state (a+z)) i := by
  have hc : Continuous (fun z ↦ writerVector P e U (C.state z) i) :=
    (writerVector_continuous P e U i).comp C.continuous
  have hae : a ∈ Icc (0 : ℝ) H := ⟨ha,by linarith [ht.1,ht.2]⟩
  have hate : a+t ∈ Icc (0 : ℝ) H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a (μ := volume)) (hc.intervalIntegrable a (a+t) (μ := volume))
  have hshift := intervalIntegral.integral_comp_add_left
    (fun z ↦ writerVector P e U (C.state z) i) a (a := 0) (b := t)
  simp only [add_zero] at hshift
  rw [hshift,C.row_equation e i hate,C.row_equation e i hae,← hadj]
  abel

/-- A later block pays its own ramp and trace tail, carrying all rows
and the trace at that exact cut. No local initial bank is assigned. -/
theorem phase_block_error (hP : (P.rate : ℝ)=1)
    (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a+T ≤ H)
    (v : Fin N → ℝ) (w₀ : Fin N → ℝ) (hv : ∀ i,v i ∈ Icc 0 1)
    (hflat : ∀ t ∈ Icc (a+1) (a+T),x t=v)
    (hA : 0 < ∑ j,v j^2) {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (C.state t)‖ ≤ K)
    (hU : ∀ i,|U i| ≤ 0) (i : Fin N) :
    ‖euclideanLift (relationRow (C.state (a+T)) i-
      coholdRow P.m (9/10) (U i) (v i) v w₀ T)‖ ≤
      ‖euclideanLift (relationRow (C.state a) i-w₀)‖+
        Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1 := by
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : a+t ∈ Icc (0 : ℝ) H :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hae : a ∈ Icc (0 : ℝ) H := ⟨ha,by linarith⟩
  have hd : (1-9/10)*∑ j,v j^2+(9/10)*v i ≠ 0 := by
    have hai := (hv i).1
    positivity
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin N) :
      |mindActivity (C.state (a+t)) j-v j| ≤ Real.exp (1-t) ∧
      |mindTrace (C.state (a+t)) j ()-v j| ≤ Real.exp (1-t) := by
    rw [C.activity,C.phase_trace,hP]
    exact unit_ramp_errors (fun z ↦ x (a+z) j)
      (((continuous_apply j).comp C.activity_continuous).comp (by fun_prop))
      (C.trace_unit hS hx hae j) (hv j) (fun z hz ↦ hx (a+z) (htime z hz) j)
      (fun z hz ↦ congrFun (hflat (a+z) ⟨by linarith [hz.1],by linarith [hz.2]⟩) j) ht
  have hh := held_row_ramp_error P 1 U v w₀ i (b := 0) hT (fun t ↦ C.state (a+t)) 0
    (C.continuous.comp (by fun_prop)) continuous_const hA hd (by norm_num) hK (by norm_num) hU
    (fun t ht ↦ C.formation_box hS hx hW (htime t ht)) hv
    (fun t ht j ↦ (he t ht j).1) (fun t ht j ↦ (he t ht j).2)
    (fun _ _ ↦ by simp) (fun t ht ↦ by simpa only [Pi.zero_apply,add_zero] using C.phase_row_equation 1 ha haT i ht)
  simpa only [add_zero,mul_zero] using hh

end ControlledBank
end
end MindFormal.A595Carried.CT1
