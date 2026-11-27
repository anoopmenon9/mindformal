import MindFormal.Chapters.Ch07.A595Carried.CT1BankBounds
import MindFormal.Chapters.Ch07.A595Carried.CT1RowError

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ} {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x : ℝ → Fin N → ℝ} {U : Fin N → ℝ}

namespace ControlledBank
variable (B : ControlledBank P H S x (fun _ ↦ U))

theorem row_equation (e : ℝ) (i : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    euclideanLift (relationRow (B.state t) i)=euclideanLift (relationRow (B.state 0) i)+
      ∫ z in (0 : ℝ)..t,writerVector P e U (B.state z) i := by
  have hc : Continuous (fun z ↦ writerVector P e U (B.state z) i) :=
    (writerVector_continuous P e U i).comp B.continuous
  ext j
  have hi := (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 t)
  change (∫ z in (0 : ℝ)..t,assembledDrift (coefficients N P e) U 0 (B.state z) (.inl (i,j)))=
    (∫ z in (0 : ℝ)..t,writerVector P e U (B.state z) i) j at hi
  change mindRelation (B.state t) i j=mindRelation (B.state 0) i j+
    (∫ z in (0 : ℝ)..t,writerVector P e U (B.state z) i) j
  rw [← hi,B.initial]
  exact B.native_relation_equation e ⟨t,ht⟩ i j

theorem formation_box (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {K : ℝ} (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) : InFormationBox 1 K 0 (B.state t) := by
  refine ⟨?_,fun i ↦ B.trace_unit hS hx ht i,?_,?_⟩
  · intro i
    rw [B.activity]
    exact hx t ht i
  · intro i j
    exact (norm_le_pi_norm (fullBank (B.state t)) (i,j)).trans (hW t ht)
  · intro i
    rw [B.value]
    norm_num

/-- Full II for a ramp from the actual activity/trace/bank at entry.
At gain m and duration D/m, the comparison endpoint is the dose-D
block map. The ramp and trace error is at most m times a finite bill. -/
theorem block_error (hP : (P.rate : ℝ)=1) (hH : 0 ≤ (H : ℝ))
    (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    (a : Fin N → ℝ) (w₀ : Fin N → ℝ) (ha : ∀ i,a i ∈ Icc 0 1)
    (hflat : ∀ t ∈ Icc (1 : ℝ) H,x t=a)
    (hA : 0 < ∑ j,a j^2) {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    (hU : ∀ i,|U i| ≤ 0) (i : Fin N) :
    ‖euclideanLift (relationRow (B.state H) i-
      coholdRow P.m (9/10) (U i) (a i) a w₀ H)‖ ≤
      ‖euclideanLift (relationRow S.val i-w₀)‖+Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1 := by
  have hd : (1-9/10)*∑ j,a j^2+(9/10)*a i ≠ 0 := by
    have hai := (ha i).1
    positivity
  have herrors (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Fin N) :
      |mindActivity (B.state t) j-a j| ≤ Real.exp (1-t) ∧
      |mindTrace (B.state t) j ()-a j| ≤ Real.exp (1-t) := by
    rw [B.activity,B.trace,hP]
    exact unit_ramp_errors (fun z ↦ x z j) ((continuous_apply j).comp B.activity_continuous)
      ⟨S.property.2 j (),hS j⟩ (ha j) (fun z hz ↦ hx z hz j)
      (fun z hz ↦ congrFun (hflat z hz) j) ht
  have hh := held_row_ramp_error P 1 U a w₀ i (b := 0) hH B.state 0
    B.continuous continuous_const hA hd (by norm_num) hK (by norm_num) hU
    (fun t ht ↦ B.formation_box hS hx hW ht) ha
    (fun t ht j ↦ (herrors t ht j).1) (fun t ht j ↦ (herrors t ht j).2)
    (fun _ _ ↦ by simp) (fun t ht ↦ by simpa using B.row_equation 1 i ht)
  simpa only [B.initial,mul_zero,add_zero] using hh

end ControlledBank
end
end MindFormal.A595Carried.CT1
