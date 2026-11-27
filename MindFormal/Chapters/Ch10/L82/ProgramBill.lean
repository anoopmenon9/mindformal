import MindFormal.Chapters.Ch10.L82.ProgramTruth
import MindFormal.Chapters.Ch10.L82.FiniteBattery
import MindFormal.Chapters.Ch10.FiniteClassicalCoupling

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The revised CR10.1 resource and error arithmetic. The operation
and native certificates remain explicit premises of the transfer below;
the finite circuit check is not used to manufacture those certificates. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def registers : ℕ := 208
def inputCount : ℕ := 9
def outputCount : ℕ := 1

def tapeSpan : ℕ :=
  registers*(registers+4)+program.length*(3*registers+8)+inputCount+outputCount+10

def primitiveCap : ℕ := 600*(program.length+2)*(tapeSpan+1)^3+2

theorem tape_span_exact : tapeSpan=168620 := by decide +kernel

theorem primitive_cap_exact : primitiveCap=572452304996919083402 := by decide +kernel

theorem output_fits_cap : outputCount≤program.length+2 := by decide +kernel

theorem registers_fit_span : registers≤tapeSpan := by decide +kernel

theorem cap_positive : 0<primitiveCap := by decide +kernel

theorem operation_allowance_positive : 0<(1:ℝ)/(51200*primitiveCap) := by
  have h : (0:ℝ)<primitiveCap := by exact_mod_cast cap_positive
  positivity

theorem total_operation_allowance :
    (primitiveCap:ℝ)*((1:ℝ)/(51200*primitiveCap))=1/51200 := by
  have h : (primitiveCap:ℝ)≠0 := by exact_mod_cast cap_positive.ne'
  field_simp

theorem full_battery_allowance : (512:ℝ)*(1/51200)=1/100 := by norm_num

theorem majority_clearance : (49/100:ℝ)<1/2-1/51200 := by norm_num

theorem majority_clearance_positive : (0:ℝ)<1/2-1/51200 := by norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional first-failure charging uses the actual agreeing prefix,
so no independence or restart is introduced between ordinary primitives. -/
theorem operation_prefix_bill (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (m : ℕ) (hm : m≤primitiveCap)
    (hc : ∀ j < m,0<μ.real (FiniteClassicalCoupling.agreeingPrefix good j) →
      μ.real (FiniteClassicalCoupling.first good j)/
        μ.real (FiniteClassicalCoupling.agreeingPrefix good j)≤1/(51200*primitiveCap)) :
    μ.real (FiniteClassicalCoupling.agreeingPrefix good m)ᶜ≤1/51200 := by
  have h := FiniteClassicalCoupling.failure_bound μ good m
    (fun _ ↦ (1:ℝ)/(51200*primitiveCap))
      (fun _ _ ↦ operation_allowance_positive.le) hc
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  apply h.trans
  calc
    (m:ℝ)*(1/(51200*primitiveCap))≤
        (primitiveCap:ℝ)*(1/(51200*primitiveCap)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) operation_allowance_positive.le
    _ = 1/51200 := total_operation_allowance

abbrev Case := Fin 32 × Fin 16

def intended (c : Case) : Bool := specification c.1 c.2

/-- This union bound applies under every common coupling of all 512
trials. Its per-query native bounds still have to be constructed. -/
theorem battery_error_bill (μ : Measure Ω) (actual : Ω → Case → Bool)
    (h : ∀ c,μ.real {ω | actual ω c≠intended c}≤1/51200) :
    μ.real {ω | ∃ c,actual ω c≠intended c}≤1/100 := by
  have he : {ω | ∃ c,actual ω c≠intended c}=
      ⋃ c,{ω | actual ω c≠intended c} := by ext ω; simp
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    (∑ c : Case,μ.real {ω | actual ω c≠intended c})≤∑ _c : Case,(1/51200:ℝ) :=
      Finset.sum_le_sum fun c _ ↦ h c
    _ = 1/100 := by norm_num [Case]

theorem battery_success_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (actual : Ω → Case → Bool)
    (h : ∀ c,μ.real {ω | actual ω c≠intended c}≤1/51200) :
    ∃ good : Set Ω,MeasurableSet good ∧ (99/100:ℝ)≤μ.real good ∧
      ∀ ω∈good,∀ c,actual ω c=intended c := by
  let bad := {ω | ∃ c,actual ω c≠intended c}
  let cover := toMeasurable μ bad
  have hm : MeasurableSet cover := measurableSet_toMeasurable _ _
  have hb : μ.real cover≤1/100 := by
    rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    exact battery_error_bill μ actual h
  refine ⟨coverᶜ,hm.compl,?_,?_⟩
  · have he := probReal_add_probReal_compl (μ:=μ) hm
    linarith
  · intro ω hω c
    by_contra hn
    exact hω (subset_toMeasurable μ bad ⟨c,hn⟩)

end
end MindFormal.Logic.L82.Paper
