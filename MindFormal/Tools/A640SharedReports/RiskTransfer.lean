import MindFormal.Tools.A640Standards.KernelError
import MindFormal.Tools.AwareSets
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem square_unit {y x:ℝ} (hy:y∈Icc (0:ℝ) 1) (hx:x∈Icc (0:ℝ) 1) :
    (y-x)^2∈Icc (0:ℝ) 1 := by
  constructor
  · positivity
  · have h:|y-x|≤1:=abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
    nlinarith [sq_abs (y-x),abs_nonneg (y-x)]

theorem square_lipschitz {y x z:ℝ} (hy:y∈Icc (0:ℝ) 1)
    (hx:x∈Icc (0:ℝ) 1) (hz:z∈Icc (0:ℝ) 1) :
    |(y-x)^2-(y-z)^2|≤2*|x-z| := by
  have he:(y-x)^2-(y-z)^2=(x-z)*(x+z-2*y):=by ring
  have hb:|x+z-2*y|≤2:=abs_le.mpr
    ⟨by linarith [hx.1,hz.1,hy.2],by linarith [hx.2,hz.2,hy.1]⟩
  rw [he,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (x-z))]

/-- Every actual return/read failure contributes its own allowance.
The coupling is on the complete experiment, without independence. -/
theorem risk_transfer {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (Y f g:Ω→ℝ)
    (hY:Measurable Y) (hf:Measurable f) (hg:Measurable g)
    (bY:∀ ω,Y ω∈Icc (0:ℝ) 1) (bf:∀ ω,f ω∈Icc (0:ℝ) 1)
    (bg:∀ ω,g ω∈Icc (0:ℝ) 1)
    (bad:I→Set Ω) (hb:∀ i,MeasurableSet (bad i)) (ε:I→ℝ)
    (bill:∀ i,μ.real (bad i)≤ε i) {e:ℝ} (he:0 ≤ e)
    (coupling:∀ ω,(∀ i,ω∉bad i) → |f ω-g ω|≤e) :
    |(∫ ω,(Y ω-f ω)^2 ∂μ)-(∫ ω,(Y ω-g ω)^2 ∂μ)|≤2*e+∑ i,ε i := by
  let B:=⋃ i,bad i
  have hBm:MeasurableSet B:=MeasurableSet.iUnion hb
  have hBi:Integrable (B.indicator (fun _:Ω ↦ (1:ℝ))) μ:=
    (integrable_const (1:ℝ)).indicator hBm
  have hfi:Integrable (fun ω ↦ (Y ω-f ω)^2) μ:=
    A640Standards.KernelError.bounded_integrable μ _ ((hY.sub hf).pow_const 2)
      (fun ω ↦ (square_unit (bY ω) (bf ω)).1) (fun ω ↦ (square_unit (bY ω) (bf ω)).2)
  have hgi:Integrable (fun ω ↦ (Y ω-g ω)^2) μ:=
    A640Standards.KernelError.bounded_integrable μ _ ((hY.sub hg).pow_const 2)
      (fun ω ↦ (square_unit (bY ω) (bg ω)).1) (fun ω ↦ (square_unit (bY ω) (bg ω)).2)
  have hp:∀ ω,|(Y ω-f ω)^2-(Y ω-g ω)^2|≤2*e+B.indicator (fun _:Ω ↦ (1:ℝ)) ω := by
    intro ω
    by_cases hω:ω∈B
    · rw [Set.indicator_of_mem hω]
      have h1:=square_unit (bY ω) (bf ω)
      have h2:=square_unit (bY ω) (bg ω)
      rw [abs_le]
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rw [Set.indicator_of_notMem hω,add_zero]
      exact (square_lipschitz (bY ω) (bf ω) (bg ω)).trans
        (mul_le_mul_of_nonneg_left (coupling ω (by simpa [B] using hω)) (by norm_num))
  have hi:|(∫ ω,(Y ω-f ω)^2-(Y ω-g ω)^2 ∂μ)|≤
      ∫ ω,2*e+B.indicator (fun _:Ω ↦ (1:ℝ)) ω ∂μ :=
    (abs_integral_le_integral_abs).trans
      (integral_mono (hfi.sub hgi).abs ((integrable_const _).add hBi) hp)
  rw [integral_sub hfi hgi,integral_add (integrable_const _) hBi] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  have hbint:(∫ ω,B.indicator (fun _:Ω ↦ (1:ℝ)) ω ∂μ)=μ.real B := by
    rw [integral_indicator hBm,integral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ]
  rw [hbint] at hi
  have hbill:μ.real B≤∑ i,ε i:=
    (measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ ↦ bill i))
  linarith
end
end MindFormal.A640SharedReports
