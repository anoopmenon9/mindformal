import MindFormal.Tools.A695LogicPaper.ClockLp

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ}

def dividePair (γ : ℝ≥0) (hγ : 0 < γ) : (ℝ≥0 × ℝ≥0) ≃ (ℝ≥0 × ℝ≥0) where
  toFun p := (p.1/γ,p.2/γ)
  invFun p := (γ*p.1,γ*p.2)
  left_inv p := by simp [mul_div_cancel₀ _ hγ.ne']
  right_inv p := by simp [mul_div_cancel_left₀ _ hγ.ne']

def simple (γ : ℝ≥0) (hγ : 0 < γ) (V : SimpleProcess ℝ ℱ) :
    SimpleProcess ℝ (filtration ℱ γ) where
  valueBot := V.valueBot
  value := Finsupp.mapDomain (dividePair γ hγ) V.value
  le_of_mem_support_value p hp := by
    have hv : V.value ((dividePair γ hγ).symm p) ≠ 0 := by
      simpa only [Finsupp.mem_support_iff,Finsupp.mapDomain_equiv_apply] using hp
    have h := V.le_of_mem_support_value _ (Finsupp.mem_support_iff.mpr hv)
    change γ*p.1 ≤ γ*p.2 at h
    exact le_of_mul_le_mul_left h hγ
  measurable_valueBot := by
    change Measurable[ℱ (γ*0)] V.valueBot
    rw [mul_zero]
    exact V.measurable_valueBot
  measurable_value' p _ := by
    simp only [Finsupp.mapDomain_equiv_apply]
    exact V.measurable_value ((dividePair γ hγ).symm p)
  bounded_valueBot := V.bounded_valueBot
  bounded_value := ⟨V.valueBound,fun p _ ω ↦ by
    simp only [Finsupp.mapDomain_equiv_apply]
    exact V.value_le_valueBound _ ω⟩

/-- Elementary processes keep their full entering random variables. Only
endpoints and the physical clock change. -/
theorem simple_apply (γ : ℝ≥0) (hγ : 0 < γ) (V : SimpleProcess ℝ ℱ)
    (t : ℝ≥0) (ω : Ω) : simple γ hγ V t ω=V (γ*t) ω := by
  rw [SimpleProcess.apply_eq,SimpleProcess.apply_eq]
  change ({0}:Set ℝ≥0).indicator (fun _ ↦ V.valueBot ω) t+
    (Finsupp.mapDomain (dividePair γ hγ) V.value).sum
      (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) t)=_
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [Set.indicator_add])]
  congr 1
  · simp [Set.indicator_apply,hγ.ne']
  · apply Finsupp.sum_congr
    intro p _
    simp only [dividePair,Equiv.coe_fn_mk,Set.indicator_apply,mem_Ioc]
    have he : p.1/γ < t ∧ t ≤ p.2/γ ↔ p.1 < γ*t ∧ γ*t ≤ p.2 := by
      rw [div_lt_iff₀ hγ,le_div_iff₀ hγ,mul_comm t γ]
    simp only [he]

def boundedSimple (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) (V : bdd ℱ (γ * T)) :
    bdd (filtration ℱ γ) T :=
  ⟨simple γ hγ V.val,fun p hp ↦ by
    have hv : V.val.value ((dividePair γ hγ).symm p) ≠ 0 := by
      simpa only [simple,Finsupp.mem_support_iff,Finsupp.mapDomain_equiv_apply] using hp
    have h := V.property _ (Finsupp.mem_support_iff.mpr hv)
    change γ*p.2 ≤ γ*T at h
    exact le_of_mul_le_mul_left h hγ⟩

/-- Matching stopped endpoints for a positive physical dilation. -/
theorem min_scaled (γ : ℝ≥0) (hγ : 0 < γ) (a t : ℝ≥0) :
    γ*min (a/γ) t=min a (γ*t) := by
  by_cases ha : a/γ ≤ t
  · have ht : a ≤ γ*t := by simpa only [mul_comm] using (div_le_iff₀ hγ).mp ha
    rw [min_eq_left ha,min_eq_left ht,
      mul_div_cancel₀ _ hγ.ne']
  · have ht : γ*t ≤ a := by
      rw [mul_comm]
      exact (le_div_iff₀ hγ).mp (le_of_not_ge ha)
    rw [min_eq_right (le_of_not_ge ha),min_eq_right ht]

/-- The elementary stochastic integral has the inverse square-root
factor on the original source, with every entering coefficient retained. -/
theorem simple_ito {J : Type*} (B : J → ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0) (hγ : 0 < γ) (j : J) (V : SimpleProcess ℝ ℱ)
    (t : ℝ≥0) (ω : Ω) :
    simpleIto (sources B γ) j (simple γ hγ V) t ω=
      (Real.sqrt (γ:ℝ))⁻¹*simpleIto B j V (γ*t) ω := by
  rw [simpleIto_apply,simpleIto_apply]
  change (Finsupp.mapDomain (dividePair γ hγ) V.value).sum
    (fun p v ↦ v ω*(sources B γ j (min p.2 t) ω-sources B γ j (min p.1 t) ω))=_
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro p _
  simp only [dividePair,Equiv.coe_fn_mk,sources,min_scaled γ hγ]
  ring

end
end MindFormal.A695LogicPaper.PhysicalClock
