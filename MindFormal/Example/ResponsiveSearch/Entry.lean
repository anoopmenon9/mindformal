import MindFormal.Example.ResponsiveSearch.Targets
import MindFormal.Example.ResponsiveSearch.Worlds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Exact pre-crossing calculations for the distinct deterministic-return
family. These use the complete III residual and the native entering focus. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set

/-- The source's initial residual is nonzero in both value coordinates. -/
theorem discontinuous_entry_residual (χ : ℝ) (a : ℚ) (b : Fin 2) :
    assembledResidual (mind χ a).drift (presentation 0) (start (3/10)).val () b =
      (![-68/1000,-146/1000] : Fin 2 → ℝ) b := by
  rw [residual_eq χ a _ (start (3/10)).property]
  fin_cases b <;> norm_num [start,mindActivity,mindTrace,mindValue,presentation,Fin.sum_univ_succ]

/-- The full native-focus entry drift has the source's strict activity and
score slopes, despite both value coordinates continuing to move. -/
theorem discontinuous_entry_slope (χ : ℝ) (a : ℚ) :
    let F := assembledDrift (mind χ a).drift (presentation 0) ![0,1,0] (start (3/10)).val
    15/100 < F (.inr (.inl 1)) ∧
    15/100 < F (.inr (.inl 1))+
      (F (.inr (.inr (.inl (1,0,()))))-F (.inr (.inr (.inl (1,1,())))))/100 := by
  have hJ (i : Fin 3) : assembledInputs (mind χ a).drift
      (presentation 0) ![0,1,0] (start (3/10)).val i =
        (![121/50000,1691243/1650000,121/50000] : Fin 3 → ℝ) i := by
    rw [input_eq]
    fin_cases i <;> norm_num [drive,Saturation.magnitude,Saturation.ratio,start,
      mindActivity,mindTrace,mindValue,mindRelation,presentation,Fin.sum_univ_succ]
  have hI : assembledDrift (mind χ a).drift (presentation 0) ![0,1,0]
      (start (3/10)).val (.inr (.inl 1)) =
      normalizedTarget 1 (1/20) (assembledInputs (mind χ a).drift
        (presentation 0) ![0,1,0] (start (3/10)).val) 1-3/10 := by
    norm_num [assembledDrift,mind,EquationInstance.drift,RationalMind.toInstance,data,
      start,mindActivity]
  have hV (b : Fin 2) : assembledDrift (mind χ a).drift (presentation 0) ![0,1,0]
      (start (3/10)).val (.inr (.inr (.inl (1,b,())))) =
        (![-68/5000000,-146/2500000] : Fin 2 → ℝ) b := by
    change (mind χ a).drift.presence (mindTrace (start (3/10)).val 1)*
      (mind χ a).drift.η b*((mind χ a).drift.response
        (assembledResidual (mind χ a).drift (presentation 0) (start (3/10)).val ()) b) = _
    have hid (z : Fin 2 → ℝ) : (mind χ a).drift.response z b = z b := by
      fin_cases b <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hid,discontinuous_entry_residual]
    fin_cases b <;>
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,start,mindTrace]
  dsimp only
  rw [hI,hV,hV]
  norm_num [normalizedTarget,pool,hJ,Fin.sum_univ_succ]

end
end MindFormal.ResponsiveSearch
