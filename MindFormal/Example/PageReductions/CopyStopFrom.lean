import MindFormal.Example.PageReductions.CopyStop
set_option linter.style.header false

/-! R3's random request and R2's first act use the original stopping-time
filtration, including finite deterministic delays and the failed-trial cap. -/
namespace MindFormal.PageReductions.Roles
noncomputable section
open Set MeasureTheory Readiness
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem stopping_add_delay (B : EquationGround Ω (Flat.Coord N))
    (T : Ω → ℝ≥0) (hT : IsStoppingTime B.filtration (fun ω ↦ (T ω : WithTop ℝ≥0)))
    (h : ℝ≥0) : IsStoppingTime B.filtration (fun ω ↦ ((T ω+h : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : h ≤ t
  · have he : {ω | ((T ω+h : ℝ≥0) : WithTop ℝ≥0) ≤ t} = {ω | (T ω : WithTop ℝ≥0) ≤ ((t-h : ℝ≥0) :
    WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq,WithTop.coe_le_coe]
      have he : ((T ω:ℝ)+h ≤ t) ↔ (T ω:ℝ) ≤ ((t-h : ℝ≥0):ℝ) := by
        rw [NNReal.coe_sub ht]
        constructor <;> intro hh <;> linarith
      exact_mod_cast he
    rw [he]
    exact B.filtration.mono (tsub_le_self) _ (hT (t-h))
  · have he : {ω | ((T ω+h : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq,WithTop.coe_le_coe,mem_empty_iff_false,iff_false]
      intro hh
      have ht' : (t:ℝ) < h := not_le.mp ht
      have hh' : (T ω:ℝ)+h ≤ t := hh
      linarith [(T ω).coe_nonneg]
    rw [he]
    exact @MeasurableSet.empty Ω (B.filtration t)

theorem copyStartFrom_stopping (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N))
    (T : Ω → ℝ≥0) (hT : IsStoppingTime E.ground.filtration (fun ω ↦ (T ω : WithTop ℝ≥0)))
    (h : ℝ≥0) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (copyStart E (T ω) h ω : WithTop ℝ≥0)) := by
  simp only [coe_copyStart]
  convert (answerFrom_stopping_time_own_floor E Finset.univ 0 0 hT).min
    (stopping_add_delay E.ground T hT h) using 1
  funext ω
  rfl

end
end MindFormal.PageReductions.Roles
