import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import MindFormal.Tools.A695LogicPaper.InferenceEpisodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set MeasureTheory ProbabilityTheory

def deadlineLaw : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

instance : IsProbabilityMeasure deadlineLaw := by unfold deadlineLaw; infer_instance

theorem deadline_uniform (j : Fin 3) : deadlineLaw.real {j}=1/3 := by
  simp [deadlineLaw,measureReal_def,PMF.uniformOfFintype_apply]

def idealRate : Fin 4 → ℝ := ![1,2/3,1/3,0]

theorem ideal_probability (i : Fin 4) :
    deadlineLaw.real {j : Fin 3 | i.val ≤ j.val}=idealRate i := by
  have hcard : Fintype.card {j : Fin 3 | i.val ≤ j.val}=3-i.val := by
    fin_cases i <;> decide
  unfold deadlineLaw
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply
    {j : Fin 3 | i.val ≤ j.val} (by measurability),hcard]
  fin_cases i <;> norm_num [idealRate]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def instrumentLaw : Measure (Ω × Fin 3) := μ.prod deadlineLaw

instance : IsProbabilityMeasure (instrumentLaw μ) := by unfold instrumentLaw; infer_instance

/-- The one deadline distribution is independent of every measurable
function of the mind's noise/world sample. -/
theorem deadline_independent :
    IndepFun (Prod.fst : Ω × Fin 3 → Ω) Prod.snd (instrumentLaw μ) := by
  exact indepFun_prod measurable_id measurable_id

theorem complete_event_bill {S : Set Ω} (hS : MeasurableSet S) {p : ℝ}
    (hp : 1-p ≤ μ.real S) (answer : Ω → Fin 3 → Prop) (i : Fin 4)
    (hanswer : ∀ ω ∈ S,∀ j,answer ω j ↔ i.val ≤ j.val) :
    idealRate i-p ≤ (instrumentLaw μ).real {z | answer z.1 z.2} ∧
      (instrumentLaw μ).real {z | answer z.1 z.2} ≤ idealRate i+p := by
  let E : Set (Ω × Fin 3) := {z | answer z.1 z.2}
  let I : Set (Ω × Fin 3) := univ ×ˢ {j | i.val ≤ j.val}
  let bad : Set (Ω × Fin 3) := Sᶜ ×ˢ univ
  have hI : (instrumentLaw μ).real I=idealRate i := by
    simp only [instrumentLaw,I,measureReal_prod_prod,probReal_univ,one_mul,
      ideal_probability]
  have hbad : (instrumentLaw μ).real bad ≤ p := by
    simp only [instrumentLaw,bad,measureReal_prod_prod,probReal_univ,mul_one,
      measureReal_compl hS]
    linarith
  have hEI : E ⊆ I∪bad := by
    intro z hz
    by_cases hs : z.1 ∈ S
    · exact Or.inl ⟨mem_univ _,(hanswer z.1 hs z.2).mp hz⟩
    · exact Or.inr ⟨hs,mem_univ _⟩
  have hIE : I ⊆ E∪bad := by
    intro z hz
    by_cases hs : z.1 ∈ S
    · exact Or.inl ((hanswer z.1 hs z.2).mpr hz.2)
    · exact Or.inr ⟨hs,mem_univ _⟩
  have h1 := (measureReal_mono (μ := instrumentLaw μ) hEI).trans
    (measureReal_union_le I bad)
  have h2 := (measureReal_mono (μ := instrumentLaw μ) hIE).trans
    (measureReal_union_le E bad)
  rw [hI] at h1 h2
  exact ⟨by linarith,by linarith⟩

theorem strict_order {p : ℝ} (hp : p < 1/6) (rates : Fin 4 → ℝ)
    (h : ∀ i,idealRate i-p ≤ rates i ∧ rates i ≤ idealRate i+p) :
    rates 3 < rates 2 ∧ rates 2 < rates 1 ∧ rates 1 < rates 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [idealRate] at *
  exact ⟨by linarith,by linarith,by linarith⟩

end
end MindFormal.A695LogicPaper.Inferences
