import Mathlib.Probability.Independence.Basic
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- CO5.20a: the primitive certificate is independent of the fresh
complementary pattern. No independence of recipients or of their errors
is used. The null exceptional set may contain the native equation set. -/
theorem complementary_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good C F : Set Ω)
    (hg : MeasurableSet good) (hc : MeasurableSet C) (hf : MeasurableSet F)
    (independent : IndepSet good F μ) {q : ℝ}
    (mass : 1 - q ≤ μ.real good)
    (agreement : ∀ᵐ ω ∂μ, ω ∈ good → (ω ∈ C ↔ ω ∈ F)) :
    μ.real C = μ.real F - μ.real (F \ C) + μ.real (C \ F) ∧
    μ.real (F \ C) ≤ μ.real F*q ∧
    μ.real (C \ F) ≤ (1-μ.real F)*q ∧
    μ.real F*(1-q) ≤ μ.real C ∧
    μ.real C ≤ μ.real F+(1-μ.real F)*q ∧
    |μ.real C-μ.real F| ≤ q ∧
    (0 < μ.real F → 1-q ≤ μ.real (C ∩ F)/μ.real F) := by
  have hgf : μ.real (good ∩ F) = μ.real good * μ.real F := by
    simp only [Measure.real, independent.measure_inter_eq_mul, ENNReal.toReal_mul]
  have hpart := measureReal_inter_add_sdiff₀ (μ := μ) (s := F) hg.nullMeasurableSet
  have hpart' := measureReal_inter_add_sdiff₀ (μ := μ) (s := good) hf.nullMeasurableSet
  have hpart'' := measureReal_inter_add_sdiff₀ (μ := μ) (s := Fᶜ) hg.nullMeasurableSet
  have hcompl := probReal_add_probReal_compl (μ := μ) hf
  have ha : μ.real (F \ C) ≤ μ.real (F \ good) := by
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [agreement] with ω he
    intro hω
    exact ⟨hω.1, fun hn ↦ hω.2 ((he hn).mpr hω.1)⟩
  have hb : μ.real (C \ F) ≤ μ.real (Fᶜ \ good) := by
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [agreement] with ω he
    intro hω
    exact ⟨hω.2, fun hn ↦ hω.2 ((he hn).mp hω.1)⟩
  have hswap : μ.real (F ∩ good) = μ.real (good ∩ F) := by rw [inter_comm]
  have hswap' : μ.real (Fᶜ ∩ good) = μ.real (good \ F) := by
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
    tauto
  rw [hswap, hgf] at hpart
  rw [hgf] at hpart'
  rw [hswap'] at hpart''
  have hf0 : 0 ≤ μ.real F := measureReal_nonneg
  have hf1 : 0 ≤ 1-μ.real F := sub_nonneg.mpr measureReal_le_one
  have hmiss : μ.real (F \ C) ≤ μ.real F*q := by
    have hh := mul_le_mul_of_nonneg_left mass hf0
    nlinarith
  have hfalse : μ.real (C \ F) ≤ (1-μ.real F)*q := by
    have hh := mul_le_mul_of_nonneg_left mass hf1
    nlinarith
  have hcf := measureReal_inter_add_sdiff₀ (μ := μ) (s := C) hf.nullMeasurableSet
  have hfc := measureReal_inter_add_sdiff₀ (μ := μ) (s := F) hc.nullMeasurableSet
  rw [inter_comm F C] at hfc
  have heq : μ.real C = μ.real F - μ.real (F \ C) + μ.real (C \ F) := by linarith
  have hq : 0 ≤ q := by linarith [measureReal_le_one (μ := μ) (s := good)]
  refine ⟨heq, hmiss, hfalse, ?_, ?_, ?_, ?_⟩
  · nlinarith [measureReal_nonneg (μ := μ) (s := C \ F)]
  · nlinarith [measureReal_nonneg (μ := μ) (s := F \ C)]
  · apply abs_le.mpr
    have hmq := mul_le_of_le_one_left hq (measureReal_le_one (μ := μ) (s := F))
    have hpq := mul_le_of_le_one_left hq (by linarith : 1-μ.real F ≤ 1)
    constructor <;> nlinarith [measureReal_nonneg (μ := μ) (s := C \ F),
      measureReal_nonneg (μ := μ) (s := F \ C)]
  · intro hp
    apply (le_div_iff₀ hp).mpr
    nlinarith

end
end MindFormal.A695GamesRoles
