import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Fields
set_option linter.style.header false

namespace MindFormal.DescriptionWeights
noncomputable section
open scoped BigOperators

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem finite_forecast (E : Finset C) (c V proposed V₀ : C → ℝ)
    (unit : ℝ) :
    (∑ j, c j * V j) / unit =
      (∑ j ∈ E, c j / unit * V j) + (∑ j ∈ Eᶜ, c j * V j) / unit ∧
    (∑ j, c j * V j) / unit - (∑ j ∈ E, proposed j * V₀ j) =
      (∑ j ∈ E, (c j / unit - proposed j) * V₀ j) +
      (∑ j ∈ E, c j / unit * (V j - V₀ j)) + (∑ j ∈ Eᶜ, c j * V j) / unit := by
  classical
  have hsum := Finset.sum_add_sum_compl E (fun j ↦ c j * V j)
  have hE : (∑ j ∈ E, c j * V j) / unit = ∑ j ∈ E, c j / unit * V j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hid : (∑ j, c j * V j) / unit =
      (∑ j ∈ E, c j / unit * V j) + (∑ j ∈ Eᶜ, c j * V j) / unit := by
    rw [← hsum, add_div, hE]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hres : (∑ j ∈ E, (c j / unit - proposed j) * V₀ j) +
      (∑ j ∈ E, c j / unit * (V j - V₀ j)) =
        (∑ j ∈ E, c j / unit * V j) - (∑ j ∈ E, proposed j * V₀ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hres]
  ring

theorem forecast_error_bound (E : Finset C) (c V proposed V₀ : C → ℝ) (unit : ℝ) :
    |(∑ j, c j * V j) / unit - (∑ j ∈ E, proposed j * V₀ j)| ≤
      (∑ j ∈ E, |c j / unit - proposed j| * |V₀ j|) +
      (∑ j ∈ E, |c j / unit| * |V j - V₀ j|) +
      (∑ j ∈ Eᶜ, |c j * V j / unit|) := by
  classical
  rw [(finite_forecast E c V proposed V₀ unit).2]
  calc
    _ ≤ |(∑ j ∈ E, (c j / unit - proposed j) * V₀ j)| +
        |(∑ j ∈ E, c j / unit * (V j - V₀ j))| +
        |(∑ j ∈ Eᶜ, c j * V j) / unit| :=
      (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_div]
      simp only [← abs_mul]
      gcongr <;> exact Finset.abs_sum_le_sum_abs _ _

omit [Fintype C] [DecidableEq C] in
/-- Each represented consequence keeps its actual routing residual. Without
disjointness an overlap is counted by its multiplicity, explicitly here. -/
theorem grouped_forecast {A : Type*} [Fintype A] (codes : A → Finset C)
    (c V : C → ℝ) (value : A → ℝ) (unit : ℝ) :
    (∑ a, ∑ j ∈ codes a, c j / unit * V j) -
      (∑ a, (∑ j ∈ codes a, c j / unit) * value a) =
      ∑ a, ∑ j ∈ codes a, c j / unit * (V j - value a) := by
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype C] [DecidableEq C] in
theorem common_value_group (S : Finset C) (c V : C → ℝ) (v unit : ℝ)
    (hvalue : ∀ j ∈ S, V j = v) :
    (∑ j ∈ S, c j / unit * V j) = (∑ j ∈ S, c j / unit) * v := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j hj ↦ by rw [hvalue j hj])

variable {N n : ℕ} {T Λ J : Type*} [Fintype T]

def valueRead (projection : T → Fin n → ℝ) (s : MindState (Fin N) n T Λ)
    (j : Fin N) : ℝ := ∑ a, ∑ b, projection a b * mindValue s j b a

theorem actual_forecast (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (s : MindState (Fin N) n T Λ)
    (E : Finset (Fin N)) (unit : ℝ) (proposed V₀ : Fin N → ℝ) :
    let c := fun j ↦ I.presence (mindTrace s j)
    let V := valueRead projection s
    Prospect.projectedForecast I projection s / unit =
      (∑ j ∈ E, c j / unit * V j) + (∑ j ∈ Eᶜ, c j * V j) / unit ∧
    Prospect.projectedForecast I projection s / unit - (∑ j ∈ E, proposed j * V₀ j) =
      (∑ j ∈ E, (c j / unit - proposed j) * V₀ j) +
      (∑ j ∈ E, c j / unit * (V j - V₀ j)) + (∑ j ∈ Eᶜ, c j * V j) / unit ∧
    |Prospect.projectedForecast I projection s / unit - (∑ j ∈ E, proposed j * V₀ j)| ≤
      (∑ j ∈ E, |c j / unit - proposed j| * |V₀ j|) +
      (∑ j ∈ E, |c j / unit| * |V j - V₀ j|) + (∑ j ∈ Eᶜ, |c j * V j / unit|) := by
  exact ⟨(finite_forecast E _ _ proposed V₀ unit).1,
    (finite_forecast E _ _ proposed V₀ unit).2, forecast_error_bound E _ _ proposed V₀ unit⟩

end
end MindFormal.DescriptionWeights
