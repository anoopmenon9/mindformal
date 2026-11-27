import MindFormal.Example.A695LearningValue.HarmfulLoss

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem writer_lower (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) :
    3/50 * t ≤ w eps ρ i j t := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (f := fun _ : ℝ ↦ (3/50 : ℝ)) intervalIntegrable_const
    (wd_integrable eps ρ i j le_rfl ht) (by
      intro u hu
      have hu3 := hu.2.le.trans ht3
      rw [wd_row eps ρ hu.1.le hu3]
      have hcoef : (1/100)*Sx eps ρ u+(99/100)*x eps ρ i u ≤ 1 := by
        linarith [(Sx_bounds eps ρ hu.1.le).2,x_upper eps ρ i hu.1.le]
      have hm := mul_le_mul_of_nonneg_right hcoef (w_nonnegative eps ρ hu.1.le hu3 i j)
      have hw := w_linear_upper eps ρ hu.1.le hu3 i j
      have hx := (early_lower eps ρ i hu.1.le hu3).1
      have hd := (drive_bounds eps ρ i hu.1.le).1
      nlinarith [ρ.property.2])
  rw [← w_increment eps ρ i j le_rfl ht,initial_w,intervalIntegral.integral_const] at hh
  norm_num only [sub_zero,smul_eq_mul] at hh
  linarith

theorem all_acquired (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) {t : ℝ}
    (ht : 0 < t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    w eps ρ i j 0 = 0 ∧ 0 < w eps ρ i j t := by
  exact ⟨initial_w eps ρ i j,lt_of_lt_of_le (by linarith) (writer_lower eps ρ ht.le ht3 i j)⟩

/-- Full-pool derivatives and the declared algebraic deletion control.
The actual writer keeps the associate row and both writing terms. -/
theorem load_coefficients :
    (13/20 : ℝ)*(5*force 0 0-(force 0 0+force 0 1+force 0 2))/25 = -13637/2000000 ∧
    (13/20 : ℝ)*(5*force 0 1-(force 0 0+force 0 1+force 0 2))/25 = -16237/2000000 ∧
    (13/20 : ℝ)*(5*force 0 0-(force 0 0+force 0 1))/25 = 68315/10000000 ∧
    (13/20 : ℝ)*(5*force 0 1-(force 0 0+force 0 1))/25 = 55315/10000000 ∧
    (13/20 : ℝ)*(5*force 0 2-3*(force 0 0+force 0 1+force 0 2))/25 = 14937/1000000 := by
  rcases force_values with ⟨h00,h01,h02,_⟩
  norm_num [h00,h01,h02]

def fixedPause : SmallPause := ⟨1/100000,by norm_num⟩
def horizon : ℝ≥0 := ⟨3*(fixedPause : ℝ),by norm_num [fixedPause]⟩

theorem fixed_count_direction (eps : ℝ) :
    initialCount fixedPause = 2 ∧
    (∀ t ∈ Icc 0 (horizon : ℝ),need fixedPause < x eps fixedPause 0 t) ∧
    x eps fixedPause 1 horizon < need fixedPause ∧
    (∀ i j,w eps fixedPause i j 0 = 0) ∧
    (∀ i j t,0 < t → t ≤ horizon → 0 < w eps fixedPause i j t) := by
  refine ⟨initialCount_eq_two fixedPause,?_,second_endpoint_lost eps fixedPause (by rfl),
    initial_w eps fixedPause,?_⟩
  · intro t ht
    exact (need_lt_trough fixedPause).trans (first_retained eps fixedPause ht.1 ht.2)
  · intro i j t ht htH
    exact (all_acquired eps fixedPause i j ht htH).2

end
end MindFormal.A695LearningValue.Harmful
