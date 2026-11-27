import MindFormal.Tools.A595Trade.Binomial
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators

def likelihoodPlus (ρ : ℝ) (m j : ℕ) : ℝ := (m.choose j:ℝ)*(1-ρ)^j*ρ^(m-j)
def likelihoodMinus (ρ : ℝ) (m j : ℕ) : ℝ := (m.choose j:ℝ)*ρ^j*(1-ρ)^(m-j)
def countMass (ρ : ℝ) (m j : ℕ) : ℝ := (likelihoodPlus ρ m j+likelihoodMinus ρ m j)/2
def countPosterior (ρ : ℝ) (m j : ℕ) : ℝ :=
  (likelihoodPlus ρ m j-likelihoodMinus ρ m j)/(likelihoodPlus ρ m j+likelihoodMinus ρ m j)
def binomialVariance (ρ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1),2*likelihoodPlus ρ m j*likelihoodMinus ρ m j/
    (likelihoodPlus ρ m j+likelihoodMinus ρ m j)

theorem cell_variance {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A*(1-(A-B)/(A+B))^2+B*(-1-(A-B)/(A+B))^2)/2=2*A*B/(A+B) := by
  by_cases h : A+B=0
  · have hA0 : A=0 := by linarith
    have hB0 : B=0 := by linarith
    simp [hA0,hB0]
  · field_simp
    ring

theorem likelihood_nonnegative {ρ : ℝ} (hρ : ρ∈Set.Icc (0:ℝ) 1) (m j : ℕ) :
    0 ≤ likelihoodPlus ρ m j ∧ 0 ≤ likelihoodMinus ρ m j := by
  have h0 : 0 ≤ ρ := hρ.1
  have h1 : 0 ≤ 1-ρ := sub_nonneg.mpr hρ.2
  exact ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1 _)) (pow_nonneg h0 _),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg h1 _)⟩

theorem binomial_variance_is_error {ρ : ℝ} (hρ : ρ∈Set.Icc (0:ℝ) 1) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1),
      (likelihoodPlus ρ m j*(1-countPosterior ρ m j)^2+
        likelihoodMinus ρ m j*(-1-countPosterior ρ m j)^2)/2)=binomialVariance ρ m := by
  apply Finset.sum_congr rfl
  intro j _
  exact cell_variance (likelihood_nonnegative hρ m j).1 (likelihood_nonnegative hρ m j).2

theorem binomial_zero (ρ : ℝ) : binomialVariance ρ 0=1 := by
  norm_num [binomialVariance,likelihoodPlus,likelihoodMinus]

theorem likelihood_sum (ρ:ℝ) (m:ℕ) :
    (∑ j∈Finset.range (m+1),likelihoodPlus ρ m j)=1 ∧
    (∑ j∈Finset.range (m+1),likelihoodMinus ρ m j)=1 := by
  have h (a b:ℝ) : (∑ j∈Finset.range (m+1),(m.choose j:ℝ)*a^j*b^(m-j))=(a+b)^m := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · simp only [likelihoodPlus]
    rw [h]
    norm_num
  · simp only [likelihoodMinus]
    rw [h]
    norm_num

theorem count_mass_probability {ρ:ℝ} (hρ:ρ∈Set.Icc (0:ℝ) 1) (m:ℕ) :
    (∀ j,0 ≤ countMass ρ m j) ∧ (∑ j∈Finset.range (m+1),countMass ρ m j)=1 := by
  constructor
  · intro j
    exact div_nonneg (add_nonneg (likelihood_nonnegative hρ m j).1
      (likelihood_nonnegative hρ m j).2) (by norm_num)
  · simp only [countMass]
    rw [← Finset.sum_div,Finset.sum_add_distrib,(likelihood_sum ρ m).1,
      (likelihood_sum ρ m).2]
    norm_num

theorem cell_projection {A B:ℝ} (hA:0 ≤ A) (hB:0 ≤ B) (f:ℝ) :
    (A*(1-f)^2+B*(-1-f)^2)/2=
      2*A*B/(A+B)+(A+B)/2*(f-(A-B)/(A+B))^2 := by
  by_cases h:A+B=0
  · have ha:A=0 := by linarith
    have hb:B=0 := by linarith
    simp [ha,hb]
  · field_simp
    ring

theorem binomial_projection {ρ:ℝ} (hρ:ρ∈Set.Icc (0:ℝ) 1) (m:ℕ) (f:ℕ→ℝ) :
    (∑ j∈Finset.range (m+1),
      (likelihoodPlus ρ m j*(1-f j)^2+likelihoodMinus ρ m j*(-1-f j)^2)/2)=
      binomialVariance ρ m+
        ∑ j∈Finset.range (m+1),countMass ρ m j*(f j-countPosterior ρ m j)^2 := by
  unfold binomialVariance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact cell_projection (likelihood_nonnegative hρ m j).1
    (likelihood_nonnegative hρ m j).2 (f j)

theorem binomial_optimum {ρ:ℝ} (hρ:ρ∈Set.Icc (0:ℝ) 1) (m:ℕ) :
    (∀ f:ℕ→ℝ,binomialVariance ρ m ≤ 
      ∑ j∈Finset.range (m+1),
        (likelihoodPlus ρ m j*(1-f j)^2+likelihoodMinus ρ m j*(-1-f j)^2)/2) ∧
    (∑ j∈Finset.range (m+1),
      (likelihoodPlus ρ m j*(1-countPosterior ρ m j)^2+
        likelihoodMinus ρ m j*(-1-countPosterior ρ m j)^2)/2)=binomialVariance ρ m := by
  refine ⟨fun f ↦ ?_,binomial_variance_is_error hρ m⟩
  rw [binomial_projection hρ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦
    mul_nonneg ((count_mass_probability hρ m).1 j) (sq_nonneg _)))

end
end MindFormal.A640SharedReports
