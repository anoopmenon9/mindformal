import MindFormal.Tools.A640SharedReports.Binomial
import MindFormal.Tools.A640SharedReports.FiniteRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set
open scoped BigOperators

theorem cell_mean {A B:ℝ} (hA:0≤A) (hB:0≤B) :
    (A+B)/2*((A-B)/(A+B))=(A-B)/2 := by
  by_cases h:A+B=0
  · have ha:A=0:=by linarith
    have hb:B=0:=by linarith
    simp [ha,hb]
  · field_simp

theorem posterior_bounded {ρ:ℝ} (hρ:ρ∈Icc (0:ℝ) 1) (m j:ℕ) :
    |countPosterior ρ m j|≤1 := by
  have ha:=(likelihood_nonnegative hρ m j).1
  have hb:=(likelihood_nonnegative hρ m j).2
  unfold countPosterior
  by_cases h:likelihoodPlus ρ m j+likelihoodMinus ρ m j=0
  · simp [h]
  · have hp:0<likelihoodPlus ρ m j+likelihoodMinus ρ m j:=lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hp]
      linarith
    · rw [div_le_iff₀ hp]
      linarith

theorem posterior_centered {ρ:ℝ} (hρ:ρ∈Icc (0:ℝ) 1) (m:ℕ) :
    (∑ j∈Finset.range (m+1),countMass ρ m j*countPosterior ρ m j)=0 := by
  have hcell (j:ℕ):countMass ρ m j*countPosterior ρ m j=
      (likelihoodPlus ρ m j-likelihoodMinus ρ m j)/2 :=
    cell_mean (likelihood_nonnegative hρ m j).1 (likelihood_nonnegative hρ m j).2
  simp_rw [hcell]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,(likelihood_sum ρ m).1,(likelihood_sum ρ m).2]
  norm_num

theorem posterior_variance {ρ:ℝ} (hρ:ρ∈Icc (0:ℝ) 1) (m:ℕ) :
    (∑ j∈Finset.range (m+1),countMass ρ m j*(1-countPosterior ρ m j^2))=
      binomialVariance ρ m := by
  have h:=binomial_projection hρ m (fun _ ↦ 0)
  have he:(∑ j∈Finset.range (m+1),
      (likelihoodPlus ρ m j*(1-(0:ℝ))^2+likelihoodMinus ρ m j*(-1-0)^2)/2)=1 := by
    simpa only [sub_zero,one_pow,neg_one_sq,mul_one,countMass] using (count_mass_probability hρ m).2
  rw [he] at h
  have hs:(∑ j∈Finset.range (m+1),countMass ρ m j*(1-countPosterior ρ m j^2))=
      1-∑ j∈Finset.range (m+1),countMass ρ m j*countPosterior ρ m j^2 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,(count_mass_probability hρ m).2]
  rw [hs]
  simp only [zero_sub,neg_sq] at h
  linarith

/-- Each count is the retained sufficient statistic for one comparison
channel; independent kinds use their product law. The execution map is the
actual map of both records, not an assumed optimal forecast. -/
theorem group_channel_projection {ρA ρB:ℝ} (hA:ρA∈Icc (0:ℝ) 1) (hB:ρB∈Icc (0:ℝ) 1)
    (k l:ℕ) (z0 a b c:ℝ) (f:Fin (k+1)→Fin (l+1)→ℝ) :
    finiteRisk (fun i:Fin (k+1) ↦ countMass ρA k i)
      (fun j:Fin (l+1) ↦ countMass ρB l j)
      (fun i:Fin (k+1) ↦ countPosterior ρA k i)
      (fun j:Fin (l+1) ↦ countPosterior ρB l j) z0 a b c f=
      missingRisk a b c (binomialVariance ρA k) (binomialVariance ρB l)+
        finiteExecution (fun i:Fin (k+1) ↦ countMass ρA k i)
          (fun j:Fin (l+1) ↦ countMass ρB l j)
          (fun i:Fin (k+1) ↦ countPosterior ρA k i)
          (fun j:Fin (l+1) ↦ countPosterior ρB l j) z0 a b c f := by
  have hma:(∑ i:Fin (k+1),countMass ρA k i)=1 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (count_mass_probability hA k).2
  have hmb:(∑ j:Fin (l+1),countMass ρB l j)=1 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (count_mass_probability hB l).2
  have hca:(∑ i:Fin (k+1),countMass ρA k i*countPosterior ρA k i)=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ ↦ countMass ρA k j*countPosterior ρA k j)]
    exact posterior_centered hA k
  have hcb:(∑ j:Fin (l+1),countMass ρB l j*countPosterior ρB l j)=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ ↦ countMass ρB l j*countPosterior ρB l j)]
    exact posterior_centered hB l
  have hva:residualVariance (fun i:Fin (k+1) ↦ countMass ρA k i)
      (fun i:Fin (k+1) ↦ countPosterior ρA k i)=binomialVariance ρA k := by
    unfold residualVariance
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ ↦ countMass ρA k j*(1-countPosterior ρA k j^2))]
    exact posterior_variance hA k
  have hvb:residualVariance (fun j:Fin (l+1) ↦ countMass ρB l j)
      (fun j:Fin (l+1) ↦ countPosterior ρB l j)=binomialVariance ρB l := by
    unfold residualVariance
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ ↦ countMass ρB l j*(1-countPosterior ρB l j^2))]
    exact posterior_variance hB l
  simpa only [hva,hvb] using finite_projection _ _ _ _ hma hmb hca hcb z0 a b c f
end
end MindFormal.A640SharedReports
