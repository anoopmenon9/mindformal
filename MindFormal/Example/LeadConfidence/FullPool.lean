import MindFormal.Example.LeadConfidence.Experiment
import MindFormal.Example.LeadConfidence.WriterCoefficients
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The answer supports retain the entire background pool: sigma one,
four zero reference supports, and the two positive prepared supports. -/
theorem baseline_targets {d : ℝ} (hd : |d|<3/5) :
    pool 1 (baseline d)=10/3 ∧
      normalizedTarget 1 (1/20) (baseline d) 0=(3/5+d)/2 ∧
      normalizedTarget 1 (1/20) (baseline d) 1=(3/5-d)/2 ∧
      ∀ i : Fin 6, i≠0 → i≠1 → normalizedTarget 1 (1/20) (baseline d) i=0 := by
  have hh := abs_lt.mp hd
  have hp : pool 1 (baseline d)=10/3 := by
    norm_num [pool,baseline,Fin.sum_univ_succ]
  refine ⟨hp,?_,?_,?_⟩
  · unfold normalizedTarget
    rw [hp]
    have he : ((7/6+5*d/3)/(10/3)-1/20)=(3/5+d)/2 := by ring
    simp only [baseline,ite_true,he,max_eq_left (by linarith : 0 ≤ (3/5+d)/2)]
  · unfold normalizedTarget
    rw [hp]
    have he : ((7/6-5*d/3)/(10/3)-1/20)=(3/5-d)/2 := by ring
    change max ((7/6-5*d/3)/(10/3)-1/20) 0 = (3/5-d)/2
    rw [he,max_eq_left (by linarith : 0 ≤ (3/5-d)/2)]
  · intro i h0 h1
    simp [normalizedTarget,baseline,h0,h1]

/-- All native input modes differ from the zero-primary reference by at most
two auxiliary units at each port, including both returned ports. -/
theorem input_difference {ρ : ℝ} (hρ : 0≤ρ) (d t : ℝ)
    (h : FiniteActionHistory (Fin 6)) (i : Fin 6) :
    |input d ρ t h i-baseline d i|≤2*ρ := by
  have hr := returnInput_bounds hρ (TaskPreparations.pulseMark (1/2) t h) i
  by_cases hi4 : i=4
  · subst i
    have hz : returnInput ρ (TaskPreparations.pulseMark (1/2) t h) 4=0 := by
      cases TaskPreparations.pulseMark (1/2) t h <;> norm_num [returnInput]
    simp only [input,ite_true,hz,add_zero,add_sub_cancel_left]
    rw [abs_mul,abs_of_nonneg hρ,abs_of_nonneg (by linarith [Real.neg_one_le_sin t])]
    nlinarith [mul_nonneg hρ (sub_nonneg.mpr (Real.sin_le_one t))]
  · by_cases hi5 : i=5
    · subst i
      have hz : returnInput ρ (TaskPreparations.pulseMark (1/2) t h) 5=0 := by
        cases TaskPreparations.pulseMark (1/2) t h <;> norm_num [returnInput]
      norm_num [input,hz]
      rw [abs_of_nonneg hρ,abs_of_nonneg (by linarith [Real.neg_one_le_cos t])]
      nlinarith [mul_nonneg hρ (sub_nonneg.mpr (Real.cos_le_one t))]
    · simp only [input,ite_eq_right hi4,ite_eq_right hi5,add_zero,add_sub_cancel_left]
      exact (abs_of_nonneg hr.1).trans_le hr.2

/-- A uniform support error gives a uniform complete-pool target error,
including the four unreported contents. No observed-only denominator is used. -/
theorem baseline_target_error {d η : ℝ} (hd : |d|<3/5) (hη : 0≤η)
    (Z : Fin 6 → ℝ) (hZ : ∀ i, 0≤Z i)
    (error : ∀ i, |Z i-baseline d i|≤η) (i : Fin 6) :
    |normalizedTarget 1 (1/20) Z i-normalizedTarget 1 (1/20) (baseline d) i|≤7*η := by
  have hp := (baseline_targets hd).1
  have hbase := baseline_bounds hd
  have hb := comparison_target_bound (g := 1/20) (by norm_num : (0:ℝ)<1) Z (baseline d) (fun _ ↦ η)
    hZ (fun i ↦ (hbase i).1) error i
  have hden : 1≤comparisonPool 1 (baseline d) (fun _ ↦ η) := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hshare : baseline d i / pool 1 (baseline d)≤1 := by
    rw [hp]
    apply (div_le_one (by norm_num)).mpr
    linarith [(hbase i).2]
  have hnum : η+baseline d i/pool 1 (baseline d)*(∑ _j : Fin 6,η)≤7*η := by
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hshare) hη]
  apply hb.trans
  change _/comparisonPool 1 (baseline d) (fun _ ↦ η)≤_
  have hdenpos := comparisonPool_pos (by norm_num : (0:ℝ)<1) (baseline d) (fun _ ↦ η)
  apply (div_le_iff₀ hdenpos).mpr
  exact hnum.trans (le_mul_of_one_le_right (by positivity) hden)

end
end MindFormal.LeadConfidence
