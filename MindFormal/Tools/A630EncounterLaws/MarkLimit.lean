import MindFormal.Tools.A630EncounterLaws.Calendar

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Page A617Market A640Standards.KernelError

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Convergence of the complete mark laws pays both the state-law error
and the independently vanishing uniform mark-kernel error. -/
theorem marks_tendsto (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (π : Measure X) [IsProbabilityMeasure π]
    (M : ℕ → Kernel X Y) [∀ n, IsMarkovKernel (M n)]
    (R : Kernel X Y) [IsMarkovKernel R]
    (states : Tendsto (fun n ↦ totalVariation (P n) π) atTop (nhds 0))
    (δ : ℕ → ℝ) (rows : ∀ n x, totalVariation (M n x) (R x) ≤ δ n)
    (vanishing : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n ↦ totalVariation (M n ∘ₘ P n) (R ∘ₘ π)) atTop (nhds 0) := by
  have bound (n : ℕ) : totalVariation (M n ∘ₘ P n) (R ∘ₘ π) ≤
      totalVariation (P n) π+δ n := by
    have ht := totalVariation_triangle (M n ∘ₘ P n) (R ∘ₘ P n) (R ∘ₘ π)
    have hr := row_error (M n) R (P n) (rows n)
    have hc := channel_tv (P n) π R
    linarith
  exact squeeze_zero (fun _ ↦ totalVariation_nonnegative _ _) bound
    (by simpa only [add_zero] using states.add vanishing)

/-- Positive limiting free mass makes normalization continuous in TV.
The actual free mass becomes positive as a consequence of the complete
mark error, rather than an extra per-round assumption. -/
theorem free_tendsto (P : ℕ → Measure Y) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Y) [IsProbabilityMeasure Q] (free : Set Y) (hf : MeasurableSet free)
    (positive : 0 < Q.real free)
    (converges : Tendsto (fun n ↦ totalVariation (P n) Q) atTop (nhds 0)) :
    (∀ᶠ n in atTop, 0 < (P n).real free) ∧
    Tendsto (fun n ↦ totalVariation (cond (P n) free) (cond Q free)) atTop (nhds 0) := by
  have close : ∀ᶠ n in atTop, totalVariation (P n) Q < Q.real free/2 :=
    converges.eventually (gt_mem_nhds (half_pos positive))
  have mass : ∀ᶠ n in atTop, Q.real free/2 ≤ (P n).real free := by
    filter_upwards [close] with n hn
    have hm := (totalVariation_attained (P n) Q).2 free hf
    linarith [(abs_le.mp hm).1]
  refine ⟨mass.mono (fun _ h ↦ (half_pos positive).trans_le h),?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε' : 0 < ε*(Q.real free/2)/2 := by positivity
  have small := converges.eventually (gt_mem_nhds hε')
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mass.and small)
  refine ⟨N,fun n hn ↦ ?_⟩
  obtain ⟨hm,hs⟩ := hN n hn
  have hp : (P n) free ≠ 0 := by
    intro h
    simp only [measureReal_def,h,ENNReal.toReal_zero] at hm
    change Q.real free/2 ≤ 0 at hm
    linarith
  have hq : Q free ≠ 0 := by
    intro h
    simp only [measureReal_def,h,ENNReal.toReal_zero] at positive
    linarith
  have := cond_isProbabilityMeasure hp
  have := cond_isProbabilityMeasure hq
  have hb := (A640SharedReports.conditional_tv_lowerfree (P n) Q free hf
    (half_pos positive) hm (by linarith : Q.real free/2 ≤ Q.real free) le_rfl).trans
      (min_le_right _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariation_nonnegative _ _)]
  apply hb.trans_lt
  apply (div_lt_iff₀ (half_pos positive)).mpr
  linarith

/-- Reading actual acts from complete free records preserves the limit.
The read can retain no-act and every output rival; it need not be injective. -/
theorem projected_free_tendsto {D : Type*} [MeasurableSpace D]
    (P : ℕ → Measure Y) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Y) [IsProbabilityMeasure Q] (free : Set Y) (hf : MeasurableSet free)
    (positive : 0 < Q.real free)
    (converges : Tendsto (fun n ↦ totalVariation (P n) Q) atTop (nhds 0))
    (act : Y → D) (ha : Measurable act) :
    Tendsto (fun n ↦ totalVariation ((cond (P n) free).map act)
      ((cond Q free).map act)) atTop (nhds 0) := by
  obtain ⟨mass,hcond⟩ := free_tendsto P Q free hf positive converges
  have hq : Q free ≠ 0 := by
    intro h
    simp only [measureReal_def,h,ENNReal.toReal_zero] at positive
    linarith
  have := cond_isProbabilityMeasure hq
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (mass.and (hcond.eventually (gt_mem_nhds hε)))
  refine ⟨N,fun n hn ↦ ?_⟩
  obtain ⟨hp,he⟩ := hN n hn
  have hp' : (P n) free ≠ 0 := by
    intro h
    simp only [measureReal_def,h,ENNReal.toReal_zero] at hp
    linarith
  have := cond_isProbabilityMeasure hp'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariation_nonnegative _ _)]
  exact (map_tv _ _ act ha).trans_lt he

end
end MindFormal.A630EncounterLaws
