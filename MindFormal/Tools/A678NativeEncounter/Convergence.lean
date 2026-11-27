import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A617Market Page

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem channel_converges (K : Kernel X Y) [IsMarkovKernel K]
    (P : ℕ → Measure X) (Q : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (h : Tendsto (fun n ↦ totalVariation (P n) Q) atTop (𝓝 0)) :
    Tendsto (fun n ↦ totalVariation (K ∘ₘ P n) (K ∘ₘ Q)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ totalVariation_nonnegative _ _) (fun n ↦ channel_tv (P n) Q K) h

theorem event_converges (P : ℕ → Measure Y) (Q : Measure Y)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (h : Tendsto (fun n ↦ totalVariation (P n) Q) atTop (𝓝 0))
    (E : Set Y) (he : MeasurableSet E) :
    Tendsto (fun n ↦ (P n).real E) atTop (𝓝 (Q.real E)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) h
  simpa only [Real.norm_eq_abs] using (totalVariation_attained (P n) Q).2 E he

/-- The positive limiting denominator gives eventual positive free mass.
Every complete free-record event converges by the actual ratio identity. -/
theorem free_converges (K : Kernel X Y) [IsMarkovKernel K]
    (P : ℕ → Measure X) (Q : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (h : Tendsto (fun n ↦ totalVariation (P n) Q) atTop (𝓝 0))
    (free : Set Y) (hf : MeasurableSet free) (positive : 0 < (K ∘ₘ Q).real free) :
    (∀ᶠ n in atTop, 0 < (K ∘ₘ P n).real free) ∧
      ∀ E, MeasurableSet E →
        Tendsto (fun n ↦ (cond (K ∘ₘ P n) free).real E) atTop
          (𝓝 ((cond (K ∘ₘ Q) free).real E)) := by
  have hc := channel_converges K P Q h
  have hd := event_converges (fun n ↦ K ∘ₘ P n) (K ∘ₘ Q) hc free hf
  refine ⟨hd.eventually (eventually_gt_nhds positive), ?_⟩
  intro E he
  simp_rw [A640Standards.KernelError.conditional_real _ free E hf]
  exact (event_converges (fun n ↦ K ∘ₘ P n) (K ∘ₘ Q) hc
    (free ∩ E) (hf.inter he)).div hd positive.ne'

end
end MindFormal.A678NativeEncounter
