import MindFormal.Run.A641Awareness.CompleteProjection

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.CompleteProjected
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Vanishing loading is imposed on the actual sum of the original source
rows. It implies vanishing innovation without any independence between
receiver coordinates or members. -/
theorem zero_noise (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H : ℝ≥0)
    (hl : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, CountableScopeRepair.CompleteProjection.loading E a
        (ProjectedHistory.rowFunctional i b) (t, ω) j = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, noise E a i b t ω = 0 := by
  simpa only [noise, Real.toNNReal_coe] using
    CountableScopeRepair.OriginalWindows.path_zero_of_loading
      (fun k ↦ CountableScopeRepair.CompleteProjection.window E a
        (ProjectedHistory.rowFunctional i b) H k)
      (CountableScopeRepair.CompleteProjection.window_covers E a
        (ProjectedHistory.rowFunctional i b) H) hl

/-- Exact retention for a complete causal continuation. Its clocks,
nonconstant gain, III banks and feedback are not frozen. Only the printed
transverse forcing and original projected loading vanish. -/
theorem retention
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none)
    {D : A → Type*} [∀ a, Finite (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
    (H : ℝ≥0)
    (hl : ∀ a i d, ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, CountableScopeRepair.CompleteProjection.loading E a
        (ProjectedHistory.rowFunctional i (b a d)) (t, ω) j = 0) :
    ∀ᵐ ω ∂μ, ∀ a i (t : ℝ≥0), t ≤ H →
      (∀ s ∈ Icc (0 : ℝ) t, vectorForcing E a ω i (b a) s = 0) →
      vector E a ω i (b a) t =
        doseRetention (loss E a ω i) t • vector E a ω i (b a) 0 := by
  have hn := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    ae_all_iff.mpr fun d ↦ zero_noise E a i (b a d) H (hl a i d)
  filter_upwards [hn,noise_window E,projection_history E,E.equations.coverage,
    E.normal.net,E.normal.lower_absent,E.normal.upper_absent]
    with ω hn hw he hc hnet hlow hupp a i t ht hf
  obtain ⟨k,hk⟩ := hc H
  have hz (d : D a) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      projectedNoise E k a ω i (b a d) s = 0 := by
    have hsH : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
    have hh := hw k a H hk i (b a d) s.toNNReal hsH
    rw [Real.coe_toNNReal _ hs.1] at hh
    exact hh.trans (by simpa only [Real.coe_toNNReal _ hs.1] using hn a i d s.toNNReal hsH)
  have hp (d : D a) (s : ℝ) : projectedPush E a ω i (b a d) s = 0 := by
    unfold projectedPush
    apply Finset.sum_eq_zero
    intro j _
    rw [hnet a s.toNNReal,Pi.sub_apply,hlow a _ (lower a i j),hupp a _ (upper a i j)]
    ring
  ext d
  change row E a ω i (b a d) t = doseRetention (loss E a ω i) t * row E a ω i (b a d) 0
  have hh := he k a t (ht.trans hk) i (b a d)
  have hF : forcingDose E a ω i (b a d) t = 0 := by
    unfold forcingDose
    calc
      _ = ∫ _s in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.coe_nonneg] at hs
        have hh := congrArg (fun v : EuclideanSpace ℝ (D a) ↦ v d) (hf s hs)
        change forcing E a ω i (b a d) s = 0 at hh
        simp only [hh,mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hN : byParts E a ω i (projectedNoise E k a ω i (b a d)) t = 0 := by
    unfold byParts
    rw [hz d t ⟨t.coe_nonneg,le_rfl⟩]
    have hi : (∫ s in (0 : ℝ)..(t : ℝ),
        doseKernel (loss E a ω i) t s * loss E a ω i s *
          projectedNoise E k a ω i (b a d) s) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le t.coe_nonneg] at hs
          simp only [hz d s hs,mul_zero]
        _ = 0 := intervalIntegral.integral_zero
    rw [hi,sub_self]
  have hP : byParts E a ω i (projectedPush E a ω i (b a d)) t = 0 := by
    simp only [byParts,hp,mul_zero,intervalIntegral.integral_zero,sub_self]
  simpa only [hF,hN,hP,add_zero] using hh

end
end MindFormal.A641Awareness.CompleteProjected
