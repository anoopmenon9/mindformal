import MindFormal.Run.A881RecallReports.Noise

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Whole one-sided recall comparison with the actual original-row bill.
The preparation supplies complete numerator/pool and all-rival margins,
not an action, winner, target equality or successful noise tube. -/
theorem native_recall_priced
    (aH aL : A) (iH : Fin (N aH)) (iL : Fin (N aL)) (H : ℝ≥0) (kH kL : ℕ)
    (s zH zL Jlo Splus Jhi Sminus : ℝ)
    (bH GH : RecallCoord (N := N) (n := n) (V := V) (Λ := Λ) aH → ℝ)
    (bL GLo : RecallCoord (N := N) (n := n) (V := V) (Λ := Λ) aL → ℝ)
    (hbH : ∀ c, 0 < bH c) (hbL : ∀ c, 0 < bL c)
    (hHlo : (E.normal.range aH).lower (.inr (.inl iH)) = some 0)
    (hHup : (E.normal.range aH).upper (.inr (.inl iH)) = none)
    (hLlo : (E.normal.range aL).lower (.inr (.inl iL)) = some 0)
    (hLup : (E.normal.range aL).upper (.inr (.inl iL)) = none)
    (hs : 0 ≤ s) (hsH : s ≤ H)
    (hHbelow : zH < (E.observed.member aH).reads.actionBar + 4 * (2 * bH (.inr (.inl iH))))
    (hHabove : (E.observed.member aH).reads.actionBar + 4 * (2 * bH (.inr (.inl iH))) <
      lowerShare E aH Jlo Splus)
    (hLbelow : zL < (E.observed.member aL).reads.actionBar - 4 * (2 * bL (.inr (.inl iL))))
    (hhorizon : s + latestRecall E aH zH Jlo Splus (2 * bH (.inr (.inl iH))) ≤ H)
    (hgap : 0 < earliestRecall E aL zL Jhi Sminus (2 * bL (.inr (.inl iL))) ((H : ℝ) - s) -
      latestRecall E aH zH Jlo Splus (2 * bH (.inr (.inl iH))))
    (P : Set Ω) (hP : MeasurableSet P) (εP : ℝ) (hprob : 1 - εP ≤ μ.real P)
    (hrowH : ∀ ω ∈ P, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member aH).amplitude
        (E.observed.path aH t ω, E.observed.input t ω aH, E.observed.rawMode t ω aH) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (GH c ^ 2))
    (hrowL : ∀ ω ∈ P, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member aL).amplitude
        (E.observed.path aL t ω, E.observed.input t ω aL, E.observed.rawMode t ω aL) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (GLo c ^ 2))
    (hprep : ∀ ω ∈ P,
      HighRecallGeometry E aH iH H kH s zH Jlo Splus (2 * bH (.inr (.inl iH))) ω ∧
      LowRecallGeometry E aL iL H kL s zL Jhi Sminus (2 * bL (.inr (.inl iL))) ω) :
    let ε := min 1 (min 1 (εP + noiseBill aH H bH GH) + noiseBill aL H bL GLo)
    let hi := latestRecall E aH zH Jlo Splus (2 * bH (.inr (.inl iH)))
    let lo := earliestRecall E aL zL Jhi Sminus (2 * bL (.inr (.inl iL))) ((H : ℝ) - s)
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P ∧ 1 - ε ≤ μ.real good ∧
      ∀ᵐ ω ∂μ, ω ∈ good →
        (∃ t ∈ Icc s (s + hi), ((nativeClock E aH H ω false).search kH).event = some (t, iH)) ∧
        lo ≤ nativeDeadline E aL H kL s ω ∧
        (upperShare E aL Jhi Sminus ≤ (E.observed.member aL).reads.actionBar -
            4 * (2 * bL (.inr (.inl iL))) →
          ((nativeClock E aL H ω false).search kL).event = none)) ∧
    (lo - hi) * (1 - ε) - ((H : ℝ) - s) * ε ≤
      ∫ ω, nativeFirstDeadline E aL iL H s ω - nativeFirstDeadline E aH iH H s ω ∂μ := by
  dsimp only
  obtain ⟨good, hm, hsub, hp, hg⟩ := two_native_noise_budgets E aH aL H bH GH bL GLo
    hbH hbL P hP εP hprob hrowH hrowL (Filter.Eventually.of_forall fun _ ↦ True.intro)
  have hgood (ω : Ω) (hω : ω ∈ good) :
      HighRecallPremises E aH iH H kH s zH Jlo Splus (2 * bH (.inr (.inl iH))) ω ∧
      LowRecallPremises E aL iL H kL s zL Jhi Sminus (2 * bL (.inr (.inl iL))) ω := by
    obtain ⟨pH, pL⟩ := hprep ω (hsub hω)
    refine ⟨{ toHighRecallGeometry := pH, noise := ?_ },
      { toLowRecallGeometry := pL, noise := ?_ }⟩
    · exact shifted_activity_noise E aH iH H ω _ ((hg ω hω).2.1 (.inr (.inl iH))) s hsH
    · exact shifted_activity_noise E aL iL H ω _ ((hg ω hω).2.2 (.inr (.inl iL))) s hsH
  obtain ⟨hpath, hmean⟩ := native_recall_comparison E aH aL iH iL H kH kL s zH zL
    Jlo Splus Jhi Sminus _ _ _ hHlo hHup hLlo hLup hs hsH
    (mul_nonneg (by norm_num) (hbH _).le) (mul_nonneg (by norm_num) (hbL _).le)
    hHbelow hHabove hLbelow hhorizon hgap good hm hp hgood
  exact ⟨⟨good, hm, hsub, hp, hpath⟩, hmean⟩

end
end MindFormal.A881RecallReports
