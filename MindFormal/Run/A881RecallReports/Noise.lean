import MindFormal.Run.A881NativeBudgets.NoiseBudget
import MindFormal.Run.A881RecallReports.RecallComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

abbrev RecallCoord (a : A) :=
  CountableContinuationRepair.Coord (N := N) (n := n) (V := V) (Λ := Λ) a

def noiseBill (a : A) (H : ℝ≥0) (b G : RecallCoord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) : ℝ :=
  ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))

/-- Sequential exclusion pays preparation once. Neither of the two
original-row batteries assumes independence of the preparations or paths. -/
theorem two_native_noise_budgets (aH aL : A) (H : ℝ≥0)
    (bH GH : RecallCoord (N := N) (n := n) (V := V) (Λ := Λ) aH → ℝ)
    (bL GLo : RecallCoord (N := N) (n := n) (V := V) (Λ := Λ) aL → ℝ)
    (hbH : ∀ c, 0 < bH c) (hbL : ∀ c, 0 < bL c)
    (P : Set Ω) (hP : MeasurableSet P) (εP : ℝ) (hp : 1 - εP ≤ μ.real P)
    (hrowH : ∀ ω ∈ P, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member aH).amplitude
        (E.observed.path aH t ω, E.observed.input t ω aH, E.observed.rawMode t ω aH) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (GH c ^ 2))
    (hrowL : ∀ ω ∈ P, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member aL).amplitude
        (E.observed.path aL t ω, E.observed.input t ω aL, E.observed.rawMode t ω aL) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (GLo c ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P ∧
      1 - min 1 (min 1 (εP + noiseBill aH H bH GH) + noiseBill aL H bL GLo) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧
        (∀ c (t : ℝ≥0), t ≤ H → |CompleteProjection.coordinateInnovation E aH c t ω| < bH c) ∧
        (∀ c (t : ℝ≥0), t ≤ H → |CompleteProjection.coordinateInnovation E aL c t ω| < bL c) := by
  obtain ⟨gH, hmH, hsubH, hpH, hgH⟩ :=
    A881NativeBudgets.native_noise_budget E aH H bH GH hbH P hP hp hrowH hQ
  obtain ⟨good, hm, hsub, hprob, hg⟩ :=
    A881NativeBudgets.native_noise_budget E aL H bL GLo hbL gH hmH hpH
      (fun ω hω t ht c ↦ hrowL ω (hsubH hω) t ht c) (Filter.Eventually.of_forall fun _ ↦ True.intro)
  exact ⟨good, hm, hsub.trans hsubH, hprob, fun ω hω ↦
    ⟨(hgH ω (hsub hω)).1, (hgH ω (hsub hω)).2, (hg ω hω).2⟩⟩

omit [Countable J] in
theorem shifted_activity_noise (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω)
    (b : ℝ) (hb : ∀ t : ℝ≥0, t ≤ H →
      |CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω| < b)
    (s : ℝ) (hsH : s ≤ H) :
    ∀ t ∈ Icc s H, |innovationPath E a i ω t - innovationPath E a i ω s| ≤ 2 * b := by
  intro t ht
  have hst : s.toNNReal ≤ H := by rw [Real.toNNReal_le_iff_le_coe]; exact hsH
  have htt : t.toNNReal ≤ H := by rw [Real.toNNReal_le_iff_le_coe]; exact ht.2
  have htri := abs_sub (CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t.toNNReal ω)
    (CompleteProjection.coordinateInnovation E a (.inr (.inl i)) s.toNNReal ω)
  change |CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t.toNNReal ω -
    CompleteProjection.coordinateInnovation E a (.inr (.inl i)) s.toNNReal ω| ≤ 2 * b
  linarith [hb s.toNNReal hst, hb t.toNNReal htt]

end
end MindFormal.A881RecallReports
