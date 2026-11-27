import MindFormal.Run.CompanionAttention.NativeClock

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

/-- Release induction permits a different selected content at each release.
Only qualification and strict score inequalities are supplied. -/
theorem selected_releases {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule guard score H ρ) (who : ℕ → Fin N)
    (qualifies : ∀ k : ℕ, (k : ℝ) * ρ ≤ H → 0 ≤ guard ((k : ℝ) * ρ) (who k))
    (dominates : ∀ k : ℕ, (k : ℝ) * ρ ≤ H → ∀ j, j ≠ who k →
      0 ≤ guard ((k : ℝ) * ρ) j → score ((k : ℝ) * ρ) j < score ((k : ℝ) * ρ) (who k)) :
    ∀ k : ℕ, (k : ℝ) * ρ ≤ H → (S.search k).event = some ((k : ℝ) * ρ, who k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hr : S.release 0 = 0 := S.initial_release
    have he := search_at_release (S.search 0) (who 0)
      (by simpa only [hr, Nat.cast_zero, zero_mul] using hk)
      (by simpa only [Nat.cast_zero, zero_mul, hr] using qualifies 0 hk)
      (by simpa only [Nat.cast_zero, zero_mul, hr] using dominates 0 hk)
    simpa only [Nat.cast_zero, zero_mul, hr] using he
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * ρ ≤ H := by
      have hp := S.positive_pause
      push_cast at hk
      nlinarith
    have hr : S.release (k + 1) = ((k + 1 : ℕ) : ℝ) * ρ := by
      rw [S.next_release k _ _ (ih hk')]
      push_cast
      ring
    rw [← hr] at hk ⊢
    apply search_at_release (S.search (k + 1)) (who (k + 1)) hk
    · simpa only [hr] using qualifies (k + 1) (by rwa [hr] at hk)
    · simpa only [hr] using dominates (k + 1) (by rwa [hr] at hk)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Actual awareness/readout margins, including every competing content,
derive the native IV itinerary. No record or winning label is assumed. -/
theorem native_selected_releases (a : A) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ who : ℕ → Fin (N a), E.observed.release a ω true = 0 →
      (∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H →
        (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (((k : ℝ) * (E.observed.member a).pause true).toNNReal) ω) (who k) ∧
        (E.observed.member a).reads.attentionBar ≤
          nativeScore E a ω (who k) (((k : ℝ) * (E.observed.member a).pause true).toNNReal)) →
      (∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H → ∀ j, j ≠ who k →
        nativeScore E a ω j (((k : ℝ) * (E.observed.member a).pause true).toNNReal) <
          nativeScore E a ω (who k) (((k : ℝ) * (E.observed.member a).pause true).toNNReal)) →
      ∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H →
        ((nativeClock E a H ω true).search k).event =
          some ((k : ℝ) * (E.observed.member a).pause true, who k) := by
  filter_upwards [native_guard_actual E] with ω hg who hfree hqual hscore
  apply selected_releases
  · intro k hk
    have ht : (k : ℝ) * (E.observed.member a).pause true ∈ Icc (0 : ℝ) H :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (E.observed.pause_positive a true).le, hk⟩
    rw [native_clock_guard E a H ω _ ht, hg, hfree, NNReal.coe_zero, sub_zero]
    exact le_min (le_min (sub_nonneg.mpr (hqual k hk).1)
      (sub_nonneg.mpr (hqual k hk).2)) ht.1
  · intro k hk j hj _
    have ht : (k : ℝ) * (E.observed.member a).pause true ∈ Icc (0 : ℝ) H :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (E.observed.pause_positive a true).le, hk⟩
    rw [native_clock_score E a H ω _ ht, native_clock_score E a H ω _ ht]
    exact hscore k hk j hj

end
end MindFormal.A881NativeBudgets
