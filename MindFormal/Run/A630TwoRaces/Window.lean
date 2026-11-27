import MindFormal.Run.A630TwoRaces.FirstTime
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- A first-event window may be certified with estimates valid only up
to that event. The absent and late-event branches use the upper endpoint;
the attained branch supplies its own earliest-time equality. -/
theorem prefix_first_window (a : A) (c : Bool) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω c = 0) (w : Fin (N a))
    {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (deadline : (U.toNNReal : WithTop ℝ≥0) ≤ firstQualification r a c ω →
      0 ≤ r.nativeGuard H ω a c U w)
    (before : ∀ t ∈ Icc 0 L,
      (t.toNNReal : WithTop ℝ≥0) ≤ firstQualification r a c ω →
        ∀ j, r.nativeGuard H ω a c t j < 0)
    (rivals : ∀ t ∈ Icc 0 U,
      (t.toNNReal : WithTop ℝ≥0) ≤ firstQualification r a c ω →
        ∀ j, j ≠ w → r.nativeGuard H ω a c t j < 0) :
    ∃ t, L < t ∧ t ≤ U ∧ (firstSearch r H ω a c hr).event = some (t,w) := by
  have hU0 := hL.trans hLU
  let S := firstSearch r H ω a c hr
  cases hit : S.event with
  | none =>
    have hH : (H : WithTop ℝ≥0) ≤ firstQualification r a c ω := by
      apply le_of_not_gt
      intro hh
      have he := (firstQualification_native_le r a c H ω hr le_rfl).mp hh.le
      change firstTime S ≤ _ at he
      simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at he
    have hq := deadline ((WithTop.coe_le_coe.mpr
      (Real.toNNReal_le_iff_le_coe.mpr hU)).trans hH)
    exact False.elim ((S.deferred hit U ⟨hU0,hU⟩ w).not_ge hq)
  | some p =>
    have ht := S.attained p.1 p.2 hit
    have hq := firstQualification_of_event r a c H ω hr hit
    have htU : p.1 ≤ U := by
      by_contra hn
      have hUp : U.toNNReal ≤ p.1.toNNReal := Real.toNNReal_mono (le_of_not_ge hn)
      have hg := deadline (by rw [hq]; exact WithTop.coe_le_coe.mpr hUp)
      exact (S.earliest p.1 p.2 hit U hU0 (lt_of_not_ge hn) w).not_ge hg
    have htL : L < p.1 := by
      by_contra hn
      exact (before p.1 ⟨ht.1,le_of_not_gt hn⟩ (by rw [hq]) p.2).not_ge ht.2.2
    have hw : p.2 = w := by
      by_contra hn
      exact (rivals p.1 ⟨ht.1,htU⟩ (by rw [hq]) p.2 hn).not_ge ht.2.2
    exact ⟨p.1,htL,htU, congrArg some (Prod.ext rfl hw)⟩

end
end MindFormal.A630TwoRaces
