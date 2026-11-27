import MindFormal.Run.A641Practice.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

omit [Fintype C] in
theorem presence_rate_change (d : MindDriftData C n T Λ)
    (s : MindState C n T Λ) (rate' : Λ → ℝ) (j : C) :
    assembledPresenceRate {d with rate := rate'} s j-assembledPresenceRate d s j =
      ∑ l, d.presenceDerivative (mindTrace s j) l*(rate' l-d.rate l)*
        (mindActivity s j-mindTrace s j l) := by
  dsimp only [assembledPresenceRate]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The changed-rate forecast contains every sender and every trace.
At nonzero value it changes the original III residual immediately. -/
theorem forecast_rate_change (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (rate' : Λ → ℝ) (a : T) (b : Fin n) :
    assembledResidual {d with rate := rate'} u s a b-assembledResidual d u s a b =
      ∑ j, (∑ l, d.presenceDerivative (mindTrace s j) l*(rate' l-d.rate l)*
        (mindActivity s j-mindTrace s j l))*mindValue s j b a := by
  calc
    _ = ∑ j, (assembledPresenceRate {d with rate := rate'} s j-
        assembledPresenceRate d s j)*mindValue s j b a := by
      dsimp only [assembledResidual]
      have he : ∀ j, ((assembledPresenceRate {d with rate := rate'} s j-
          d.presence (mindTrace s j)/d.τ a)*mindValue s j b a-
        (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ a)*mindValue s j b a) =
        (assembledPresenceRate {d with rate := rate'} s j-
          assembledPresenceRate d s j)*mindValue s j b a := by intro j; ring
      simp_rw [← he]
      rw [Finset.sum_sub_distrib]
      ring
    _ = _ := by simp_rw [presence_rate_change]

theorem trace_rate_value_change (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (rate' : Λ → ℝ) (i : C) (a : T) (b : Fin n) :
    assembledDrift {d with rate := rate'} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i)*d.η b*
        (d.response (assembledResidual {d with rate := rate'} u s a) b-
          d.response (assembledResidual d u s a) b) := by
  dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  ring

theorem trace_rate_relation_change (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (rate' : Λ → ℝ) (i j : C) :
    assembledDrift {d with rate := rate'} u q s (.inl (i,j))-
      assembledDrift d u q s (.inl (i,j)) =
      (d.gain (fun a b ↦ |assembledResidual {d with rate := rate'} u s a b|)-
        d.gain (fun a b ↦ |assembledResidual d u s a b|))*
          A641Practice.fullRelationBracket d u q s i j := by
  dsimp only [assembledDrift, Sum.elim_inl, A641Practice.fullRelationBracket]
  ring

end
end MindFormal.A640Settings
