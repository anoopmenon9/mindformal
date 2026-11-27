import MindFormal.Chapters.Ch10.ResponseAlgebra
import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeMeasurability
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set
open scoped BigOperators

/-- PI1.3/5: the held reference race, including a qualified refractory
release. The maximum and priority are tested at that release as V requires. -/
theorem held_move {N : ℕ} {ν Tg b bar r H : ℝ}
    (x : ℝ → ℝ) (score : ℝ → Fin N → ℝ) (w : Fin N)
    (h_target : ReferenceEquation ν Tg x)
    (h_requirement : ∀ t, score t w = x t + bar - b)
    (hν : 0 < ν) (hx : x 0 < b) (hb : b < Tg)
    (hH : max r (Logic.arrival ν Tg (x 0) b) ≤ H)
    (before : ∀ t ∈ Ico r (max r (Logic.arrival ν Tg (x 0) b)),
      ∀ j, j ≠ w → score t j < bar)
    (maximum : ∀ j, bar ≤ score (max r (Logic.arrival ν Tg (x 0) b)) j →
      score (max r (Logic.arrival ν Tg (x 0) b)) j ≤
        score (max r (Logic.arrival ν Tg (x 0) b)) w)
    (priority : ∀ j, bar ≤ score (max r (Logic.arrival ν Tg (x 0) b)) j →
      score (max r (Logic.arrival ν Tg (x 0) b)) j =
        score (max r (Logic.arrival ν Tg (x 0) b)) w → w ≤ j)
    (S : NativeSearch (fun t j ↦ score t j - bar) score r H) :
    S.event = some (max r (Logic.arrival ν Tg (x 0) b), w) := by
  apply (native_event_iff S w).mpr
  have hhit := (Logic.arrival_hits hν hx hb).2
  have hmono := (referenceActivity_strictMono hν (hx.trans hb)).monotone
  refine ⟨le_max_left _ _, hH, ?_, ?_, ?_, ?_⟩
  · rw [h_requirement, Logic.held_solution ν Tg x h_target]
    have hh := hmono (le_max_right r (Logic.arrival ν Tg (x 0) b))
    rw [hhit] at hh
    linarith
  · intro t hrt ht j
    by_cases hj : j = w
    · subst j
      have htarrival : t < Logic.arrival ν Tg (x 0) b := by
        rcases max_choice r (Logic.arrival ν Tg (x 0) b) with he | he
        · rw [he] at ht
          linarith
        · rwa [he] at ht
      have hh := Logic.arrival_before hν hx hb htarrival
      rw [h_requirement, Logic.held_solution ν Tg x h_target]
      linarith
    · exact sub_neg.mpr (before t ⟨hrt, ht⟩ j hj)
  · intro j hj
    exact maximum j (sub_nonneg.mp hj)
  · intro j hj he
    exact priority j (sub_nonneg.mp hj) he

/-- PI1.5 with every phase's native time identified, rather than a
supplied solution-time identity. True is the dish arm, false the peg arm. -/
theorem puzzle_time_difference {M N : ℕ} {ν bar : ℝ}
    (d : Bool → ℝ) (r b : Fin M → ℝ) (Tg H : Bool → Fin M → ℝ)
    (x : Bool → Fin M → ℝ → ℝ) (score : Bool → Fin M → ℝ → Fin N → ℝ)
    (w : Fin M → Fin N)
    (h_target : ∀ a m, ReferenceEquation ν (Tg a m) (x a m))
    (h_requirement : ∀ a m t, score a m t (w m) = x a m t + bar - b m)
    (hν : 0 < ν) (hx : ∀ a m, x a m 0 < b m) (hb : ∀ a m, b m < Tg a m)
    (hH : ∀ a m, max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m)) ≤ H a m)
    (before : ∀ a m, ∀ t ∈ Ico (r m)
      (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))),
      ∀ j, j ≠ w m → score a m t j < bar)
    (maximum : ∀ a m j,
      bar ≤ score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) j →
      score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) j ≤
        score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) (w m))
    (priority : ∀ a m j,
      bar ≤ score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) j →
      score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) j =
        score a m (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m))) (w m) → w m ≤ j)
    (S : ∀ a m, NativeSearch (fun t j ↦ score a m t j - bar) (score a m) (r m) (H a m)) :
    (∀ a m, (S a m).event =
      some (max (r m) (Logic.arrival ν (Tg a m) (x a m 0) (b m)), w m)) ∧
    (d true + ∑ m, nativeHitTime (S true m)) - (d false + ∑ m, nativeHitTime (S false m)) =
      d true - d false + ∑ m,
        (max (r m) (Logic.arrival ν (Tg true m) (x true m 0) (b m)) -
          max (r m) (Logic.arrival ν (Tg false m) (x false m 0) (b m))) := by
  have he (a : Bool) (m : Fin M) := held_move (x a m) (score a m) (w m)
    (h_target a m) (h_requirement a m) hν (hx a m) (hb a m) (hH a m)
    (before a m) (maximum a m) (priority a m) (S a m)
  refine ⟨he, ?_⟩
  simp only [nativeHitTime, he, Option.elim_some, Finset.sum_sub_distrib]
  ring

end
end MindFormal.Page
