import MindFormal.Example.A617Judgment.EpisodeQueryRest
set_option linter.style.header false

/-! The clipped closed prediction lies in the same nonnegative activity
range as its constructed second convolution iterate. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

theorem closedQuery_bounds {ν σ g M t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hga : g < 1 / 2) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (G : Fin N → Fin N → ℝ) (e i : Fin N) (hie : i ≠ e)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    0 ≤ closedQuery ν g (2*σ) (queryB (1 / 2 - g) G e)
      (queryC (1 / 2 - g) G e i) t ∧
    closedQuery ν g (2*σ) (queryB (1 / 2 - g) G e)
      (queryC (1 / 2 - g) G e i) t ≤ 1-g := by
  rw [← secondQuery_closed hν hσ hg (by linarith) ht G e i hie
    (query_self_bound hσ hg hM G e hrow hL)]
  have hFc := (contract hσ hM g G e hrow hL).2.continuous
  have hc : Continuous (firstQuery ν (1 / 2 - g) e) := by
    apply continuous_pi
    intro j
    simp only [firstQuery,firstTail]
    split_ifs <;> fun_prop
  have hfi : IntervalIntegrable
      (fun s ↦ field σ g G e (firstQuery ν (1 / 2 - g) e s) i) volume 0 t :=
    ((continuous_apply i).comp (hFc.comp hc)).intervalIntegrable 0 t
  have hb := expConv_bounds hν ht (le_rfl : (0 : ℝ) ≤ 0) hfi
    (fun s _ ↦ (field_bounds hσ hg (by linarith) G e (firstQuery ν (1 / 2 - g) e s) i).1)
    (fun s _ ↦ (field_bounds hσ hg (by linarith) G e (firstQuery ν (1 / 2 - g) e s) i).2)
  simpa only [max_eq_right (by linarith : (0 : ℝ) ≤ 1-g),Function.comp_def,secondQuery] using hb

end
end MindFormal.A617Judgment.EpisodeFamily
