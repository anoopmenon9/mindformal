import MindFormal.Run.A695GamesRoles.ActivityWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- Common offers preserve a small difference between the two actual
activities. Both pre-cut native innovations remain charged. -/
theorem activity_pair_window (G : SharpPath N n V Λ) (i j : Fin N)
    {S ell noise error d : ℝ} (hS : 0 ≤ S) (hell : 0 ≤ ell)
    (hnon : 0 ≤ noise) (he : 0 ≤ error)
    (hn : ∀ t ∈ Icc 0 (S+ell),∀ k,|G.driver t.toNNReal (.inr (.inl k))| ≤ noise)
    (hx : |mindActivity (G.state S) i-mindActivity (G.state S) j| ≤ d)
    (hT : ∀ t ∈ Icc S (S+ell),|G.target i t-G.target j t| ≤ error) :
    |mindActivity (G.state (S+ell)) i-mindActivity (G.state (S+ell)) j| ≤
      d+error+8*noise := by
  have hi (k : Fin N) : IntervalIntegrable (fun t ↦ G.target k (S+t)) volume 0 ell := by
    have hh := (G.target_integrable k (add_nonneg hS hell)).mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right hell),uIcc_of_le (add_nonneg hS hell)]
      exact Icc_subset_Icc hS le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hh.comp_add_left S
  have hc := filter_uniform_error G.data.activity.ν_pos hell he (hi i) (hi j) hx
    (fun t ht ↦ hT (S+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hwi := activity_window_convolution G i hS hell hnon (fun t ht ↦ hn t ht i)
  have hwj := activity_window_convolution G j hS hell hnon (fun t ht ↦ hn t ht j)
  have hwj' : |expConv G.data.activity.ν (mindActivity (G.state S) j)
      (fun t ↦ G.target j (S+t)) ell-mindActivity (G.state (S+ell)) j| ≤ 4*noise := by
    rw [abs_sub_comm]
    exact hwj
  have hh := (abs_sub_le (mindActivity (G.state (S+ell)) i)
    (expConv G.data.activity.ν (mindActivity (G.state S) i) (fun t ↦ G.target i (S+t)) ell)
    (mindActivity (G.state (S+ell)) j)).trans (add_le_add hwi
      ((abs_sub_le _ (expConv G.data.activity.ν (mindActivity (G.state S) j)
        (fun t ↦ G.target j (S+t)) ell) _).trans (add_le_add hc hwj')))
  linarith

end
end MindFormal.A695GamesRoles
