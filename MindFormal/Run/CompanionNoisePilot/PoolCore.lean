import MindFormal.Run.CompanionNoisePilot.PoolPrefix
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

/-- The entire activity/link/trace part of the native search certificate.
All times include the horizon and release endpoints. The values and the
separate action race are bounded in the subsequent native consumer. -/
structure PoolCore (G : PhysicalGlobalData 2 2 Unit Unit) (a : ℝ) : Prop where
  activity : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
    0 ≤ mindActivity (G.state t) i ∧ mindActivity (G.state t) i ≤ 451 / 500
  trace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
    0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 451 / 500
  source : ∀ t ∈ Icc (0 : ℝ) 1, 18 / 25 ≤ mindActivity (G.state t) 0
  receiver : ∀ t ∈ Icc (0 : ℝ) 1, mindActivity (G.state t) 1 ≤ 1 / 500
  receiver_trace : ∀ t ∈ Icc (0 : ℝ) 1, mindTrace (G.state t) 1 () ≤ 1 / 500
  source_weights : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, |mindRelation (G.state t) 0 j| < a / 100
  receiver_weights : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
    |mindRelation (G.state t) 1 j - (if j = 0 then 1 else 0)| < 1 / 500
  targets : ∀ t ∈ Icc (0 : ℝ) 1, G.target 1 t = 0 ∧ 361 / 500 ≤ G.target 0 t
  pulse : ∀ t ∈ Icc (0 : ℝ) 1, G.pulse t 0 = 1 ∧ G.pulse t 1 = 0
  focus : ∀ k : ℕ, (k : ℝ) / 4 ≤ 1 →
    ((G.native 1 true).search k).event = some ((k : ℝ) / 4, 0)

variable {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}

theorem native_pool_core (P : PoolSetup G a) (hξ : PoolTube G) : PoolCore G a := by
  have hstrict : ∀ j t, t ∈ Icc (0 : ℝ) 1 → poolMonitor G a j t < 1 := by
    apply finite_strict_bootstrap (poolMonitor G a)
      (fun j ↦ (P.monitor_continuous j).continuousOn) (P.monitor_start)
    intro t ht hb j
    have he := P.prefix_estimates hξ ht hb
    cases j with
    | source => dsimp only [poolMonitor]; linarith [he.1 t ⟨ht.1, le_rfl⟩]
    | receiver => dsimp only [poolMonitor]; linarith [he.2.1 t ⟨ht.1, le_rfl⟩]
    | sourceW j =>
      dsimp only [poolMonitor]
      apply (div_lt_iff₀ (show 0 < a / 100 by linarith [P.gain])).mpr
      simpa only [one_mul] using he.2.2.1 j
    | receiverW j => dsimp only [poolMonitor]; linarith [he.2.2.2.1 j]
  have he := P.prefix_estimates hξ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (fun j t ht ↦ (hstrict j t ht).le)
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    P.prefix_estimates hξ ht (fun j s hs ↦ (hstrict j s ⟨hs.1, hs.2.trans ht.2⟩).le)
  have hq := P.focus_prefix (le_refl (1 : ℝ))
    (fun t ht ↦ (by linarith [he.1 t ht] : 7 / 10 ≤ mindActivity (G.state t) 0))
    (fun t ht ↦ (he.2.1 t ht).trans (by norm_num))
  refine ⟨(fun t ht i ↦ P.activity_upper hξ ht i),
    (fun t ht i ↦ P.trace_upper hξ ht i), he.1, he.2.1, ?_,
    (fun t ht j ↦ (hw t ht).2.2.1 j), (fun t ht j ↦ (hw t ht).2.2.2.1 j),
    he.2.2.2.2, hq, ?_⟩
  · intro t ht
    apply P.trace_coordinate_upper ht.1 1
    · rw [P.start]; norm_num [poolStart, mindTrace]
    · intro s hs
      exact he.2.1 s ⟨hs.1, hs.2.trans ht.2⟩
  · have hc := native_calendar_prefix (G.native 1 true) (le_refl (1 : ℝ)) 0
      (by
        intro t ht
        rw [P.focus_guard]
        exact le_min (by linarith [he.1 t ht]) (by linarith [he.1 t ht]))
      (by
        intro t ht j hj
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rw [hj1, P.focus_guard]
        exact (min_le_left _ _).trans_lt (by linarith [he.2.1 t ht]))
    simpa only [P.focus_pause, div_eq_mul_inv, one_mul] using hc

end
end MindFormal.CompanionNoisePilot
