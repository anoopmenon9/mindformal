import MindFormal.Run.CompanionNoisePilot.PoolValues
import MindFormal.Run.CompanionNoisePilot.PoolSupport
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

/-- Both actual native clocks, the complete signed moving states and the
positive-transmission/full-pool diagnostic, all on one finite certificate. -/
structure PoolCertificate (G : PhysicalGlobalData 2 2 Unit Unit) (a : ℝ) : Prop where
  core : PoolCore G a
  values : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i h, |mindValue (G.state t) i h ()| < 13 / 1000
  actions : ∀ k : ℕ, (k : ℝ) / 5 ≤ 1 →
    ((G.native 1 false).search k).event = some ((k : ℝ) / 5, 0)
  support : ∀ t ∈ Icc (0 : ℝ) 1,
    499 / 500 < mindRelation (G.state t) 1 0 ∧
    let z := assembledInputs G.data (G.input t) (G.pulse t) (G.state t) 1
    359 / 500 < z ∧ z < 113 / 125 ∧ 31 / 100 < z / (1 + z) - 1 / 10 ∧
      G.target 1 t = 0 ∧ mindActivity (G.state t) 1 < 1 / 20

theorem native_pool_certificate {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}
    (P : PoolSetup G a) (hξ : PoolTube G) : PoolCertificate G a := by
  have C := native_pool_core P hξ
  have hv := native_pool_values P hξ C
  refine ⟨C, hv, ?_, (fun t ht ↦ native_pool_support P C ht)⟩
  have hg (t : ℝ) (i : Fin 2) : G.reads.guards false (G.realPath t) i =
      mindActivity (G.state t) i + mindValue (G.state t) i 0 () -
        mindValue (G.state t) i 1 () - 3 / 5 := by rw [P.reads]; rfl
  have hc := native_calendar_prefix (G.native 1 false) (le_refl (1 : ℝ)) 0
    (by
      intro t ht
      rw [hg]
      linarith [C.source t ht, (abs_lt.mp (hv t ht 0 0)).1, (abs_lt.mp (hv t ht 0 1)).2])
    (by
      intro t ht j hj
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      rw [hj1, hg]
      linarith [C.receiver t ht, (abs_lt.mp (hv t ht 1 0)).2, (abs_lt.mp (hv t ht 1 1)).1])
  simpa only [P.action_pause, div_eq_mul_inv, one_mul] using hc

end
end MindFormal.CompanionNoisePilot
