import MindFormal.Run.CompanionNoisePilot.PoolSetup
import MindFormal.Equations.CompanionNoisePilot.PoolBox
import MindFormal.Tools.CompanionNoisePilot.FiniteBootstrap
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

inductive PoolWatch
  | source | receiver | sourceW (j : Fin 2) | receiverW (j : Fin 2)
  deriving DecidableEq, Fintype

instance : Nonempty PoolWatch := ⟨.source⟩

def poolMonitor (G : PhysicalGlobalData 2 2 Unit Unit) (a : ℝ) : PoolWatch → ℝ → ℝ
  | .source, t => (3 / 4 - mindActivity (G.state t) 0) / (1 / 20)
  | .receiver, t => mindActivity (G.state t) 1 / (3 / 1000)
  | .sourceW j, t => |mindRelation (G.state t) 0 j| / (a / 100)
  | .receiverW j, t => |mindRelation (G.state t) 1 j - (if j = 0 then 1 else 0)| / (3 / 1000)

variable {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}

theorem PoolSetup.monitor_continuous (_P : PoolSetup G a) (j : PoolWatch) :
    Continuous (poolMonitor G a j) := by
  cases j <;> unfold poolMonitor mindActivity mindRelation <;> fun_prop

theorem PoolSetup.monitor_start (P : PoolSetup G a) (j : PoolWatch) :
    poolMonitor G a j 0 < 1 := by
  cases j with
  | source => simp [poolMonitor, P.start, poolStart, mindActivity]
  | receiver => simp [poolMonitor, P.start, poolStart, mindActivity]
  | sourceW j => fin_cases j <;> simp [poolMonitor, P.start, poolStart, mindRelation]
  | receiverW j => fin_cases j <;> simp [poolMonitor, P.start, poolStart, mindRelation]

theorem PoolSetup.monitor_box (P : PoolSetup G a) (hξ : PoolTube G)
    {T : ℝ} (hT : T ≤ 1)
    (hb : ∀ j s, s ∈ Icc (0 : ℝ) T → poolMonitor G a j s ≤ 1) :
    (∀ s ∈ Icc (0 : ℝ) T, 7 / 10 ≤ mindActivity (G.state s) 0) ∧
    (∀ s ∈ Icc (0 : ℝ) T, mindActivity (G.state s) 1 ≤ 3 / 1000) ∧
    (∀ s ∈ Icc (0 : ℝ) T, PoolBox (G.state s) a) := by
  have ha : 0 < a / 100 := by linarith [P.gain]
  have hj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : mindActivity (G.state s) 1 ≤ 3 / 1000 := by
    have := hb .receiver s hs
    dsimp only [poolMonitor] at this
    linarith
  refine ⟨?_, hj, ?_⟩
  · intro s hs
    have := hb .source s hs
    dsimp only [poolMonitor] at this
    linarith
  · intro s hs
    refine ⟨(fun i ↦ P.activity_upper hξ ⟨hs.1, hs.2.trans hT⟩ i),
      (fun i ↦ P.trace_upper hξ ⟨hs.1, hs.2.trans hT⟩ i), hj s hs, ?_, ?_, ?_⟩
    · intro j
      simpa only [one_mul] using (div_le_iff₀ ha).mp (hb (.sourceW j) s hs)
    · have := hb (.receiverW 0) s hs
      norm_num [poolMonitor] at this
      linarith
    · have := hb (.receiverW 1) s hs
      norm_num [poolMonitor] at this
      linarith

theorem PoolSetup.monitor_trace (P : PoolSetup G a) {T : ℝ}
    (hj : ∀ s ∈ Icc (0 : ℝ) T, mindActivity (G.state s) 1 ≤ 3 / 1000)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : mindTrace (G.state s) 1 () ≤ 3 / 1000 := by
  apply P.trace_coordinate_upper hs.1 1
  · rw [P.start]; norm_num [poolStart, mindTrace]
  · intro t ht
    exact hj t ⟨ht.1, ht.2.trans hs.2⟩

end
end MindFormal.CompanionNoisePilot
