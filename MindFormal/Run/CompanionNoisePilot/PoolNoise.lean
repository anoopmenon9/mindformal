import MindFormal.Run.CompanionNoisePilot.PoolSetup
import MindFormal.Run.CompanionNoisePilot.OneProtocol
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The ten distinct original scalar innovations, one per activity,
relation and value coordinate, and zero trace rows. -/
def poolMatrix (ε : Fin 10 → ℝ) (c : CoordinateIndex (Fin 2) 2 Unit Unit) (j : Fin 10) : ℝ :=
  match c with
  | .inl (i,k) =>
    if i = 0 then (if k = 0 then (if j = 2 then ε 2 else 0) else (if j = 3 then ε 3 else 0))
    else (if k = 0 then (if j = 4 then ε 4 else 0) else (if j = 5 then ε 5 else 0))
  | .inr (.inl i) => if i = 0 then (if j = 0 then ε 0 else 0) else (if j = 1 then ε 1 else 0)
  | .inr (.inr (.inl (i,h,_))) =>
    if i = 0 then (if h = 0 then (if j = 6 then ε 6 else 0) else (if j = 7 then ε 7 else 0))
    else (if h = 0 then (if j = 8 then ε 8 else 0) else (if j = 9 then ε 9 else 0))
  | .inr (.inr (.inr _)) => 0

variable {Ω : Type*} [MeasurableSpace Ω]

structure PoolProtocol (D : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 10))
    (a : ℝ) (ε : Fin 10 → ℝ) : Prop where
  gain : 9 ≤ a
  data : D.data = pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10)
    (by norm_num) (by norm_num)
  world : ∀ t h ω, D.world t h ω = 0
  reads : D.reads = poolReads
  focus_pause : D.pause true = 1 / 4
  action_pause : D.pause false = 1 / 5
  matrix : D.noise.matrix = poolMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 10000
  start : ∀ ω, D.start ω = poolStart
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

variable {D : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 10)} {a : ℝ} {ε : Fin 10 → ℝ}

theorem PoolProtocol.path_setup (P : PoolProtocol D a ε) (ω : Ω) :
    PoolSetup (D.globalData ω) a := by
  classical
  refine ⟨P.gain, P.data, ?_, ?_, P.reads, P.focus_pause, P.action_pause⟩
  · intro t
    change (if D.Good ω then D.world (max t 0) _ ω else 0) = 0
    rw [P.world]
    split_ifs <;> rfl
  · rw [physicalGlobal_state_zero]
    change (D.start ω).val = _
    rw [P.start ω]

theorem PoolProtocol.complete_run (P : PoolProtocol D a ε) : D.EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  intro r _
  simpa [P.data, pilotData, presenceDifferential] using
    (hasFDerivAt_apply () r).hasFDerivWithinAt

theorem PoolProtocol.driver_tube (P : PoolProtocol D a ε) (ω : Ω)
    (htube : ω ∈ rawTube D.noise.brownian ε 1 (1 / 1000)) : PoolTube (D.globalData ω) := by
  classical
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 10) :
      |ε j * D.noise.brownian j t.toNNReal ω| ≤ 1 / 1000 :=
    (htube j t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).le
  have he (t : ℝ) (c : CoordinateIndex (Fin 2) 2 Unit Unit) :
      (D.globalData ω).driver t.toNNReal c =
        if D.Good ω then constantLoading (poolMatrix ε) D.noise.brownian t.toNNReal ω c else 0 := by
    by_cases hz : D.Good ω
    · simp only [PhysicalNoiseData.globalData, hz, dite_eq_left, ite_true, ContinuousMap.coe_mk]
      change constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c = _
      rw [P.matrix]
    · simp [PhysicalNoiseData.globalData, hz]
  have hscalar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin 10) :
      |if D.Good ω then ε k * D.noise.brownian k t.toNNReal ω else 0| ≤ 1 / 1000 := by
    split_ifs
    · exact hb t ht k
    · norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro t ht i
    rw [he]
    fin_cases i
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 0
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 1
  · intro t ht i j
    rw [he]
    fin_cases i <;> fin_cases j
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 2
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 3
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 4
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 5
  · intro t ht i h
    rw [he]
    fin_cases i <;> fin_cases h
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 6
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 7
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 8
    · simpa [constantLoading, poolMatrix, Fin.sum_univ_succ] using hscalar t ht 9

end
end MindFormal.CompanionNoisePilot
