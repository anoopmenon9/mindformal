import MindFormal.Run.CompanionNoisePilot.OneSetup
import MindFormal.Run.PhysicalBrownianRun
import MindFormal.Tools.CompanionNoisePilot.FiniteTube
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def oneStart (vplus : ℝ) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl _) => 3 / 5
    | .inr (.inr (.inl (_, h, _))) => if h = 0 then vplus else 0
    | .inr (.inr (.inr _)) => 3 / 5,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

def oneMatrix (ε : Fin 4 → ℝ) (c : CoordinateIndex (Fin 1) 2 Unit Unit) (j : Fin 4) : ℝ :=
  match c with
  | .inl _ => if j = 1 then ε 1 else 0
  | .inr (.inl _) => if j = 0 then ε 0 else 0
  | .inr (.inr (.inl (_, h, _))) =>
    if h = 0 then (if j = 2 then ε 2 else 0) else (if j = 3 then ε 3 else 0)
  | .inr (.inr (.inr _)) => 0

variable {Ω : Type*} [MeasurableSpace Ω]

def quietData (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) :
    PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4) :=
  { D with start := fun _ ↦ oneStart (-1 / 5), start_measurable := measurable_const }

/-- Synchronous coupling is constructed by changing only the value start;
the original noise, world, coefficients and both native clocks are retained. -/
theorem quietData_driver (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    (ω : Ω) (t : ℝ≥0) :
    ((quietData D).globalData ω).driver t = (D.globalData ω).driver t := rfl

theorem one_driver_tube (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    (ε : Fin 4 → ℝ) (hmat : D.noise.matrix = oneMatrix ε) (ω : Ω)
    (htube : ω ∈ rawTube D.noise.brownian ε 2 (1 / 1000)) :
    OneTube (D.globalData ω) := by
  classical
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (j : Fin 4) :
      |ε j * D.noise.brownian j t.toNNReal ω| ≤ 1 / 1000 := by
    exact (htube j t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).le
  have he (t : ℝ) (c : CoordinateIndex (Fin 1) 2 Unit Unit) :
      (D.globalData ω).driver t.toNNReal c =
        if D.Good ω then constantLoading (oneMatrix ε) D.noise.brownian t.toNNReal ω c else 0 := by
    by_cases hz : D.Good ω
    · simp only [PhysicalNoiseData.globalData, hz, dite_eq_left, ite_true, ContinuousMap.coe_mk]
      change constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c = _
      rw [hmat]
    · simp [PhysicalNoiseData.globalData, hz]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [he]
    by_cases h : D.Good ω
    · simpa [h, constantLoading, oneMatrix, Fin.sum_univ_four] using hb t ht 0
    · simp [h]
  · intro t ht
    rw [he]
    by_cases h : D.Good ω
    · simpa [h, constantLoading, oneMatrix, Fin.sum_univ_four] using hb t ht 1
    · simp [h]
  · intro t ht h
    rw [he]
    by_cases hg : D.Good ω
    · fin_cases h
      · simpa [hg, constantLoading, oneMatrix, Fin.sum_univ_four] using hb t ht 2
      · simpa [hg, constantLoading, oneMatrix, Fin.sum_univ_four] using hb t ht 3
    · simp [hg]

theorem quietData_tube (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) (ω : Ω)
    (h : OneTube (D.globalData ω)) : OneTube ((quietData D).globalData ω) := by
  simpa only [OneTube, quietData_driver] using h

end
end MindFormal.CompanionNoisePilot
