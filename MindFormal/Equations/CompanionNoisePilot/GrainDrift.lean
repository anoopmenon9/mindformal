import MindFormal.Equations.CompanionNoisePilot.GrainMaps
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open scoped BigOperators

theorem grain_feedback_min (U Q : ℝ) (q : Fin 2 → ℝ) (hq : max (q 0) (q 1) = Q) :
    min (U + Q - q 0) (U + Q - q 1) = U := by
  rcases le_total (q 0) (q 1) with h | h
  · rw [max_eq_right h] at hq
    rw [← hq, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h] at hq
    rw [← hq, min_eq_left (by linarith)]
    ring

theorem grain_max_two (z : ℝ) : max (2 * z) 0 = 2 * max z 0 := by
  rcases le_total 0 z with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring

def grainRaw (s : CoarseGrain) (U Q : ℝ) : ℝ :=
  U + Q + mindTrace s 0 () / 8 + mindRelation s 0 0 * mindActivity s 0 / 2

theorem grain_fine_input (s : CoarseGrain) (U Q : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) :
    assembledInputs fineGrainData (fun j ↦ U + Q - q j) q (grainLift s) i =
      max (grainRaw s U Q) 0 := by
  simp [assembledInputs, rawInput, fineGrainData, pilotTransform,
    mindActivity, mindRelation, mindTrace, grainSource, grainFactor,
    grainRaw]
  congr 1
  ring

theorem grain_coarse_input (s : CoarseGrain) (U Q : ℝ) :
    assembledInputs coarseGrainData (fun _ ↦ 2 * U) (fun _ ↦ Q) s 0 =
      2 * max (grainRaw s U Q) 0 := by
  simp only [assembledInputs, rawInput, coarseGrainData, pilotTransform, Fin.sum_univ_one]
  rw [show 2 * U + 2 * Q + mindTrace s 0 () / 4 +
      mindRelation s 0 0 * mindActivity s 0 = 2 * grainRaw s U Q by
    simp only [grainRaw]; ring]
  exact grain_max_two _

/-- The full self-including pool, on every rectifier branch. -/
theorem grain_target (s : CoarseGrain) (U Q : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) :
    normalizedTarget 1 (1 / 4)
        (assembledInputs coarseGrainData (fun _ ↦ 2 * U) (fun _ ↦ Q) s) 0 =
      2 * normalizedTarget 1 (1 / 8)
        (assembledInputs fineGrainData (fun j ↦ U + Q - q j) q (grainLift s)) i := by
  simp only [normalizedTarget, pool, Fin.sum_univ_one, Fin.sum_univ_two,
    grain_coarse_input, grain_fine_input]
  rw [show 2 * max (grainRaw s U Q) 0 /
      (1 + 2 * max (grainRaw s U Q) 0) - 1 / 4 =
    2 * (max (grainRaw s U Q) 0 /
      (1 + (max (grainRaw s U Q) 0 + max (grainRaw s U Q) 0)) - 1 / 8) by ring]
  exact grain_max_two _

/-- Every coordinate of I/II/III/D4 transports, including both signed value
limbs, the prediction error, binding forcing and binding loss. -/
theorem grain_drift (s : CoarseGrain) (U Q : ℝ) (q : Fin 2 → ℝ)
    (hq : max (q 0) (q 1) = Q) :
    assembledDrift fineGrainData (fun j ↦ U + Q - q j) q (grainLift s) =
      grainLift (assembledDrift coarseGrainData (fun _ ↦ 2 * U) (fun _ ↦ Q) s) := by
  have ht := grain_target s U Q q
  have hm := grain_feedback_min U Q q hq
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,h,a⟩ | ⟨i,l⟩))
  · simp [assembledDrift, fineGrainData, coarseGrainData, mindRelation,
      mindActivity, mindTrace, grainFactor, grainSource]
    ring
  · change 1 * (normalizedTarget 1 (1 / 8)
        (assembledInputs fineGrainData (fun j ↦ U + Q - q j) q (grainLift s)) i -
        mindActivity (grainLift s) i) =
      1 / 2 * (1 * (normalizedTarget 1 (1 / 4)
        (assembledInputs coarseGrainData (fun _ ↦ 2 * U) (fun _ ↦ Q) s) 0 -
        mindActivity s 0))
    rw [ht i]
    simp [mindActivity, grainFactor, grainSource]
    ring
  · cases a
    fin_cases i <;> fin_cases h <;>
      simp [assembledDrift, assembledResidual, assembledPresenceRate,
        fineGrainData, coarseGrainData, mindActivity, mindTrace, mindValue,
        grainFactor, grainSource, Fin.sum_univ_two, hm] <;> ring
  · cases l
    simp [assembledDrift, fineGrainData, coarseGrainData, mindActivity, mindTrace,
      grainFactor, grainSource]
    ring

end
end MindFormal.CompanionNoisePilot
