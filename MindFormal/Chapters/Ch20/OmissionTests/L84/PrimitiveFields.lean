import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureExperiment

set_option linter.style.header false

/-! Exact primitive fields used in the particular omission estimates.
The presence derivative is proved on its physical trace domain. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem omission_beta : (exposureInstance hν hlam noise).drift.β = exposureBeta := by
  norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
    EquationInstance.drift,exposureBeta]

theorem omission_drive (u q : ℝ) (v : Fin 1 → Unit → ℝ) :
    (exposureInstance hν hlam noise).drift.drive u q v = u + q := by
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

theorem omission_presence (r : Unit → ℝ) :
    (exposureInstance hν hlam noise).drift.presence r = r () := by
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

theorem omission_residue (r : Unit → ℝ) :
    (exposureInstance hν hlam noise).drift.residue r = (1/100000) * r () := by
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

theorem omission_inputs (u q : Fin 6 → ℝ) (s : MindState (Fin 6) 1 Unit Unit) :
    assembledInputs (exposureInstance hν hlam noise).drift u q s =
      fun i ↦ max (u i + q i + (1/100000) * mindTrace s i () +
        ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  ext i
  simp [assembledInputs,rawInput,exposureInstance,exposureData,omissionData,
    RationalMind.toInstance,EquationInstance.drift,positivePartTransform,oneContentDriftData]

theorem omission_gain (z : Unit → Fin 1 → ℝ) :
    (exposureInstance hν hlam noise).drift.gain z = 100000 := by
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

theorem omission_response (z : Fin 1 → ℝ) (b : Fin 1) :
    (exposureInstance hν hlam noise).drift.response z b = z b := by
  fin_cases b
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

theorem omission_reward (u : Fin 6 → ℝ) (hu : u 5 = 0) (b : Fin 1) :
    (exposureInstance hν hlam noise).drift.reward u b = 0 := by
  simp only [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
    EquationInstance.drift,Rat.cast_one,one_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (i : Fin 6) = 5 := Finset.mem_singleton.mp i.property
  rw [hi,hu]

theorem omission_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    (exposureInstance hν hlam noise).drift.presenceDerivative r () = 1 := by
  have h := (exposureData ν lam 1).presenceDerivative_eq
    (exposureData_admissible hν hlam (by norm_num)) r hr ()
  simpa only [exposureInstance,RationalMind.drift,RationalMind.toInstance,
    EquationInstance.drift,exposureData,omissionData,Rat.cast_one] using h

theorem omission_presence_rate (s : MindState (Fin 6) 1 Unit Unit)
    (hs : PhysicalMindState s) (j : Fin 6) :
    assembledPresenceRate (exposureInstance hν hlam noise).drift s j =
      (lam : ℝ) * (mindActivity s j - mindTrace s j ()) := by
  simp only [assembledPresenceRate,Fintype.sum_unique]
  rw [omission_presence_derivative hν hlam noise _ (hs.2 j)]
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]

end
end MindFormal.OmissionTests.L84
