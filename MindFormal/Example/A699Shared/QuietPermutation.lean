import MindFormal.Example.A699Shared.NativeQuietSolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried ContentPermutation AccessibleOutcome
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {N : ℕ}

def noisyContentPerm (p : Fin N ≃ Fin N) : Sources N 1 ≃ Sources N 1 :=
  Equiv.sumCongr (Equiv.prodCongr p p)
    (Equiv.sumCongr p (Equiv.prodCongr p (Equiv.refl _)))

theorem quietDriver_permute (p : Fin N ≃ Fin N) (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    quietDriver e H (fun j ↦ w (noisyContentPerm p j)) =
      permutePhysicalPath p (quietDriver e H w) := by
  ext t c
  rcases c with ij | (i | (iba | il)) <;> rfl

theorem quietSolution_permute (C D : Calendar N) (P : Parameters)
    (p : Fin N ≃ Fin N) (e : ℝ) (H : ℝ≥0)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, D.input t i = C.input t (p i))
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    quietSolution D P e H (fun j ↦ w (noisyContentPerm p j)) =
      permutePhysicalPath p (quietSolution C P e H w) := by
  apply Eq.symm
  apply quietSolution_unique
  rw [quietDriver_permute]
  exact physicalFixedSolution_permute H.coe_nonneg (coefficients N P 1) p
    C.input (fun _ ↦ 0) D.input (fun _ ↦ 0) hu (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) 0 _ _ (quietSolution_spec C P e H w)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Full native state distribution transports under feature/whole
permutations at the plain start. Every relation index, value and original
noise coordinate is permuted together; learning continues for the whole
horizon. This derives exchangeability rather than assuming a label law. -/
theorem native_calendar_permutation (C D : Calendar N) (P : Parameters)
    (p : Fin N ≃ Fin N) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, D.input t i = C.input t (p i)) :
    IdentDistrib
      (fun ω ↦ permutePhysicalPath p
        (stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω))
      (stateWindow (D.experiment (by omega) P e he G hG H) 0 H) G.μ G.μ := by
  let := G.probability
  have h := (sourcePaths_permutation (groundFiltration G) H (noisyContentPerm p)).comp
    (quietSolution_measurable D P e H)
  have hl : (fun ω ↦ quietSolution D P e H
      (fun j ↦ sourcePaths (groundFiltration G) H ω (noisyContentPerm p j))) =ᵐ[G.μ]
      (fun ω ↦ permutePhysicalPath p
        (stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω)) := by
    filter_upwards [native_quiet_solution C P he G hG H] with ω hω
    rw [hω]
    exact quietSolution_permute C D P p e H hu _
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hl).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd
      (by filter_upwards [native_quiet_solution D P he G hG H] with ω hω
          exact hω.symm)))

end
end MindFormal.A699Shared
