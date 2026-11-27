import MindTag
import MindFormal.Equations.A881CalibratedScan.PopoutLaws
import MindFormal.Run.A881CalibratedScan.CertifiedScan

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 11.9.3, ORDER L888. The exact held comparison has a finite first hit
iff a>b, the R17 logarithmic first root, and item-independent time iff the
effective target is constant under the SAME entry, level and rate. Fixed
support gives flatness iff added load is zero; changing support pays the
explicit constant-share calibration. NativeReadLaws binds that complete
self-pool target to actual first awareness (b=α) and first IV focus
(b=max(α,ι)), charging entry, full I/II/III/D4 movement, original noise,
input/transform calibration, score, eligibility and first-winner conditions.
Only finite-error root brackets are claimed for the admitted noisy mind.
Overt V-report timing requires its separate fixed native latency/winner
certificate; adding a common certified delay preserves the flatness iff. -/
@[clause "11.9" 3]
theorem result_11_9_3_L888
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) : PopoutLaws ∧ NativeReadLaws E := by
  let := Fintype.ofFinite J
  exact ⟨calibrated_popout_laws, calibrated_native_laws E floor⟩

end
end MindFormal.A881CalibratedScan
