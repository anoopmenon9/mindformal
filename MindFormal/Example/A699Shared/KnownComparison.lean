import MindFormal.Example.AstraCarried.NativeComparison
import MindFormal.Example.AstraCarried.NoisePrice
import MindFormal.Run.AstraCarried.Reads
import MindFormal.Tools.AstraCarried.Confidence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The same full moving-state confidence bound on every event known at
the preparation cut and contained in the acquired entrance box. This
uniform past-event form permits conditional histories and independent
potential continuations without multiplying history-averaged marginals. -/
theorem known_conditional_comparison (C : Calendar N) (P : Parameters)
    (m : ℚ) (hm : 0 < m) (hm1 : m ≤ 1) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) (hc : (c : ℝ) < H)
    (z : PhysicalState N 1 Unit Unit) {B R δ b : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hyB : ∀ t, ‖referencePath (C.shift c) P z ⟨H - c, sub_nonneg.mpr c.2.2⟩ t‖ ≤ B)
    (hclose : 2 * (δ + b + (m : ℝ) *
        fullBoxDriftBound (gainComparison (coefficients N P 1) 1)
          (gainComparison_regular _ (coefficientRegular N P) 1) C.bound B * (H - c)) *
      Real.exp (2 * (fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
        (gainComparison_regular _ (coefficientRegular N P) 1) C.bound (B + R) : ℝ) * (H - c)) < R)
    (F : Set Ω) (hF : MeasurableSet[G.filtration ⟨c, c.2.1⟩] F)
    (hFA : F ≤ᵐ[G.μ] entrance
      (C.experiment (by omega) (P.withGain m hm) e he G hG H) ⟨c, c.2.1⟩ z.val δ)
    (hA : 0 < G.μ.real F) :
    let E := C.experiment (by omega) (P.withGain m hm) e he G hG H
    let y := referencePath (C.shift c) P z ⟨H - c, sub_nonneg.mpr c.2.2⟩
    1 - (2 * Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit)) *
        Real.exp (-(b ^ 2 / (2 * e ^ 2 * (H - c)))) ≤
      G.μ.real (F ∩ within E c (H - c) y R) / G.μ.real F := by
  let E := C.experiment (by omega) (P.withGain m hm) e he G hG H
  let a : ℝ≥0 := ⟨c, c.2.1⟩
  let h : ℝ≥0 := ⟨H - c, sub_nonneg.mpr c.2.2⟩
  let y := referencePath (C.shift c) P z h
  let bad := E.ownExcursion id (fun _ ↦ b) (fun _ ↦ a) h
  let := G.probability
  have hh : 0 < h := by change (0 : ℝ) < H - c; linarith
  have hH : ∀ᵐ ω ∂G.μ, a + h ≤ E.horizon := by
    filter_upwards with ω
    change (c : ℝ) + (H - c) ≤ H
    linarith
  have hn := E.ownExcursion_conditional (constantNoise N 1 (by omega) (P.withGain m hm) e)
    id (fun _ ↦ b) (fun _ ↦ hb) (isStoppingTime_const G.filtration a) h hh hH
    (by rw [IsStoppingTime.measurableSpace_const]; exact hF)
  have hp := hn.trans (full_noise_price_le (by omega) (P.withGain m hm) e b h)
  apply conditional_accept hA hp
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hFA] with ω hg hFAω hω hnω
  have hw := native_comparison C P m hm hm1 he G hG H c z hB hR hδ hb.le
    hyB hclose ω hg (hFAω hω) hnω
  intro t
  change ‖(E.supportHistory ω).state (c + t) - referencePath (C.shift c) P z h t‖ ≤ R
  rw [referencePath_eval]
  exact (hw t).le

end
end MindFormal.A699Shared
