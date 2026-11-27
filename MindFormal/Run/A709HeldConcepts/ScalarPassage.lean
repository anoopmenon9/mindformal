import MindFormal.Run.A709HeldConcepts.ApertureActivity
import MindFormal.Tools.A709HeldConcepts.PassageLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory A699Shared
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativePassage (a : A) (i : Fin (N a)) (H : ℝ≥0) (α : ℝ) : ℝ :=
  μ.real {ω | ∃ t, α ≤ nativeActivityPath E a i H ω t}

theorem apertureScalarGround (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H) :
    BrownianFiltration μ
      (Filtration.natural (apertureNoise E a i hχ H hn)
        (fun t ↦ (apertureNoise_measurable E a i hχ H hn t).stronglyMeasurable))
      (fun _ : Unit ↦ apertureNoise E a i hχ H hn) :=
  BrownianFiltration.singleton_natural (apertureNoise_brownian E a i hχ H hn)
    (apertureNoise_measurable E a i hχ H hn)

theorem native_held_norm_passage (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {start : ℝ} (hs : 0 ≤ start)
    (hstart : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = start)
    (T : ℝ) (hT : ∀ᵐ ω ∂μ, ∀ s ≤ H, target E.observed a s ω i = T) (α : ℝ) :
    nativePassage E a i H α =
      heldPassage (apertureScalarGround E a i hχ H hn) (nativeRate E a) χ H start α T := by
  let hF := apertureScalarGround E a i hχ H hn
  apply congrArg ENNReal.toReal (measure_congr _)
  filter_upwards [native_held_norm_path E a i hχ H hn hlo hup hs hstart T hT,
    common_source_version hF] with ω hx hw
  have hp : sourcePaths hF H ω () = apertureNoisePath E a i hχ H hn ω := by
    ext t
    exact hw () t
  apply propext
  rw [heldEvent_iff, hx, hp]

end
end MindFormal.A709HeldConcepts
