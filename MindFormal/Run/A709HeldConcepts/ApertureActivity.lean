import MindFormal.Run.A709HeldConcepts.ApertureInnovation
import MindFormal.Run.A699Shared.NativeHeldRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory A699Shared
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def ActivityNormHold (a : A) (i : Fin (N a)) (χ : ℝ) (H : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl i)) j) ^ 2) = χ ^ 2

/-- A zero-start continuous version of the normalized ORIGINAL innovation.
The norm hypothesis is restricted to this read aperture. -/
def apertureNoise (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ) (H : ℝ≥0)
    (hn : ActivityNormHold E a i χ H) : ℝ≥0 → Ω → ℝ :=
  zeroBrownian (apertureInnovation_brownian E a (.inr (.inl i)) hχ H hn)

theorem apertureNoise_brownian (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H) :
    IsBrownianReal (apertureNoise E a i hχ H hn) μ := zeroBrownian_law _

theorem apertureNoise_measurable (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H) (t : ℝ≥0) :
    Measurable (apertureNoise E a i hχ H hn t) := zeroBrownian_measurable _ t

theorem apertureNoise_continuous (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H) (ω : Ω) :
    Continuous (fun t ↦ apertureNoise E a i hχ H hn t ω) := zeroBrownian_continuous _ ω

def apertureNoisePath (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H) : Ω → C(Icc (0 : ℝ≥0) H, ℝ) :=
  BrownianTube.horizonPath _ (apertureNoise_continuous E a i hχ H hn) H

theorem aperture_native_dynamics (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (nativeActivityPath E a i H ω)
      (loadedCompactPath χ H (apertureNoisePath E a i hχ H hn ω))
      (fun t ↦ (E.observed.member a).activity.ν *
        (target E.observed a t.toNNReal ω i -
          (nativeActivityPath E a i H ω).IccExtend H.coe_nonneg t)) := by
  let hW := apertureInnovation_brownian E a (.inr (.inl i)) hχ H hn
  filter_upwards [native_scalar_dynamics E, E.equations.coverage,
    aperture_native_innovation E a (.inr (.inl i)) hχ H hn, zeroBrownian_original hW]
    with ω hd hc hnω hw
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have hew : w = loadedCompactPath χ H (apertureNoisePath E a i hχ H hn ω) := by
    ext t
    rw [he t]
    have ht : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
    have hh := hnω k t.val.toNNReal ht (ht.trans hk)
    rw [Real.coe_toNNReal _ t.property.1] at hh
    rw [hh]
    change χ * apertureInnovation E a (.inr (.inl i)) χ H t.val.toNNReal ω =
      χ * (zeroBrownian hW ⟨t.val, t.property.1⟩ ω - zeroBrownian hW 0 ω)
    rw [zeroBrownian_zero, sub_zero, hw]
    exact congrArg (fun u : ℝ≥0 ↦ χ * apertureInnovation E a (.inr (.inl i)) χ H u ω)
      (Subtype.ext (Real.coe_toNNReal _ t.property.1))
  rwa [hew] at hx

theorem native_held_norm_path (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0) (hn : ActivityNormHold E a i χ H)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {start : ℝ} (hs : 0 ≤ start)
    (hstart : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = start)
    (T : ℝ) (hT : ∀ᵐ ω ∂μ, ∀ s ≤ H, target E.observed a s ω i = T) :
    ∀ᵐ ω ∂μ, nativeActivityPath E a i H ω =
      heldPath (nativeRate E a) χ H T start (apertureNoisePath E a i hχ H hn ω) := by
  filter_upwards [aperture_native_dynamics E a i hχ H hn hlo hup, hT, hstart]
    with ω hd ht hz
  apply held_scalar_eq H.coe_nonneg (nativeRate E a) T hs _ _
  · apply hd.congr_forcing
    intro s hs'
    dsimp only
    rw [ht _ (Real.toNNReal_le_iff_le_coe.mpr hs'.2.le)]
    rfl
  · simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hz

end
end MindFormal.A709HeldConcepts
