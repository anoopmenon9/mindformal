import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A full occupation state keeps every physical coordinate together with
the declared retained clocks, pulses, calendar, pending deliveries and world
history. The latter is unrestricted measurable information, not a finite code. -/
def occupationState {S : Type*} (retained : Ω × ℝ → S) (p : Ω × ℝ) :=
  ((fun a ↦ E.observed.path a p.2.toNNReal p.1), retained p)

theorem measurable_occupationState {S : Type*} [MeasurableSpace S]
    {retained : Ω × ℝ → S} (hr : Measurable retained) :
    Measurable (occupationState E retained) := by
  apply Measurable.prodMk _ hr
  apply Measurable.of_eval
  intro a
  exact measurable_path_eval.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk
      ((measurable_pi_apply a).comp (E.observed.measurable_pathCode.comp measurable_fst)))

def nativeOccupation {S : Type*} [MeasurableSpace S]
    (τ : Ω → ℝ≥0) (retained : Ω × ℝ → S) :=
  DurationOccupation.occupation μ τ (occupationState E retained)

theorem native_occupation_integral {S : Type*} [MeasurableSpace S]
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (retained : Ω × ℝ → S)
    (hr : Measurable retained)
    (f : (((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)
    (hf : Measurable f)
    (hi : Integrable (fun p ↦ f (occupationState E retained p))
      (DurationOccupation.timeMeasure μ τ)) :
    (∫ z, f z ∂nativeOccupation E τ retained) =
      (DurationOccupation.mean μ τ).toReal⁻¹ *
        ∫ ω, ∫ t in Ico 0 (τ ω : ℝ),
          f ((fun a ↦ E.observed.path a t.toNNReal ω), retained (ω, t)) ∂volume ∂μ :=
  DurationOccupation.occupation_integral μ hτ (measurable_occupationState E hr) f hf hi

namespace Instrument
variable {Pending History Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

theorem free_ratio
    (π : Measure (Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History))) [IsProbabilityMeasure π]
    (free event : Set (OfferRecord A N n V Λ Mark))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (positive : 0 < (D.kernel E ∘ₘ π).real free) :
    IsProbabilityMeasure (D.freeLaw E π free) ∧
      (D.freeLaw E π free).real event =
        (∫ z, (D.kernel E z).real (free ∩ event) ∂π) /
          (∫ z, (D.kernel E z).real free ∂π) := by
  have hn : (D.kernel E ∘ₘ π) free ≠ 0 := by
    intro hz
    simp only [measureReal_def, hz, ENNReal.toReal_zero] at positive
    exact lt_irrefl _ positive
  refine ⟨cond_isProbabilityMeasure hn, ?_⟩
  rw [freeLaw, A640Standards.KernelError.conditional_real _ _ _ hf,
    A617Market.channel_event π (D.kernel E) (hf.inter he),
    A617Market.channel_event π (D.kernel E) hf]

end Instrument
end
end MindFormal.A678NativeEncounter
