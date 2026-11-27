import MindFormal.Chapters.Ch05.ValueRetention.VectorWriter
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ValueRetention
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Values of the original complete run, with both learning equations and IV/V present. -/
def ownValue (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (m : Fin n) (a : T) (t : ℝ) : ℝ :=
  mindValue ((E.supportHistory ω).state t) i m a

/-- Both endpoints of the original, potentially correlated innovation coordinate. -/
def ownValueNoise (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (m : Fin n) (a : T) (s t : ℝ) : ℝ :=
  E.ownPath t.toNNReal ω (.inr (.inr (.inl (i,m,a)))) -
    E.ownPath s.toNNReal ω (.inr (.inr (.inl (i,m,a))))

/-- The source's F1.1--2 assertions on one original draw, simultaneously for all
components, horizons, contents and phases. Presence proportionality is a primitive
conditional history, never a supplied value outcome. -/
structure VectorLaw (E : StateExperiment Ω N n T Λ J) (ω : Ω) : Prop where
  state_ident : ∀ t ≤ E.horizon,
    ((E.supportHistory ω).path t).val = E.bridge.globalState t ω
  noise_ident : ∀ i m a s t,
    valueNoise (E.supportHistory ω) i m a s t = ownValueNoise E ω i m a s t
  increment : ∀ (i : Fin N) (m : Fin n) (a : T)
    (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    ownValue E ω i m a t - ownValue E ω i m a s =
      E.mind.η m * (∫ u in (s : ℝ)..(t : ℝ), (E.supportHistory ω).p u i *
        responseAt (E.supportHistory ω) a u m) + ownValueNoise E ω i m a s t
  proportional : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0)
    (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    (∀ u ∈ Icc (s : ℝ) (t : ℝ), (E.supportHistory ω).p u d = ell * (E.supportHistory ω).p u o) →
    (ownValue E ω d m a t - ell * ownValue E ω o m a t) -
      (ownValue E ω d m a s - ell * ownValue E ω o m a s) =
      ownValueNoise E ω d m a s t - ell * ownValueNoise E ω o m a s t
  approximate : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell eps : ℝ≥0)
    (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    (∀ u ∈ Icc (s : ℝ) (t : ℝ),
      |(E.supportHistory ω).p u d - ell * (E.supportHistory ω).p u o| ≤ eps) →
    |(ownValue E ω d m a t - ell * ownValue E ω o m a t) -
      (ownValue E ω d m a s - ell * ownValue E ω o m a s) -
      (ownValueNoise E ω d m a s t - ell * ownValueNoise E ω o m a s t)| ≤
      E.mind.η m * (∫ u in (s : ℝ)..(t : ℝ), eps * |responseAt (E.supportHistory ω) a u m|)

/-- F1.1--2 on the original own-noise experiment. Its construction event has full
measure, and no noise cap, identity-response shape or supplied good outcome is added. -/
theorem native_vector (E : StateExperiment Ω N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, VectorLaw E ω := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    E.own_globalState] with ω hω hstate
  have hn (i : Fin N) (m : Fin n) (a : T) (s t : ℝ) :
      valueNoise (E.supportHistory ω) i m a s t = ownValueNoise E ω i m a s t := by
    simp only [valueNoise, ownValueNoise, E.own_driver_eq hω]
  have hη : (E.supportHistory ω).data.η = E.mind.η := rfl
  refine ⟨hstate, hn, ?_, ?_, ?_⟩
  · intro i m a s t hst
    simpa only [ownValue, hn, hη] using value_increment (E.supportHistory ω) i m a s.property.1 hst
  · intro d o m a ell s t hst hp
    simpa only [ownValue, hn, hη] using
      proportional_increment (E.supportHistory ω) d o m a ell s.property.1 hst hp
  · intro d o m a ell eps s t hst hp
    simpa only [ownValue, hn, hη] using
      approximate_increment (E.supportHistory ω) d o m a ell eps s.property.1 hst
        (E.admission.learning_positive m).le hp

/-- Entire vector identity scope for 05.28.3, derived at every admitted native run. -/
structure VectorIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  complete_response : ∀ (G : PhysicalGlobalData N n T Λ) (a : T) (s : ℝ),
    responseAt G a s = G.data.response (fun m ↦ G.data.reward (G.input s) m +
      ∑ j, (assembledPresenceRate G.data (G.state s) j - G.p s j / G.data.τ a) *
        mindValue (G.state s) j m a)
  native : ∀ E : StateExperiment Ω N n T Λ J, ∀ᵐ ω ∂E.ground.μ, VectorLaw E ω

theorem vectorIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : VectorIdentity Ω N n T Λ J where
  complete_response := fun _ _ _ ↦ rfl
  native := native_vector

end
end MindFormal.ValueRetention
