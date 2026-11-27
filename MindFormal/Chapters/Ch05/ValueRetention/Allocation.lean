import MindFormal.Chapters.Ch05.ValueRetention.VectorNative
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ValueRetention
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The signed value change due to III, after subtracting its original innovation.
This is computed from the same native path; it is not a second writer. -/
def learnedChange (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (m : Fin n) (a : T) (s t : ℝ) : ℝ :=
  ownValue E ω i m a t - ownValue E ω i m a s - ownValueNoise E ω i m a s t

/-- Proportional co-presence gives proportional signed writes. A distinct allocation
requires a distinct exposure history after paying both original innovations. -/
structure AllocationLaw (E : StateExperiment Ω N n T Λ J) (ω : Ω) : Prop where
  vector : VectorLaw E ω
  scaled_drift : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0) (u : ℝ),
    (E.supportHistory ω).p u d = ell * (E.supportHistory ω).p u o →
    assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
      ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inr (.inr (.inl (d,m,a)))) =
    ell * assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
      ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inr (.inr (.inl (o,m,a))))
  proportional_change : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0)
    (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    (∀ u ∈ Icc (s : ℝ) (t : ℝ), (E.supportHistory ω).p u d = ell * (E.supportHistory ω).p u o) →
    learnedChange E ω d m a s t = ell * learnedChange E ω o m a s t
  positive_together : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0), 0 < (ell : ℝ) →
    ∀ (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    (∀ u ∈ Icc (s : ℝ) (t : ℝ), (E.supportHistory ω).p u d = ell * (E.supportHistory ω).p u o) →
    (0 < learnedChange E ω d m a s t ↔ 0 < learnedChange E ω o m a s t)
  selectivity_requires_exposure : ∀ (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0)
    (s t : HorizonTime (E.horizon : ℝ)), (s : ℝ) ≤ t →
    learnedChange E ω d m a s t ≠ ell * learnedChange E ω o m a s t →
    ∃ u ∈ Icc (s : ℝ) (t : ℝ), (E.supportHistory ω).p u d ≠ ell * (E.supportHistory ω).p u o
  nonpositive_response : ∀ (i : Fin N) (m : Fin n) (a : T) (u : ℝ),
    responseAt (E.supportHistory ω) a u m ≤ 0 →
    assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
      ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inr (.inr (.inl (i,m,a)))) ≤ 0
  zero_response : ∀ (i : Fin N) (m : Fin n) (a : T) (u : ℝ),
    responseAt (E.supportHistory ω) a u m = 0 →
    assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
      ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inr (.inr (.inl (i,m,a)))) = 0

/-- The allocation consequences are derived from F1.2 on the native draw, with
no desired acquired value, selective response or noise-free detail premise. -/
theorem allocation_of_vector (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (h : VectorLaw E ω) : AllocationLaw E ω := by
  have hc (d o : Fin N) (m : Fin n) (a : T) (ell : ℝ≥0)
      (s t : HorizonTime (E.horizon : ℝ)) (hst : (s : ℝ) ≤ t)
      (hp : ∀ u ∈ Icc (s : ℝ) (t : ℝ),
        (E.supportHistory ω).p u d = ell * (E.supportHistory ω).p u o) :
      learnedChange E ω d m a s t = ell * learnedChange E ω o m a s t := by
    have he := h.proportional d o m a ell s t hst hp
    unfold learnedChange
    linear_combination he
  refine ⟨h, ?_, hc, ?_, ?_, ?_, ?_⟩
  · intro d o m a ell u hp
    rw [value_drift, value_drift, hp]
    ring
  · intro d o m a ell hell s t hst hp
    rw [hc d o m a ell s t hst hp]
    exact mul_pos_iff_of_pos_left hell
  · intro d o m a ell s t hst hne
    by_contra hn
    push Not at hn
    exact hne (hc d o m a ell s t hst hn)
  · intro i m a u hr
    rw [value_drift]
    apply mul_nonpos_of_nonneg_of_nonpos (E.admission.learning_positive m).le
    exact mul_nonpos_of_nonneg_of_nonpos
      (E.admission.presence_nonnegative _ (((E.supportHistory ω).realPath u).property.2 i)) hr
  · intro i m a u hr
    rw [value_drift, hr, mul_zero, mul_zero]

/-- A single common full-measure original event supplies every allocation statement. -/
theorem native_allocation (E : StateExperiment Ω N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, AllocationLaw E ω :=
  (native_vector E).mono (fun ω h ↦ allocation_of_vector E ω h)

/-- Full vector allocation scope of 05.28.4, including the signed/noise boundaries. -/
structure AllocationIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  vector_scope : VectorIdentity Ω N n T Λ J
  native : ∀ E : StateExperiment Ω N n T Λ J, ∀ᵐ ω ∂E.ground.μ, AllocationLaw E ω

theorem allocationIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : AllocationIdentity Ω N n T Λ J where
  vector_scope := vectorIdentity Ω N n T Λ J
  native := native_allocation

end
end MindFormal.ValueRetention
