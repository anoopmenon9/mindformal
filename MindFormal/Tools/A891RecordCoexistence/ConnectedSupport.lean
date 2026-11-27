import MindFormal.Tools.CompanionSocial.FiniteChannels

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open Set MeasureTheory CompanionSocial

variable {Ω R S : Type*} [MeasurableSpace Ω]

/-- Only positive-mass record vertices are retained. Null labels need not
share the value of a common variable on the actual channel. -/
def SupportedVertex (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) : R ⊕ S → Prop
  | .inl r => μ {ω | X ω = r} ≠ 0
  | .inr s => μ {ω | Y ω = s} ≠ 0

def ConnectedSupport (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) : Prop :=
  ∀ u, SupportedVertex μ X Y u → ∀ v, SupportedVertex μ X Y v →
    SupportComponent μ X Y u v

/-- Countably many null cells exhaust precisely the discarded labels. -/
theorem ae_supported [Countable R] (μ : Measure Ω) (X : Ω → R) :
    ∀ᵐ ω ∂μ, μ {z | X z = X ω} ≠ 0 := by
  have every : ∀ r, ∀ᵐ ω ∂μ, X ω = r → μ {z | X z = r} ≠ 0 := by
    intro r
    by_cases h : μ {z | X z = r} ≠ 0
    · exact Filter.Eventually.of_forall fun _ _ ↦ h
    · have hn : ∀ᵐ ω ∂μ, X ω ≠ r := by
        apply ae_iff.mpr
        simpa only [not_not] using not_ne_iff.mp h
      exact hn.mono fun _ hω he ↦ (hω he).elim
  filter_upwards [ae_all_iff.mpr every] with ω hω
  exact hω (X ω) rfl

/-- Common variables on an arbitrary actual connected channel are constant
on supported vertices and almost surely. No factorization, full support,
measurability of the codomain, or restriction on null labels is assumed. -/
theorem connected_common_constant [Countable R] [Countable S] {L : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → R) (Y : Ω → S)
    (connected : ConnectedSupport μ X Y) (f : R → L) (g : S → L) (U : Ω → L)
    (left : (fun ω ↦ f (X ω)) =ᵐ[μ] U)
    (right : (fun ω ↦ g (Y ω)) =ᵐ[μ] U) :
    ∃ v, (∀ r, μ {ω | X ω = r} ≠ 0 → f r = v) ∧
      (∀ s, μ {ω | Y ω = s} ≠ 0 → g s = v) ∧ U =ᵐ[μ] fun _ ↦ v := by
  have components := (common_iff_components μ X Y f g).mp (left.trans right.symm)
  obtain ⟨ω₀, h₀⟩ := (ae_supported μ X).exists
  have hf (r) (hr : μ {ω | X ω = r} ≠ 0) : f r = f (X ω₀) :=
    components (.inl r) (.inl (X ω₀)) (connected (.inl r) hr (.inl (X ω₀)) h₀)
  have hg (s) (hs : μ {ω | Y ω = s} ≠ 0) : g s = f (X ω₀) :=
    components (.inr s) (.inl (X ω₀)) (connected (.inr s) hs (.inl (X ω₀)) h₀)
  refine ⟨f (X ω₀), hf, hg, left.symm.trans ?_⟩
  exact (ae_supported μ X).mono fun ω hω ↦ hf (X ω) hω

/-- Completed common events have probability zero or one. Values of a
chosen record representative on null atoms are deliberately unrestricted. -/
theorem connected_common_event [Countable R] [Countable S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → R) (Y : Ω → S)
    (connected : ConnectedSupport μ X Y) (E : Set Ω) (A : Set R) (B : Set S)
    (left : ∀ᵐ ω ∂μ, X ω ∈ A ↔ ω ∈ E)
    (right : ∀ᵐ ω ∂μ, Y ω ∈ B ↔ ω ∈ E) : μ E = 0 ∨ μ E = 1 := by
  classical
  let f : R → Bool := fun r ↦ decide (r ∈ A)
  let g : S → Bool := fun s ↦ decide (s ∈ B)
  let U : Ω → Bool := fun ω ↦ decide (ω ∈ E)
  have hl : (fun ω ↦ f (X ω)) =ᵐ[μ] U :=
    left.mono fun ω h ↦ by simpa only [f, U, decide_eq_decide] using h
  have hr : (fun ω ↦ g (Y ω)) =ᵐ[μ] U :=
    right.mono fun ω h ↦ by simpa only [g, U, decide_eq_decide] using h
  obtain ⟨v, _, _, hv⟩ := connected_common_constant μ X Y connected f g U hl hr
  cases v with
  | false =>
    left
    have hn : ∀ᵐ ω ∂μ, ω ∉ E := hv.mono fun ω h ↦ by simpa [U] using h
    have he : {ω | ¬ω ∉ E} = E := by ext ω; simp only [mem_ofPred_eq, not_not]
    rw [← he]
    exact ae_iff.mp hn
  | true =>
    right
    calc
      μ E = μ univ := measure_congr (hv.mono fun ω h ↦ by simpa [U] using h)
      _ = 1 := measure_univ

end
end MindFormal.A891RecordCoexistence
