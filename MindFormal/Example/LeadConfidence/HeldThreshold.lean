import MindFormal.Example.LeadConfidence.HeldDirections
import MindFormal.Tools.ScalarExit.ScaleChoices
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- OC1.10 for the native gap as the registered threshold varies. The
neighbourhood is exactly the source's interior matched-total preparation. -/
theorem held_native_threshold {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω=0)
    (G : ℝ → Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N)
    {ν υ a S d : ℝ} (hν : 0<ν) (hυ : 0<υ) (hd : 0<d)
    (hLp : 0<2*a-S) (hLS : 2*a-S<S)
    (rate : ∀ b, 2*b-S ∈ Ioo (0:ℝ) S → ∀ ω, (G b ω).data.activity.ν=ν)
    (read : ∀ b, 2*b-S ∈ Ioo (0:ℝ) S → ∀ ω t, 0≤t → ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G b ω).reads.guards false ((G b ω).realPath t) i ↔ b ≤ mindActivity ((G b ω).state t) i)
    (start : ∀ b, 2*b-S ∈ Ioo (0:ℝ) S → ∀ ω,
      mindActivity ((G b ω).state 0) fav=S/2 ∧ mindActivity ((G b ω).state 0) riv=S/2)
    (held : ∀ b, 2*b-S ∈ Ioo (0:ℝ) S → ∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0)≤(G b ω).hitTime false 0 →
      (G b ω).target fav t=(S+d)/2 ∧ (G b ω).target riv t=(S-d)/2 ∧
      (G b ω).driver t (.inr (.inl fav))=υ*B j t ω ∧
      (G b ω).driver t (.inr (.inl riv))= -υ*B j t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G b ω).reads.guards false ((G b ω).realPath t) i<0) :
    (∀ F : ℝ → ℝ, DifferentiableAt ℝ F (2*a-S) →
      HasDerivAt (fun b ↦ heldGap μ (G b) fav riv F)
        (2*(deriv F (2*a-S)-deriv (ScalarExit.accuracy (ν/(4*υ^2)) d) (2*a-S))) a) ∧
    ∃ F₁ F₂ : ℝ → ℝ,
      (∀ x, F₁ x ∈ Icc (1/2:ℝ) 1 ∧ F₂ x ∈ Icc (1/2:ℝ) 1) ∧
      F₁ 0=1/2 ∧ F₂ 0=1/2 ∧ Monotone F₁ ∧ Monotone F₂ ∧
      deriv (fun b ↦ heldGap μ (G b) fav riv F₁) a<0 ∧
      0<deriv (fun b ↦ heldGap μ (G b) fav riv F₂) a := by
  have hen : ∀ᶠ b in 𝓝 a, 2*b-S ∈ Ioo (0:ℝ) S :=
    (show ContinuousAt (fun b : ℝ ↦ 2*b-S) a by fun_prop).eventually (Ioo_mem_nhds hLp hLS)
  have heq (F : ℝ → ℝ) : (fun b ↦ heldGap μ (G b) fav riv F) =ᶠ[𝓝 a]
      (fun b ↦ F (2*b-S)-ScalarExit.accuracy (ν/(4*υ^2)) d (2*b-S)) := by
    filter_upwards [hen] with b hb
    exact held_native_gap hB j hBc hB0 (G b) fav riv hν hυ.ne' rfl hb.1 hb.2
      (rate b hb) (read b hb) (start b hb) (held b hb) F
  constructor
  · intro F hF
    exact (ScalarExit.gap_derivative_bar (ν/(4*υ^2)) d S a hLp F hF).congr_of_eventuallyEq (heq F)
  · obtain ⟨F₁,F₂,range,h₁,h₂,mono₁,mono₂,sign₁,sign₂⟩ :=
      ScalarExit.no_universal_threshold_sign (by positivity : 0<ν/(4*υ^2)) hd hLp
    have hc : HasDerivAt (fun b : ℝ ↦ 2*b-S) 2 a := by
      simpa using ((hasDerivAt_id a).const_mul 2).sub_const S
    have hf₁ := (differentiableAt_of_deriv_ne_zero (ne_of_lt sign₁)).hasDerivAt.comp a hc
    have hf₂ := (differentiableAt_of_deriv_ne_zero (ne_of_gt sign₂)).hasDerivAt.comp a hc
    have hn₁ := hf₁.congr_of_eventuallyEq (heq F₁)
    have hn₂ := hf₂.congr_of_eventuallyEq (heq F₂)
    exact ⟨F₁,F₂,range,h₁,h₂,mono₁,mono₂,by rw [hn₁.deriv]; nlinarith,
      by rw [hn₂.deriv]; nlinarith⟩

end
end MindFormal.LeadConfidence
