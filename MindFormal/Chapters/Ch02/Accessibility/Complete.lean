import MindFormal.Run.AccessibleOutcome.Consequences
set_option linter.style.header false

namespace MindFormal.Accessibility
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 02.20.10 RP17--18, constant invertible loading on every noisy I--III
coordinate: the complete quantitative native accessibility conclusion. Each
proposed path supplies only its actual start, absolute continuity, D4, strict
open guard clearances and the explicit RP17 finite-energy hold. Actual native
label inclusion and probability are conclusions. The printed factor is
(4/pi)*(exp(-ell)-exp(-9*ell)/3), ell=pi^2*H/(8*r^2).
Two accessible labels have separate prices, disjoint actual first-label events
and complementary upper bounds. Strict open alternatives are characterized by
the ACTUAL path-law support; boundary ties are outside that characterization. -/
def CompleteConclusion (C : ConstantSetting H Ω N n T Λ) : Prop :=
  (∀ i (P : Corridor C.deterministic i) (he : P.FiniteEnergy C.loading)
      (r : ℝ) (_hr : 0 < r) (_hc : P.error C.loading C.inputBound r < P.clearance),
    0 < BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ∧
      BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ≤
        C.ground.μ.real (C.firstLabel i) ∧
      BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ≤
        C.ground.μ.real (C.firstLabel i) ∧
      C.sourceTube P he r ≤ᵐ[C.ground.μ] C.firstLabel i) ∧
  (∀ (i j : Fin N) (_hij : i ≠ j)
      (P : Corridor C.deterministic i) (R : Corridor C.deterministic j)
      (_heP : P.FiniteEnergy C.loading) (_heR : R.FiniteEnergy C.loading)
      (r s : ℝ) (_hr : 0 < r) (_hs : 0 < s)
      (_hcP : P.error C.loading C.inputBound r < P.clearance)
      (_hcR : R.error C.loading C.inputBound s < R.clearance),
    Disjoint (C.firstLabel i) (C.firstLabel j) ∧
      0 < C.ground.μ.real (C.firstLabel i) ∧
      0 < C.ground.μ.real (C.firstLabel j) ∧
      C.ground.μ.real (C.firstLabel j) ≤ 1 -
        BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-P.energy C.loading) ∧
      C.ground.μ.real (C.firstLabel i) ≤ 1 -
        BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) s) ^
          (2 * Fintype.card (Noisy N n T)) * Real.exp (-R.energy C.loading)) ∧
  (∀ i (P : Corridor C.deterministic i) (_he : P.FiniteEnergy C.loading),
    (∃ r : ℝ, 0 < r ∧ P.error C.loading C.inputBound r < P.clearance) ∧
      0 < C.ground.μ.real (C.firstLabel i)) ∧
  (∀ (A : Set C(ℝ≥0, PhysicalState N n T Λ)), IsOpen A →
    (0 < C.ground.μ {ω | (C.actual ω).path ∈ A} ↔
      (A ∩ (C.ground.μ.map (fun ω ↦ (C.actual ω).path)).support).Nonempty))

/-- 02.20.10 RP17--18: construct every part of the complete accessibility
conclusion from the primitive admitted constant experiment and the source's
proposed-path hypotheses. No tube/event identity or probability is supplied. -/
theorem complete (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H) :
    CompleteConclusion C := by
  refine ⟨?_, ?_, ?_, fun A hA ↦ C.open_alternative hA⟩
  · intro i P he r hr hc
    have h := C.firstLabel_lower_bound hH P he hr hc
    exact ⟨h.1, h.2, C.firstLabel_price hH P he hr hc, C.tube_firstLabel P he hr hc⟩
  · intro i j hij P R heP heR r s hr hs hcP hcR
    exact C.two_outcomes hH hij P R heP heR hr hs hcP hcR
  · intro i P he
    exact ⟨C.small_radius P, C.firstLabel_pos hH P he⟩

end
end MindFormal.Accessibility
