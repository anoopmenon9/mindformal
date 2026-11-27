import MindFormal.Run.A617Choice.NativeProbability
import MindFormal.Chapters.Ch13.DescribedPopulation
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

def frameGap (G L : ℝ → ℝ) (wg wl N : ℝ) (dS dR : Bool → ℝ) (frame : Bool) : ℝ :=
  if frame then L (2 * N / 3) - wl * L N + dR true - dS true
  else G (N / 3) - wg * G N + dS false - dR false

def FramingAlgebra : Prop :=
  (∀ (G L : ℝ → ℝ) (wg wl N : ℝ) (dS dR : Bool → ℝ),
    (G (N / 3) + dS false) - (wg * G N + dR false) = frameGap G L wg wl N dS dR false ∧
    (-wl * L N + dR true) - (-L (2 * N / 3) + dS true) = frameGap G L wg wl N dS dR true) ∧
  (∀ (F : ℝ → ℝ) (N υ w : ℝ), 0 ≤ N → υ ∈ Icc (0 : ℝ) 1 →
    ConcaveOn ℝ (Icc 0 N) F → F 0 = 0 → 0 < F N →
      υ * F N ≤ F (υ * N) ∧
      (w ≤ υ → F (υ * N) - υ * F N ≤ F (υ * N) - w * F N) ∧
      (w < υ → 0 < F (υ * N) - w * F N)) ∧
  (∀ c gap : ℝ, 0 < c → (0 < c * gap ↔ 0 < gap))

theorem framing_algebra : FramingAlgebra := by
  refine ⟨?_, ?_, ?_⟩
  · intro G L wg wl N dS dR
    constructor <;> dsimp [frameGap] <;> ring
  · intro F N υ w hN hυ hf hz hp
    have hc := hf.2 (show (0 : ℝ) ∈ Icc 0 N from ⟨le_rfl, hN⟩)
      (show N ∈ Icc 0 N from ⟨hN, le_rfl⟩)
      (show (0 : ℝ) ≤ 1 - υ from sub_nonneg.mpr hυ.2) hυ.1 (by ring)
    simp only [smul_eq_mul, hz, mul_zero, zero_add] at hc
    refine ⟨hc, ?_, ?_⟩
    · intro hw
      have hh := mul_le_mul_of_nonneg_right hw hp.le
      linarith
    · intro hw
      have hh := mul_lt_mul_of_pos_right hw hp
      linarith
  · intro c gap hc
    exact mul_pos_iff_of_pos_left hc

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {P : Type*}
  {E : P → Bool → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : P → Bool → A} {H : P → Bool → ℝ≥0}

def frameRisk (T : ∀ p f, A595Finite.Template (E p f) (a p f) (H p f))
    (D : ∀ p f, BinaryHeldRead (T p f).comparison) (slot : P → Bool → ℕ)
    (p : P) (f : Bool) : ℝ :=
  nativeProbability (E p f) (a p f) (H p f) (D p f).clock (slot p f)
    ((D p f).port (if f then 0 else 1))

/-- 16.25.7: DW5.6 with complete description / routing residuals, paid
native qualification and all - rival margins. Port zero is sure in the
saved frame and risky in the deaths frame. Primitive matched local
calibration turns each displayed full score gap into a requirement gap;
the theorem derives the two actual native probability bounds. Concavity
and underweighting strengthen the zero - residual gaps, without requiring
loss aversion. A common specified preparation distribution is then
integrated, retaining the worst contribution -1 outside its certified
mass. The full lower bound is 2 * mass - 1 - integral(Qsaved + Qdeaths), and a
positive bound gives the conditional population direction. No desired
probability difference, fitted percentage or acquisition is assumed. -/
@[clause "16.25" 7]
theorem result_16_25_7_L621 [Finite J] [MeasurableSpace P]
    (ν : Measure P) [IsProbabilityMeasure ν] (certified : Set P)
    (hm : MeasurableSet certified)
    (T : ∀ p f, A595Finite.Template (E p f) (a p f) (H p f))
    (D : ∀ p f, BinaryHeldRead (T p f).comparison) (slot : P → Bool → ℕ)
    (G L : P → ℝ → ℝ) (wg wl population : P → ℝ) (dS dR : P → Bool → ℝ)
    (γ : P → Bool → ℝ)
    (targets : ∀ p ∈ certified, ∀ f,
      (D p f).target ((D p f).port 1) = (D p f).target ((D p f).port 0))
    (positive : ∀ p ∈ certified, ∀ f, 0 < (D p f).target ((D p f).port 0))
    (calibration : ∀ p ∈ certified, ∀ f,
      (D p f).need ((D p f).port 1) = (D p f).need ((D p f).port 0) +
        γ p f * frameGap (G p) (L p) (wg p) (wl p) (population p) (dS p) (dR p) f)
    (margin : ∀ p ∈ certified, ∀ f, 2 * (D p f).error <
      γ p f * frameGap (G p) (L p) (wg p) (wl p) (population p) (dS p) (dR p) f)
    (released : ∀ p ∈ certified, ∀ f ω, ω ∈ (T p f).parameters.stream →
      (E p f).observed.nativeRelease (H p f) ω (a p f) (D p f).clock (slot p f) = 0)
    (deadline : ∀ p ∈ certified, ∀ f, (D p f).need ((D p f).port 0) + (D p f).error <
      held (D p f).ν ((D p f).target ((D p f).port 0)) (H p f))
    (hprob : ∀ f, Integrable (fun p ↦ frameRisk T D slot p f) ν)
    (herror : IntegrableOn (fun p ↦ (T p false).noise.failure + (T p true).noise.failure)
      certified ν) :
    FramingAlgebra ∧
    (∀ p ∈ certified,
      frameRisk T D slot p false ≤ (T p false).noise.failure ∧
      1 - (T p true).noise.failure ≤ frameRisk T D slot p true) ∧
    (2 * ν.real certified - 1 -
        (∫ p in certified, (T p false).noise.failure + (T p true).noise.failure ∂ν) ≤
      (∫ p, frameRisk T D slot p true ∂ν) - (∫ p, frameRisk T D slot p false ∂ν)) ∧
    (0 < 2 * ν.real certified - 1 -
        (∫ p in certified, (T p false).noise.failure + (T p true).noise.failure ∂ν) →
      (∫ p, frameRisk T D slot p false ∂ν) < (∫ p, frameRisk T D slot p true ∂ν)) := by
  have individual (p : P) (hp : p ∈ certified) (f : Bool) :=
    binaryHeld_probabilities (E p f) (T p f) (D p f) (slot p f) (released p hp f)
      (deadline p hp f) (by
        rw [targets p hp f]
        apply mul_lt_mul_of_pos_right _ (positive p hp f)
        rw [calibration p hp f]
        linarith [margin p hp f])
  have hb (p : P) (hp : p ∈ certified) :
      frameRisk T D slot p false ≤ (T p false).noise.failure ∧
      1 - (T p true).noise.failure ≤ frameRisk T D slot p true :=
    ⟨(individual p hp false).2, (individual p hp true).1⟩
  have hg := DescribedChoice.preparation_gap ν certified hm
    (fun p ↦ frameRisk T D slot p false) (fun p ↦ frameRisk T D slot p true)
    (fun p ↦ (T p false).noise.failure + (T p true).noise.failure)
    (hprob false) (hprob true) herror (fun p ↦
      ⟨(nativeProbability_bounds (E p true) _ _ _ _ _).1,
        (nativeProbability_bounds (E p false) _ _ _ _ _).2⟩)
    (by intro p hp; have hh := hb p hp; linarith)
  exact ⟨framing_algebra, hb, hg, fun h ↦ by linarith⟩

end
end MindFormal.A617Choice
