import MindFormal.Chapters.Ch07Concepts.A695LearningValue.BlankWrite

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The complete AB1.4 comparison and its pre-acquisition sufficient
conditions, all on the original supplied histories. The fields include the
zero-row incoming direction, the blank return with its full old prediction,
C1 continuity on a clamped native interval, short persistence and finite
link levels from the original equation. No success or final bank is a field. -/
structure NativeAB14 : Prop where
  signed :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k l : ℕ,
      H ≤ (E.equations.window k).time ω ∧ H ≤ (F.equations.window l).time ω ∧
      ∀ (i j : Fin (N a)) (sign L γ χ : ℝ), 0 ≤ L → 0 ≤ γ →
      0 ≤ sign * (linkPath E a ω i j 0 - linkPath F a ω i j 0) →
      (∀ t ∈ Icc (0 : ℝ) H,
        0 ≤ completeLoss E a ω i j t ∧ completeLoss E a ω i j t ≤ L) →
      (∀ t ∈ Icc (0 : ℝ) H, γ ≤ sign * netWrite E F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H, |sign *
        (GivenCompleteHistory.innovation E k a (.inl (i,j)) ω t -
          GivenCompleteHistory.innovation F l a (.inl (i,j)) ω t)| ≤ χ) →
      Real.exp (-(L * (H : ℝ))) *
          (sign * (linkPath E a ω i j 0 - linkPath F a ω i j 0)) +
        γ * Concepts.L79.decayIntegral L H - 2 * χ ≤
          sign * (linkPath E a ω i j H - linkPath F a ω i j H)
  zero_row (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hβ : (E.observed.member a).drift.β = (F.observed.member a).drift.β)
    (hzE : ∀ k, linkPath E a ω i k t = 0)
    (hzF : ∀ k, linkPath F a ω i k t = 0)
    {b e mlo mhi cp cm : ℝ} (hb : 0 < b) (he : 0 ≤ e)
    (hxE : mindActivity (GivenCompleteHistory.state E.observed a ω t) i = b)
    (hxF : mindActivity (GivenCompleteHistory.state F.observed a ω t) i = b)
    (heE : writeDrive E a ω i t = e) (heF : writeDrive F a ω i t = e)
    (hlo : 0 < mlo) (hmE : mlo ≤ writeGain E a ω t)
    (hmFlo : mlo ≤ writeGain F a ω t) (hmF : writeGain F a ω t ≤ mhi)
    (hcp : cp ≤ writePresence E a ω j t) (hcm : writePresence F a ω j t ≤ cm)
    (hcp0 : 0 ≤ cp) (hc0 : 0 ≤ writePresence F a ω j t)
    (hgap : mhi * cm < mlo * cp) :
    0 < ((1 - (E.observed.member a).drift.β) * e +
        (E.observed.member a).drift.β * b) * (mlo * cp - mhi * cm) ∧
      ((1 - (E.observed.member a).drift.β) * e +
        (E.observed.member a).drift.β * b) * (mlo * cp - mhi * cm) ≤
        GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j)) -
          GivenCompleteHistory.writer F a ω t.toNNReal (.inl (i, j))
  blank_return (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hz : linkPath E a ω i j t = 0) (hm : 0 < writeGain E a ω t)
    (hp : 0 < writePresence E a ω j t)
    (ht : 0 < (1 - (E.observed.member a).drift.β) *
      (writeDrive E a ω i t - ∑ k ∈ Finset.univ.erase j,
        linkPath E a ω i k t * mindActivity (GivenCompleteHistory.state E.observed a ω t) k) +
        (E.observed.member a).drift.β *
          mindActivity (GivenCompleteHistory.state E.observed a ω t) i) :
    0 < GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j))
  clamped_continuity (a : A) (ω : Ω)
    (hp : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (i j : Fin (N a)) (H : ℝ≥0) (u q : Fin (N a) → ℝ)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, E.observed.input t.toNNReal ω a = u)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, E.observed.rawMode t.toNNReal ω a = q) :
    ContinuousOn (fun t : ℝ ↦ GivenCompleteHistory.writer E a ω t.toNNReal
      (.inl (i, j))) (Icc 0 (H : ℝ))
  strict_persistence {f : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hc : ContinuousOn f (Icc 0 H)) (h0 : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ t ∈ Icc 0 δ, f 0 / 2 < f t
  finite_lower :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k : ℕ,
      H ≤ (E.equations.window k).time ω ∧ ∀ (i j : Fin (N a)) (d χ : ℝ),
      (∀ t ∈ Icc (0 : ℝ) H,
        d ≤ GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j))) →
      (∀ t ∈ Icc (0 : ℝ) H,
        |GivenCompleteHistory.innovation E k a (.inl (i, j)) ω t| ≤ χ) →
      linkPath E a ω i j 0 + H * d - χ ≤ linkPath E a ω i j H

theorem native_ab14 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) : NativeAB14 E F where
  signed := native_signed_write E F floorE floorF
  zero_row := zero_row_native_direction E F
  blank_return := blank_return_native_direction E
  clamped_continuity := native_clamped_writer_continuous E
  strict_persistence := strict_short_interval
  finite_lower := native_write_lower E floorE

end
end MindFormal.A695LearningValue
