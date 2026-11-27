import MindFormal.Chapters.Ch07Concepts.A695LearningValue.MarkClock
import MindFormal.Chapters.Ch07Concepts.A695LearningValue.AB14
import MindFormal.Chapters.Ch07Concepts.A695LearningValue.Unsettled
import MindFormal.Chapters.Ch07Concepts.A695LearningValue.LocalCheck
import MindFormal.Chapters.Ch07Concepts.A695LearningValue.Evidence
import MindFormal.Chapters.Ch07Concepts.A695LearningValue.Formation
import MindFormal.Run.A695LearningValue.Mean
import MindTag

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- P: 10.17.6 / CC9.5. H: two supplied complete admitted native runs,
minimal activity reflection, the printed signed coefficient bounds and
original cumulative difference-noise budget on a finite interval. All
coefficients are evaluated on their own full native paths. C: the clamped
coefficient gamma*d0-M*max(zeta,0) gives the signed lower bound. Sign 1
is the forward direction and sign -1 the reverse, including unrestricted
negative zeta and zero damping, where decayIntegral is H. Native damping
and forcing integrability are derived from C1 and the original II equations.
No constant-loading restriction, scalar replacement noise, supplied final
bank or success premise. Both II writers and the full prediction survive. -/
@[clause "10.17" 6]
theorem result_10_17_6_L698 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k l : ℕ,
      H ≤ (E.equations.window k).time ω ∧ H ≤ (F.equations.window l).time ω ∧
      ∀ (i j : Fin (N a)) (sign L γ d0 M ζ χ : ℝ), 0 ≤ L → 0 < γ → 0 < d0 →
      0 < γ * d0 - M * max ζ 0 →
      linkPath E a ω i j 0 = linkPath F a ω i j 0 →
      (∀ t ∈ Icc (0 : ℝ) H, γ ≤ writeGain E a ω t - writeGain F a ω t) →
      (∀ t ∈ Icc (0 : ℝ) H, 0 ≤ writeGain E a ω t ∧ writeGain E a ω t ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) H, d0 ≤ sign * sourceBracket F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H, -ζ ≤ sign * sourceRemainder E F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H,
        0 ≤ completeLoss E a ω i j t ∧ completeLoss E a ω i j t ≤ L) →
      (∀ t ∈ Icc (0 : ℝ) H, |sign *
        (GivenCompleteHistory.innovation E k a (.inl (i,j)) ω t -
          GivenCompleteHistory.innovation F l a (.inl (i,j)) ω t)| ≤ χ) →
      (γ * d0 - M * max ζ 0) * Concepts.L79.decayIntegral L H - 2 * χ ≤
        sign * (linkPath E a ω i j H - linkPath F a ω i j H) :=
  native_clamped_write E F floorE floorF

/-- P: 10.18.5 / AB1.4. H: two supplied complete admitted native runs
with activity reflection only; the source's signed coefficient, entering
row and original cumulative innovation budgets occur inside the stated
implications. C: the signed two-run bound (and its reverse), including
zero damping, and the zero-row sufficient direction before acquisition.
The same theorem includes the blank return with old links retained,
short persistence on clamped native intervals and finite sufficient link
levels. C1 and the full original equation derive integrability and all
native bindings. No constant-noise restriction or assumed final bank. -/
@[clause "10.18" 5]
theorem result_10_18_5_L698 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) : NativeAB14 E F :=
  native_ab14 E F floorE floorF

end
end MindFormal.A695LearningValue

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- P: 10.17.12, CC9 stationary expectation constraints. H: a supplied
complete native run with activity reflection only, a stationary augmented
law's coordinate/writer laws and displayed integrable products, and genuine
global original predictable L2 noise rows. C: full gain-weighted II and III
balance, D4's mean trace equals mean activity, I retains the nonnegative
floor rate, and the matrix equation retains its centered covariance term.
The centering step follows from original-row uniqueness and finite L2
integrals. No independence, product-of-means substitution, assumed balanced
writer, terminal-local-martingale shortcut or stationary-law existence. -/
@[clause "10.17" 12]
theorem result_10_17_12_L698 (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryConditions E a)
    (rows : ∀ c, A672Repairs.OriginalL2 (ℱ := ℱ) (μ := μ) 1
      (A672Repairs.coordinateLoading E a c))
    (hb : ∀ i j, Integrable (A617Market.rowForce E a i j 0) μ)
    (hA : ∀ i j k, Integrable (A617Market.rowMatrix E a i j k 0) μ)
    (hAW : ∀ i j k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ) : WholeMindBalance E a :=
  whole_mind_balance E floor a (centered_of_originalL2 E a h rows) hb hA hAW

end
end MindFormal.A695LearningValue

