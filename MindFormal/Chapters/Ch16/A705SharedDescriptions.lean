import MindFormal.Tools.A705SharedDescriptions.Residual
import MindFormal.Tools.A705SharedDescriptions.Projection
import MindFormal.Tools.A705SharedDescriptions.PairRisk
import MindFormal.Tools.A705SharedDescriptions.Privacy
import MindFormal.Tools.A705SharedDescriptions.CutExcess
import MindFormal.Tools.A705SharedDescriptions.RowAlgebra
import MindFormal.Chapters.Ch16.A705SharedDescriptions.Drift
import MindFormal.Chapters.Ch16.A705SharedDescriptions.Orderings
import MindFormal.Chapters.Ch16.A705SharedDescriptions.Transfer
import MindFormal.Tools.A705SharedDescriptions.Interaction
import MindFormal.Run.A666Repairs.Centered
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

/-! 19.29 (supporting): minds share a distinction without sharing a decoder.
Its finite description geometry, record risks, shared-cut release, private
floor, complete balances and local directions, each at its printed scope. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Classical Finset Matrix MeasureTheory ProbabilityTheory A641Practice

/-- 19.29.1, part 1's first ordering. A mind whose declared carving `P_A`
refines every case of another's `P_B` can represent the other's descriptions
on that carving: every `B` block-function lies in `A`'s block-function space,
every `B` block indicator is the sum of the `A` block indicators inside it, and
on any positive-mass atoms every `B`-coded target has `A` residual zero and is
its own `A` block mean. A capacity statement: no observation, coefficient or
read of `B` is supplied. -/
@[clause "19.29" 1]
theorem result_19_29_1_L707 {X : Type*} [Fintype X] (PA PB : Setoid X) (hAB : PA ≤ PB) :
    blockSpace PB ≤ blockSpace PA ∧
      (∀ z y, blockIndicator PB z y = ∑ c ∈ (Finset.univ : Finset (Quotient PA)).filter
        (fun c ↦ PB z c.out), (if (Quotient.mk PA y : Quotient PA) = c then 1 else 0)) ∧
      ∀ w : X → ℝ, (∀ z, 0 < w z) → ∀ f ∈ blockSpace PB,
        residual w PA f = 0 ∧ blockMean w PA f = f := by
  have hle := (refines_iff_blockSpace_le PA PB).mp hAB
  refine ⟨hle, fun z y ↦ blockIndicator_sum hAB z y, fun w hw f hf ↦ ?_⟩
  have hfA : BlockConstant PA f := hle hf
  refine ⟨?_, blockMean_of_constant hw hfA⟩
  rcases (residual_pos_iff (P := PA) hw f).1.lt_or_eq with h | h
  · obtain ⟨z, z', hzz, hne⟩ := (residual_pos_iff (P := PA) hw f).2.mp h
    exact absurd (hfA hzz) hne
  · exact h.symm

/-- 19.29.2. That representation capacity alone supplies no acquired predictor
of the other mind. On positive-mass atoms with `P_A` refining `P_B`, a
`B`-coded target has zero `A` representation residual, yet `A`'s block-function
space contains implemented estimates with every squared error `e ≥ 0`: the
capacity fixes no predictor. For a general square-integrable target, actual
record and closed available span, MT1.2 splits any implemented estimate's risk
into missing information, unavailable representation and execution, so a
correct prediction needs all three. -/
@[clause "19.29" 2]
theorem result_19_29_2_L707 {X : Type*} [Fintype X] [Nonempty X] (PA PB : Setoid X) (hAB : PA ≤ PB)
    (w : X → ℝ) (hw : ∀ z, 0 < w z) (f : X → ℝ) (hf : f ∈ blockSpace PB) :
    residual w PA f = 0 ∧ (∀ e : ℝ, 0 ≤ e → ∃ g ∈ blockSpace PA, loss w f g = e) ∧
      ∀ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ m₀)
        (Z est : Ω →₂[μ] ℝ) (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection],
        V ≤ @lpMeas Ω ℝ ℝ _ _ _ m m₀ 2 μ → est ∈ V →
          ‖Z - est‖ ^ 2 = ‖Z - recordPosterior hm Z‖ ^ 2 +
            ‖recordPosterior hm Z - V.starProjection Z‖ ^ 2 + ‖V.starProjection Z - est‖ ^ 2 := by
  have h1 := (result_19_29_1_L707 PA PB hAB).2.2 w hw f hf
  refine ⟨h1.1, fun e he ↦ ?_, fun Ω m₀ μ m hm Z est V _ hV hest ↦ three_errors hm Z est V hV hest⟩
  have hW : 0 < ∑ z, w z := Finset.sum_pos (fun z _ ↦ hw z) Finset.univ_nonempty
  set c := Real.sqrt (e / ∑ z, w z)
  refine ⟨fun z ↦ f z + c, ?_, ?_⟩
  · intro z z' h
    simp only [((refines_iff_blockSpace_le PA PB).mp hAB hf) h]
  · simp only [loss, sub_add_cancel_left, norm_neg, Real.norm_eq_abs, sq_abs]
    rw [← sum_mul, Real.sq_sqrt (div_nonneg he hW.le), mul_div_cancel₀ _ hW.ne']

/-- 19.29.3. For finite calibrated descriptions, partition refinement is
exactly inclusion of block-function spaces: `P` refines `Q` if and only if
every function constant on `Q`'s blocks is constant on `P`'s. -/
@[clause "19.29" 3]
theorem result_19_29_3_L707 {X : Type*} (P Q : Setoid X) :
    P ≤ Q ↔ blockSpace Q ≤ blockSpace P := refines_iff_blockSpace_le P Q

/-- 19.29.4, MT1.1. For any declared finite target in a real inner product
space (a description vector in stated units), on positive-mass atoms the block
mean is the unique best block-constant approximation; every block-constant
approximation loses exactly the residual plus the weighted distance to the
mean; the residual is the within-block squared variation
`∑_K (∑_{z∈K} μ_z‖𝔷_z‖² - ‖∑_{z∈K} μ_z𝔷_z‖²/μ(K))`; and with the weights the
actual history law's atom masses of a declared measurable label, every
approximation's loss is its actual expected squared error. -/
@[clause "19.29" 4]
theorem result_19_29_4_L707 {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Setoid X) (w : X → ℝ) (hw : ∀ z, 0 < w z) (f : X → E) :
    residual w P f = ∑ c : Quotient P,
        ((∑ z with (Quotient.mk P z) = c, w z * ‖f z‖ ^ 2) -
          ‖∑ z with (Quotient.mk P z) = c, w z • f z‖ ^ 2 / blockMass w P c.out) ∧
      (∀ g : X → E, BlockConstant P g →
        loss w f g = residual w P f + ∑ z, w z * ‖blockMean w P f z - g z‖ ^ 2 ∧
          residual w P f ≤ loss w f g ∧ (loss w f g = residual w P f ↔ g = blockMean w P f)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableSpace X]
        [MeasurableSingletonClass X] (lab : Ω → X), Measurable lab →
        (∀ z, w z = μ.real (lab ⁻¹' {z})) → ∀ g : X → E,
          ∫ ω, ‖f (lab ω) - g (lab ω)‖ ^ 2 ∂μ = loss w f g := by
  refine ⟨residual_formula hw f, fun g hg ↦ ⟨loss_expansion hw f g hg,
    (residual_optimal hw f g hg).1, (residual_optimal hw f g hg).2⟩, ?_⟩
  intro Ω _ μ _ _ _ lab hlab hwμ g
  rw [atom_weights_integral μ lab hlab (fun z ↦ ‖f z - g z‖ ^ 2), loss]
  exact sum_congr rfl fun z _ ↦ by rw [hwμ z]

/-- 19.29.5. On positive-mass atoms the reverse residual is positive exactly
for a target varying inside a block; a set `F` inside one coarse block `K` has
coarse residual `μ(F)(1 - μ(F)/μ(K))`; and when `P` strictly refines `Q`, the
indicator of a finer block inside a larger coarse block has that exact
positive coarse residual, while every target constant on `Q`'s blocks has
zero residual. -/
@[clause "19.29" 5]
theorem result_19_29_5_L707 {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : X → ℝ) (hw : ∀ z, 0 < w z) :
    (∀ (P : Setoid X) (f : X → E), 0 ≤ residual w P f ∧
      (0 < residual w P f ↔ ∃ z z', P z z' ∧ f z ≠ f z')) ∧
    (∀ (P : Setoid X) (z₀ : X) (F : Finset X), (∀ y ∈ F, P z₀ y) →
      residual w P (fun y ↦ if y ∈ F then (1 : ℝ) else 0) =
        (∑ y ∈ F, w y) * (1 - (∑ y ∈ F, w y) / blockMass w P z₀)) ∧
    ∀ P Q : Setoid X, P ≤ Q → ¬ Q ≤ P →
      (∃ z₀ : X, blockIndicator P z₀ ∈ blockSpace P ∧
        residual w Q (blockIndicator P z₀) =
          blockMass w P z₀ * (1 - blockMass w P z₀ / blockMass w Q z₀) ∧
        0 < residual w Q (blockIndicator P z₀)) ∧
      ∀ f ∈ blockSpace Q, residual w Q f = 0 := by
  refine ⟨fun P f ↦ residual_pos_iff hw f, fun P z₀ F hF ↦ residual_indicator hw z₀ F hF,
    fun P Q hPQ hst ↦ ⟨?_, fun f hf ↦ ?_⟩⟩
  · obtain ⟨z₀, h1, h2, _, h4⟩ := strict_refinement_residual (P := P) hw hPQ hst
    exact ⟨z₀, h1, h2, h4⟩
  · rcases (residual_pos_iff (P := Q) hw f).1.lt_or_eq with h | h
    · obtain ⟨z, z', hzz, hne⟩ := (residual_pos_iff (P := Q) hw f).2.mp h
      exact absurd (hf hzz) hne
    · exact h.symm

/-- 19.29.6. Additional observations leave the reverse error unchanged while
the target, distribution and representation space stay fixed: any estimate in
the block space, with coefficients estimated from any further observation `θ`,
loses at least the residual, also on average over the observations' law, and
the block mean attains it. In `L²` of the actual history, for a fixed closed
available span inside the record's functions, the missing-information and
unavailable-representation errors always sum to the span's projection error,
however large the record. -/
@[clause "19.29" 6]
theorem result_19_29_6_L707 {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Setoid X) (w : X → ℝ) (hw : ∀ z, 0 < w z) (f : X → E) :
    (∀ (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
        (est : Θ → X → E), (∀ θ, BlockConstant P (est θ)) →
        Integrable (fun θ ↦ loss w f (est θ)) ν →
        (∀ θ, residual w P f ≤ loss w f (est θ)) ∧ residual w P f ≤ ∫ θ, loss w f (est θ) ∂ν) ∧
      loss w f (blockMean w P f) = residual w P f ∧
      ∀ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ m₀)
        (Z : Ω →₂[μ] ℝ) (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection],
        V ≤ @lpMeas Ω ℝ ℝ _ _ _ m m₀ 2 μ →
          ‖Z - recordPosterior hm Z‖ ^ 2 + ‖recordPosterior hm Z - V.starProjection Z‖ ^ 2 =
            ‖Z - V.starProjection Z‖ ^ 2 := by
  refine ⟨fun Θ _ ν _ est hest hint ↦ ?_, rfl,
    fun Ω m₀ μ m hm Z V _ hV ↦ record_growth_fixed_span hm Z V hV⟩
  obtain ⟨h1, h2, _⟩ := observations_floor hw f ν est hest hint
  exact ⟨h1, h2⟩

/-- 19.29.13, MT1.3. A separately verified inclusion `K₀ ≤ K₁` of available
feature spaces (closed, with orthogonal projections, in `L²` of the actual
history or any real inner product space) has exactly the projection
consequence: the squared-error gain is `‖P₁Z - P₀Z‖² ≥ 0`, strict exactly when
the added projection is nonzero. -/
@[clause "19.29" 13]
theorem result_19_29_13_L707 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K₀ K₁ : Submodule ℝ E) [K₀.HasOrthogonalProjection] [K₁.HasOrthogonalProjection]
    (h : K₀ ≤ K₁) (Z : E) :
    ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 =
        ‖K₁.starProjection Z - K₀.starProjection Z‖ ^ 2 ∧
      0 ≤ ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 ∧
      (0 < ‖Z - K₀.starProjection Z‖ ^ 2 - ‖Z - K₁.starProjection Z‖ ^ 2 ↔
        K₁.starProjection Z ≠ K₀.starProjection Z) := nested_gain K₀ K₁ h Z

/-- 19.29.14, MT1.4. The common description carving is the partition meet:
the finest common coarsening of the two private carvings (Mathlib's `⊔` on
setoids, the source's `∧`). Its block-function space is exactly the
intersection of the private spaces; its dimension is its block count, at most
the smaller private count, with equality exactly when one carving refines the
other. -/
@[clause "19.29" 14]
theorem result_19_29_14_L707 {X : Type*} [Fintype X] (P Q : Setoid X) :
    (P ≤ commonCarving P Q ∧ Q ≤ commonCarving P Q ∧
      ∀ R : Setoid X, P ≤ R → Q ≤ R → commonCarving P Q ≤ R) ∧
    blockSpace (commonCarving P Q) = blockSpace P ⊓ blockSpace Q ∧
    Module.finrank ℝ (blockSpace (commonCarving P Q)) = Fintype.card (Quotient (commonCarving P Q)) ∧
    Fintype.card (Quotient (commonCarving P Q)) ≤
        min (Fintype.card (Quotient P)) (Fintype.card (Quotient Q)) ∧
      (Fintype.card (Quotient (commonCarving P Q)) =
          min (Fintype.card (Quotient P)) (Fintype.card (Quotient Q)) ↔ P ≤ Q ∨ Q ≤ P) :=
  ⟨⟨le_sup_left, le_sup_right, fun _ h₁ h₂ ↦ sup_le h₁ h₂⟩, blockSpace_common P Q,
    finrank_blockSpace _, (common_card P Q).1, (common_card P Q).2⟩

/-- 19.29.15. Pooling the declared description records gives the partition
join: the pooled record's carving is the coarsest common refinement of the
private records' carvings (Mathlib's `⊓`, the source's `∨`); on the actual
history the pooled record generates the join of the two record algebras; both
private description spaces lie in the pooled one, which can carry an
interaction (`PQ` on two bits) absent from the sum of the private spaces. -/
@[clause "19.29" 15]
theorem result_19_29_15_L707 {X YA YB : Type*} (RA : X → YA) (RB : X → YB) :
    Setoid.ker (fun z ↦ (RA z, RB z)) = pooledCarving (Setoid.ker RA) (Setoid.ker RB) ∧
      (pooledCarving (Setoid.ker RA) (Setoid.ker RB) ≤ Setoid.ker RA ∧
        pooledCarving (Setoid.ker RA) (Setoid.ker RB) ≤ Setoid.ker RB ∧
        ∀ R : Setoid X, R ≤ Setoid.ker RA → R ≤ Setoid.ker RB →
          R ≤ pooledCarving (Setoid.ker RA) (Setoid.ker RB)) ∧
      blockSpace (Setoid.ker RA) ⊔ blockSpace (Setoid.ker RB) ≤
        blockSpace (pooledCarving (Setoid.ker RA) (Setoid.ker RB)) ∧
      (∀ (Ω : Type) (lab : Ω → X) [MeasurableSpace YA] [MeasurableSpace YB],
        MeasurableSpace.comap (fun ω ↦ (RA (lab ω), RB (lab ω))) inferInstance =
          MeasurableSpace.comap (fun ω ↦ RA (lab ω)) inferInstance ⊔
            MeasurableSpace.comap (fun ω ↦ RB (lab ω)) inferInstance) ∧
      twoBitAnd ∈ blockSpace (pooledCarving (Setoid.ker Prod.fst) (Setoid.ker Prod.snd)) ∧
      twoBitAnd ∉ blockSpace (Setoid.ker (Prod.fst : Bool × Bool → Bool)) ⊔
        blockSpace (Setoid.ker (Prod.snd : Bool × Bool → Bool)) :=
  ⟨pooled_records RA RB, ⟨inf_le_left, inf_le_right, fun _ h₁ h₂ ↦ le_inf h₁ h₂⟩,
    blockSpace_pooled _ _, fun _ _ _ _ ↦ MeasurableSpace.comap_prodMk _ _,
    twoBitAnd_pooled, twoBitAnd_not_sum⟩

/-- 19.29.16, MT1.5. With `V` the recipient's available span, `φ` the
partner's calibrated features, `h = (I - P_V)φ`, `Γ = E[hhᵀ]` (possibly
singular), `b = E[h(Z - P_V Z)]`: the additional error of coefficients `d` is
`‖Z-P_VZ‖² - (2dᵀb - dᵀΓd)`; `Γ†b` (Moore-Penrose) solves `Γd = b`
and attains the exact linear gain `bᵀΓ†b`, which is nonnegative and positive
exactly when `b ≠ 0`; the optimum over the recipient's span enlarged by the
partner's features is `‖Z-P_VZ‖² - bᵀΓ†b`; a feature already recoverable has
`h = 0`; `Γ†` satisfies the four Penrose equations. -/
@[clause "19.29" 16]
theorem result_19_29_16_L707 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : Type*} [Fintype k] [DecidableEq k] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (φ : k → E) (Z : E) :
    ((∀ d : k → ℝ, ‖(Z - V.starProjection Z) - ∑ a, d a • residFeature V φ a‖ ^ 2 =
        ‖Z - V.starProjection Z‖ ^ 2 -
          (2 * (d ⬝ᵥ targetCov V φ Z) - d ⬝ᵥ (featureCov V φ *ᵥ d))) ∧
      featureCov V φ *ᵥ gainCoeff V φ Z = targetCov V φ Z ∧
      ‖(Z - V.starProjection Z) - ∑ a, gainCoeff V φ Z a • residFeature V φ a‖ ^ 2 =
        ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ∧
      (∀ d : k → ℝ, ‖(Z - V.starProjection Z) - ∑ a, gainCoeff V φ Z a • residFeature V φ a‖ ^ 2 ≤
        ‖(Z - V.starProjection Z) - ∑ a, d a • residFeature V φ a‖ ^ 2) ∧
      0 ≤ linearGain V φ Z ∧ (0 < linearGain V φ Z ↔ targetCov V φ Z ≠ 0) ∧
      (∀ v ∈ V, ∀ d : k → ℝ, ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ≤
        ‖Z - (v + ∑ a, d a • φ a)‖ ^ 2) ∧
      ‖Z - ((V.starProjection Z - ∑ a, gainCoeff V φ Z a • V.starProjection (φ a)) +
          ∑ a, gainCoeff V φ Z a • φ a)‖ ^ 2 = ‖Z - V.starProjection Z‖ ^ 2 - linearGain V φ Z ∧
      (∀ a, φ a ∈ V → residFeature V φ a = 0)) ∧
    (featureCov V φ * symPinv (featureCov V φ) (featureCov_hermitian V φ) * featureCov V φ =
        featureCov V φ ∧
      symPinv (featureCov V φ) (featureCov_hermitian V φ) * featureCov V φ *
          symPinv (featureCov V φ) (featureCov_hermitian V φ) =
        symPinv (featureCov V φ) (featureCov_hermitian V φ) ∧
      (featureCov V φ * symPinv (featureCov V φ) (featureCov_hermitian V φ)).transpose =
        featureCov V φ * symPinv (featureCov V φ) (featureCov_hermitian V φ) ∧
      (symPinv (featureCov V φ) (featureCov_hermitian V φ) * featureCov V φ).transpose =
        symPinv (featureCov V φ) (featureCov_hermitian V φ) * featureCov V φ) :=
  ⟨linear_gain V φ Z, symPinv_penrose (featureCov_hermitian V φ)⟩

/-- 19.29.17. Private description difference alone implies no positive task
gain: the exact gain is positive only when the partner's residualized features
correlate with what the recipient cannot recover (`b ≠ 0`); whenever the
target is already in the recipient's span, every partner feature family,
however different, has zero gain; and such a family exists with a nonzero
private residual feature. -/
@[clause "19.29" 17]
theorem result_19_29_17_L707 :
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : Type} [Fintype k] [DecidableEq k]
        (V : Submodule ℝ E) [V.HasOrthogonalProjection] (φ : k → E) (Z : E),
        (0 < linearGain V φ Z ↔ targetCov V φ Z ≠ 0) ∧
          (Z ∈ V → targetCov V φ Z = 0 ∧ linearGain V φ Z = 0)) ∧
      residFeature privateSpan privateFeature () ≠ 0 ∧
        linearGain privateSpan privateFeature privateTarget = 0 :=
  ⟨fun V _ φ Z ↦ ⟨(linear_gain V φ Z).2.2.2.2.2.1, fun hZ ↦ no_gain_of_recoverable V φ hZ⟩,
    privateFeature_ne, (no_gain_of_recoverable _ _ privateTarget_mem).2⟩

/-- 19.29.18, MT1.6. Conditional on both minds actually acquiring the same cut
`D` (their new private carvings are exactly `P ∨ D` and `Q ∨ D`), the new
common carving refines the cut's subdivision `B = (P ∧ Q) ∨ D` of the old meet
and exceeds it by exactly `∑_K (|K| - 1 - rank L_K)` extra shared indicator
dimensions, `L_K` the Laplacian of the induced private graph on `K ∈ B`, with
`0 ≤ E ≤ N - |B| ≤ N - |D|` and at most either new private count; for the
alternating pair carvings on `N ≥ 3` labels and the odd/even cut the old meet
has one block, the cut's baseline two, the new common carving `N`, total
increase `N - 1` and extra release exactly `N - 2`. These are dimensions, not
bits. -/
@[clause "19.29" 18]
theorem result_19_29_18_L707 :
    (∀ {X : Type} [Fintype X] (P Q D P' Q' B : Setoid X), P' = P ⊓ D → Q' = Q ⊓ D →
      B = commonCarving P Q ⊓ D →
      commonCarving P' Q' ≤ B ∧
        ((Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) =
          ∑ c : Quotient B, ((Fintype.card (classSet B c) : ℤ) - 1 -
            (SimpleGraph.lapMatrix ℝ (blockGraph P Q B c)).rank)) ∧
        0 ≤ (Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) ∧
        (Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) ≤
          Fintype.card X - Fintype.card (Quotient B) ∧
        (Fintype.card X : ℤ) - Fintype.card (Quotient B) ≤ Fintype.card X - Fintype.card (Quotient D) ∧
        Fintype.card (Quotient (commonCarving P' Q')) ≤
          min (Fintype.card (Quotient P')) (Fintype.card (Quotient Q'))) ∧
    ∀ N : ℕ, 3 ≤ N →
      Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N))) = 1 ∧
      Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N) ⊓ parityCut N)) = 2 ∧
      Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) = N ∧
      ((Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) : ℤ) -
          Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N) ⊓ parityCut N)) = N - 2) ∧
      ((Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) : ℤ) -
          Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N))) = N - 1) :=
  ⟨fun P Q D P' Q' B hP hQ hB ↦ shared_cut_excess P Q D P' Q' B hP hQ hB, sharp_excess⟩

/-- 19.29.19, MT1.7-MT1.8. For one declared square-integrable target on one
coupled experiment, each private kind's actual record and report and the
pair's report measurable in the record `𝒥` containing every record the scored
reports use: each individual risk is `I_𝒥 + G_ℓ + C_ℓ`, the pair's is
`I_𝒥 + D_pair`, and the pair beats both individual reports exactly when
`D_pair < min_ℓ(G_ℓ + C_ℓ)`. -/
@[clause "19.29" 19]
theorem result_19_29_19_L707 {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {mJ mA mB : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (hA : mA ≤ m₀)
    (hB : mB ≤ m₀) (hAJ : mA ≤ mJ) (hBJ : mB ≤ mJ) (Z estA estB estP : Ω →₂[μ] ℝ)
    (hestA : AEStronglyMeasurable[mA] estA μ) (hestB : AEStronglyMeasurable[mB] estB μ)
    (hestP : AEStronglyMeasurable[mJ] estP μ) :
    ‖Z - estA‖ ^ 2 = ‖Z - post hJ Z‖ ^ 2 + ‖post hJ Z - post hA Z‖ ^ 2 + ‖post hA Z - estA‖ ^ 2 ∧
      ‖Z - estB‖ ^ 2 = ‖Z - post hJ Z‖ ^ 2 + ‖post hJ Z - post hB Z‖ ^ 2 + ‖post hB Z - estB‖ ^ 2 ∧
      ‖Z - estP‖ ^ 2 = ‖Z - post hJ Z‖ ^ 2 + ‖post hJ Z - estP‖ ^ 2 ∧
      (‖Z - estP‖ ^ 2 < min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) ↔
        ‖post hJ Z - estP‖ ^ 2 < min (‖post hJ Z - post hA Z‖ ^ 2 + ‖post hA Z - estA‖ ^ 2)
          (‖post hJ Z - post hB Z‖ ^ 2 + ‖post hB Z - estB‖ ^ 2)) := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := mixed_pair hJ hA hB hAJ hBJ Z estA estB estP hestA hestB hestP
  exact ⟨h1, h2, h3, h4⟩

/-- 19.29.20, MT1.8. For the same target, records and reports: the prescribed
pair procedure falls below its better individual report exactly when
`D_pair > min_ℓ(G_ℓ + C_ℓ)`, ties exactly at equality; its charge splits into
lost record information, unavailable representation and actual execution for
its actual record inside `𝒥` and closed available span; and a pair whose span
preserves an executable copy of a member's report does no worse than that
member at its optimum. -/
@[clause "19.29" 20]
theorem result_19_29_20_L707 {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {mJ mA mB mP : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (hA : mA ≤ m₀)
    (hB : mB ≤ m₀) (hP : mP ≤ m₀) (hAJ : mA ≤ mJ) (hBJ : mB ≤ mJ) (hPJ : mP ≤ mJ)
    (Z estA estB estP : Ω →₂[μ] ℝ)
    (hestA : AEStronglyMeasurable[mA] estA μ) (hestB : AEStronglyMeasurable[mB] estB μ)
    (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection]
    (hV : V ≤ @lpMeas Ω ℝ ℝ _ _ _ mP m₀ 2 μ) (hestP : estP ∈ V) :
    (min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) < ‖Z - estP‖ ^ 2 ↔
        min (‖post hJ Z - post hA Z‖ ^ 2 + ‖post hA Z - estA‖ ^ 2)
          (‖post hJ Z - post hB Z‖ ^ 2 + ‖post hB Z - estB‖ ^ 2) < ‖post hJ Z - estP‖ ^ 2) ∧
      (‖Z - estP‖ ^ 2 = min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) ↔
        ‖post hJ Z - estP‖ ^ 2 = min (‖post hJ Z - post hA Z‖ ^ 2 + ‖post hA Z - estA‖ ^ 2)
          (‖post hJ Z - post hB Z‖ ^ 2 + ‖post hB Z - estB‖ ^ 2)) ∧
      ‖post hJ Z - estP‖ ^ 2 = ‖post hJ Z - post hP Z‖ ^ 2 +
        ‖post hP Z - V.starProjection Z‖ ^ 2 + ‖V.starProjection Z - estP‖ ^ 2 ∧
      ∀ est ∈ V, ‖Z - V.starProjection Z‖ ^ 2 ≤ ‖Z - est‖ ^ 2 := by
  have hPm : AEStronglyMeasurable[mJ] estP μ := by
    have := hV hestP
    rw [mem_lpMeas_iff_aestronglyMeasurable] at this
    exact this.mono hPJ
  obtain ⟨_, _, _, _, h5, h6⟩ := mixed_pair hJ hA hB hAJ hBJ Z estA estB estP hestA hestB hPm
  obtain ⟨h7, h8⟩ := pair_charge hJ hP hPJ Z estP V hV hestP
  exact ⟨h5, h6, h7, h8⟩

/-- 19.29.22, MT1.13. Under the private-bit-only complete-record restriction:
`P, Q` fresh fair bits and the kind's target-independent randomness `G`
mutually independent, and each copy's complete record generated within
`σ(P) ⊔ G` (respectively `σ(Q) ⊔ G`); then every square-integrable read of
`Z = PQ` measurable in the pooled record of any group of copies of either
private kind has squared error at least `1/8`, which `P/2` (resp. `Q/2`)
attains. -/
@[clause "19.29" 22]
theorem result_19_29_22_L707 {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Ω → ℝ} (hG : G ≤ mΩ)
    (hP : FairBit P μ) (hQ : FairBit Q μ)
    (hind : iIndep ![MeasurableSpace.comap P inferInstance, MeasurableSpace.comap Q inferInstance, G] μ) :
    (∀ (ι : Type) (F : ι → MeasurableSpace Ω),
      (∀ c, F c ≤ MeasurableSpace.comap P inferInstance ⊔ G) →
      ∀ R : Ω → ℝ, StronglyMeasurable[⨆ c, F c] R → MemLp R 2 μ →
        1 / 8 ≤ ∫ ω, (P ω * Q ω - R ω) ^ 2 ∂μ) ∧
    (∀ (ι : Type) (F : ι → MeasurableSpace Ω),
      (∀ c, F c ≤ MeasurableSpace.comap Q inferInstance ⊔ G) →
      ∀ R : Ω → ℝ, StronglyMeasurable[⨆ c, F c] R → MemLp R 2 μ →
        1 / 8 ≤ ∫ ω, (P ω * Q ω - R ω) ^ 2 ∂μ) ∧
    ∫ ω, (P ω * Q ω - P ω / 2) ^ 2 ∂μ = 1 / 8 ∧ ∫ ω, (P ω * Q ω - Q ω / 2) ^ 2 ∂μ = 1 / 8 := by
  obtain ⟨hPI, hQI⟩ := indep_private hG hP.measurable hQ.measurable hind
  refine ⟨fun ι F hF R hR hR2 ↦ private_floor hG hP hQ hPI (iSup_le hF) R hR hR2,
    fun ι F hF R hR hR2 ↦ ?_, private_optimum hP hQ.values, ?_⟩
  · have := private_floor hG hQ hP hQI (iSup_le hF) R hR hR2
    simpa only [mul_comm] using this
  · have := private_optimum (μ := μ) hQ hP.values
    simpa only [mul_comm] using this

section Orderings

theorem link_read_carvings : Setoid.ker linkReadA = Setoid.ker linkReadB ∧
    Setoid.ker linkReadA = ⊤ := by
  obtain ⟨ha, hb⟩ := link_reads
  have h1 : Setoid.ker linkReadA = ⊤ := by
    apply eq_top_iff.mpr; rw [Setoid.le_def]; intro a b _
    change linkReadA a = linkReadA b; rw [ha, ha]
  have h2 : Setoid.ker linkReadB = ⊤ := by
    apply eq_top_iff.mpr; rw [Setoid.le_def]; intro a b _
    change linkReadB a = linkReadB b; rw [hb, hb]
  exact ⟨h1.trans h2.symm, h1⟩

theorem aware_read_carvings : Setoid.ker awareReadA = Setoid.ker awareReadB ∧
    Setoid.ker awareReadB = ⊥ := by
  obtain ⟨hb, ha⟩ := aware_reads
  have hB : Setoid.ker awareReadB = ⊥ := by
    apply eq_bot_iff.mpr; rw [Setoid.le_def]; intro a b h
    rw [Setoid.bot_def]
    change awareReadB a = awareReadB b at h
    rw [hb, hb] at h
    cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))
  have hA : Setoid.ker awareReadA = ⊥ := by
    apply eq_bot_iff.mpr; rw [Setoid.le_def]; intro a b h
    rw [Setoid.bot_def]
    change awareReadA a = awareReadA b at h
    have e0 : awareReadA false = (1 : Fin 3).castSucc := vChoice_eq (actsA_nonneg false) 0 1 (by decide)
      (by norm_num [actsA]) (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsA] at *)
    have e1 : awareReadA true = (0 : Fin 3).castSucc := vChoice_eq (actsA_nonneg true) 0 0 (by decide)
      (by norm_num [actsA]) (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsA] at *)
    cases a <;> cases b <;> first | rfl | (rw [e0, e1] at h; exact absurd h (by decide))
  exact ⟨hA.trans hB.symm, hB⟩

/-- 19.29.7. More acquired links on the same carving do not imply a strictly
finer carving. On the admitted instance, mind `A` holds every link of `B`
(entrywise at least as large) and a further acquired route, at the same
activities on every case of the declared battery and under the same declared
carving; the carving each mind's actual V-choice read draws on the battery is
the same (one block), so `A`'s carving is not strictly finer, and neither is
the declared one. -/
@[clause "19.29" 7]
theorem result_19_29_7_L707 :
    InstanceAdmission ordMind ∧ (∀ i j, linksB i j ≤ linksA i j) ∧ routes linksB ⊂ routes linksA ∧
      (∀ i, mindActivity (ordState linkActs linksA) i = mindActivity (ordState linkActs linksB) i) ∧
      Setoid.ker linkReadA = Setoid.ker linkReadB ∧ ¬ (Setoid.ker linkReadA < Setoid.ker linkReadB) ∧
      ¬ (caseCarving < caseCarving) := by
  obtain ⟨h1, h2, h3⟩ := link_premise
  obtain ⟨hk, _⟩ := link_read_carvings
  exact ⟨ordMind_admitted, h1, h2, h3, hk, by rw [hk]; exact lt_irrefl _, lt_irrefl _⟩

/-- 19.29.8. More acquired links on the same carving do not imply better
prediction. With `A` holding every link of `B` and a further acquired route,
at the same activities and carving, both minds' actual V-choice reads are the
same on every case and their squared errors for the declared target are equal
(`1/2`), so `A` predicts no better; and by MT1.9 the extra link raises a
competitor's input and the common pool, strictly lowering the answer
content's normalized target in `A`. -/
@[clause "19.29" 8]
theorem result_19_29_8_L707 :
    InstanceAdmission ordMind ∧ (∀ i j, linksB i j ≤ linksA i j) ∧ routes linksB ⊂ routes linksA ∧
      (∀ i, mindActivity (ordState linkActs linksA) i = mindActivity (ordState linkActs linksB) i) ∧
      (∀ z, linkReadA z = linkReadB z) ∧ readError linkReadA = readError linkReadB ∧
      ¬ (readError linkReadA < readError linkReadB) ∧
      normalizedTarget ordMind.activity.σ ordMind.activity.g
          (assembledInputs ordMind.drift 0 0 (ordState linkActs linksA)) 0 <
        normalizedTarget ordMind.activity.σ ordMind.activity.g
          (assembledInputs ordMind.drift 0 0 (ordState linkActs linksB)) 0 := by
  obtain ⟨h1, h2, h3⟩ := link_premise
  obtain ⟨ha, hb⟩ := link_reads
  obtain ⟨ea, eb, _, _⟩ := link_errors
  refine ⟨ordMind_admitted, h1, h2, h3, fun z ↦ by rw [ha, hb], by rw [ea, eb], ?_, link_crowds⟩
  rw [ea, eb]; exact lt_irrefl _

/-- 19.29.9. More acquired links on the same carving do not imply an
implemented decoder. With `A` holding every link of `B` and a further acquired
route, at the same activities and carving, `A`'s actual V-choice read differs
from the declared target on a case: no implemented decoder (nor is `B`'s). -/
@[clause "19.29" 9]
theorem result_19_29_9_L707 :
    InstanceAdmission ordMind ∧ (∀ i j, linksB i j ≤ linksA i j) ∧ routes linksB ⊂ routes linksA ∧
      (∀ i, mindActivity (ordState linkActs linksA) i = mindActivity (ordState linkActs linksB) i) ∧
      ¬ Decoder linkReadA ∧ ¬ Decoder linkReadB := by
  obtain ⟨h1, h2, h3⟩ := link_premise
  obtain ⟨_, _, da, db⟩ := link_errors
  exact ⟨ordMind_admitted, h1, h2, h3, da, db⟩

/-- 19.29.10. More contents above awareness do not imply a strictly finer
carving. On the admitted instance, on every case of the declared battery
`A`'s aware set strictly contains `B`'s (aligned labels); the carving each
mind's actual V-choice read draws on the battery is the same (both tell the
cases apart), so `A`'s is not strictly finer, and neither is the declared
one. -/
@[clause "19.29" 10]
theorem result_19_29_10_L707 :
    InstanceAdmission ordMind ∧
      (∀ z, awareSet (ordState (actsB z) 0) ⊂ awareSet (ordState (actsA z) 0)) ∧
      Setoid.ker awareReadA = Setoid.ker awareReadB ∧ ¬ (Setoid.ker awareReadA < Setoid.ker awareReadB) ∧
      ¬ (caseCarving < caseCarving) := by
  obtain ⟨hk, _⟩ := aware_read_carvings
  exact ⟨ordMind_admitted, fun z ↦ (aware_sets z).2.2, hk, by rw [hk]; exact lt_irrefl _, lt_irrefl _⟩

/-- 19.29.11. More contents above awareness do not imply better prediction.
On every case `A`'s aware set strictly contains `B`'s, yet `A`'s actual
V-choice reads give the opposite acts: its squared error for the declared
target is `1`, against `B`'s `0`. -/
@[clause "19.29" 11]
theorem result_19_29_11_L707 :
    InstanceAdmission ordMind ∧
      (∀ z, awareSet (ordState (actsB z) 0) ⊂ awareSet (ordState (actsA z) 0)) ∧
      readError awareReadA = 1 ∧ readError awareReadB = 0 ∧ readError awareReadB < readError awareReadA := by
  obtain ⟨ea, eb, _, _⟩ := aware_errors
  exact ⟨ordMind_admitted, fun z ↦ (aware_sets z).2.2, ea, eb, by rw [ea, eb]; norm_num⟩

/-- 19.29.12. More contents above awareness do not imply an implemented
decoder. On every case `A`'s aware set strictly contains `B`'s, yet `A`'s
actual V-choice read misses the declared target on every case, while `B`'s
read is a decoder. -/
@[clause "19.29" 12]
theorem result_19_29_12_L707 :
    InstanceAdmission ordMind ∧
      (∀ z, awareSet (ordState (actsB z) 0) ⊂ awareSet (ordState (actsA z) 0)) ∧
      (∀ z, awareReadA z ≠ caseTarget z) ∧ ¬ Decoder awareReadA ∧ Decoder awareReadB := by
  obtain ⟨_, ha⟩ := aware_reads
  obtain ⟨_, _, da, db⟩ := aware_errors
  exact ⟨ordMind_admitted, fun z ↦ (aware_sets z).2.2, ha, da, db⟩

end Orderings

section PartEight
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- 19.29.24, part 8: MT1.20 and MT1.21 on the complete drift of an admitted
instance at a physical state. Each relation row's drift vanishes at positive
receiver activity exactly at the balanced entries
`C_j((1-β)e_i+βx_i)/((1-β)S+βx_i)`; at zero activity, with some positive
presence, exactly when the prediction meets the drive, and with every presence
zero always (the undivided degeneracies). The whole drift vanishes exactly
when activities sit at their targets, traces at activities, every relation
bracket and every value lesson vanish; at balanced traces the surprise is
`κ(u_B) - Π(τ)/τ`, and with some positive presence and a response whose only
zero is zero the value lessons vanish exactly when `Π(τ) = τκ(u_B)` element by
element. That condition does not fix each content's value: shifting value
between two contents in proportion to the other's presence keeps every value
in view and every activity, trace and relation. -/
@[clause "19.29" 24]
theorem result_19_29_24_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    (∀ i, (0 < mindActivity s i →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        ∀ j, mindRelation s i j = balancedEntry I.β (I.drive (u i) (q i) (mindValue s i))
          (mindActivity s i) (I.presence (mindTrace s j))
          (∑ l, I.presence (mindTrace s l) * mindActivity s l))) ∧
      (mindActivity s i = 0 → (∃ j, I.presence (mindTrace s j) ≠ 0) →
        ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
          ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
      (mindActivity s i = 0 → (∀ j, I.presence (mindTrace s j) = 0) →
        ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0)) ∧
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i =
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, fullRelationBracket I.drift u q s i j = 0) ∧
      (∀ i b a, fullValueLesson I.drift u s i b a = 0)) ∧
    ((∀ i l, mindTrace s i l = mindActivity s i) →
      (∀ a b, assembledResidual I.drift u s a b =
        I.drift.reward u b - (∑ j, I.presence (mindTrace s j) * mindValue s j b a) / I.τ a) ∧
      ((∀ z, I.response z = 0 → z = 0) → (∃ i, I.presence (mindTrace s i) ≠ 0) →
        ((∀ i b a, fullValueLesson I.drift u s i b a = 0) ↔
          ∀ a b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a = I.τ a * I.drift.reward u b))) ∧
    (∀ i i', i ≠ i' → I.presence (mindTrace s i') ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      (∀ b a, ∑ j, I.presence (mindTrace s j) *
          mindValue (valueShift s (fun j ↦ I.presence (mindTrace s j)) i i' t) j b a =
        ∑ j, I.presence (mindTrace s j) * mindValue s j b a) ∧
      (∀ k, mindActivity (valueShift s (fun j ↦ I.presence (mindTrace s j)) i i' t) k = mindActivity s k) ∧
      (∀ k l, mindTrace (valueShift s (fun j ↦ I.presence (mindTrace s j)) i i' t) k l = mindTrace s k l) ∧
      (∀ k l, mindRelation (valueShift s (fun j ↦ I.presence (mindTrace s j)) i i' t) k l =
        mindRelation s k l) ∧
      ∀ b a, mindValue (valueShift s (fun j ↦ I.presence (mindTrace s j)) i i' t) i b a ≠
        mindValue s i b a) := by
  refine ⟨fun i ↦ drift_row_balance I hI u q s hs i,
    full_point_balance I.drift u q s hI.rate_positive hI.learning_positive (gain_pos I hI u s),
    fun hr ↦ ⟨fun a b ↦ residual_at_balance I.drift u s hr a b,
      fun hk hpos ↦ value_balance I hI u s hr hk hpos⟩,
    fun i i' hii hc t ht ↦ ⟨fun b a ↦ valueShift_view s _ hii t b a,
      (valueShift_other s _ i i' t).1, (valueShift_other s _ i i' t).2.1,
      (valueShift_other s _ i i' t).2.2, fun b a ↦ valueShift_ne s _ hc ht b a⟩⟩

omit [Fintype T] [Fintype J] in
/-- 19.29.27, MT1.22's relation part. At a matched complete state
(`x, r, W, v` fixed), a change of input or attention changes each relation
drift by exactly the gain change times the old complete bracket plus the new
gain times `(1-β) C_j Δe_i`. -/
@[clause "19.29" 27]
theorem result_19_29_27_L707 (I : EquationInstance N n T Λ J) (u₀ q₀ u₁ q₁ : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift I.drift u₁ q₁ s (.inl (i, j)) - assembledDrift I.drift u₀ q₀ s (.inl (i, j)) =
      (I.drift.gain (fun a b ↦ |assembledResidual I.drift u₁ s a b|) -
          I.drift.gain (fun a b ↦ |assembledResidual I.drift u₀ s a b|)) *
          fullRelationBracket I.drift u₀ q₀ s i j +
        I.drift.gain (fun a b ↦ |assembledResidual I.drift u₁ s a b|) *
          ((1 - I.β) * I.presence (mindTrace s j) *
            (I.drive (u₁ i) (q₁ i) (mindValue s i) - I.drive (u₀ i) (q₀ i) (mindValue s i))) :=
  relation_increment I.drift u₀ q₀ u₁ q₁ s i j

/-- 19.29.28, MT1.22's value part. At a matched complete state the value
surprise moves by exactly the delivery change `Δκ`, and the value drift
changes by `η_b C_i[k_b(δ⁰+Δκ) - k_b(δ⁰)]`; a coordinatewise larger delivery
gives a nonnegative change when `k_b` is nondecreasing in every changed
argument and a nonpositive one when it is nonincreasing in every changed
argument; mixed directions need the displayed difference. -/
@[clause "19.29" 28]
theorem result_19_29_28_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u₀ q₀ u₁ q₁ : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i : Fin N) (b : Fin n) (a : T) :
    assembledResidual I.drift u₁ s a = assembledResidual I.drift u₀ s a +
        (I.drift.reward u₁ - I.drift.reward u₀) ∧
    (assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.η b *
        (I.response (assembledResidual I.drift u₀ s a + (I.drift.reward u₁ - I.drift.reward u₀)) b -
          I.response (assembledResidual I.drift u₀ s a) b) ∧
    ((∀ j, 0 ≤ I.drift.reward u₁ j - I.drift.reward u₀ j) →
      (∀ j, I.drift.reward u₁ j ≠ I.drift.reward u₀ j →
        ∀ v, Monotone (fun r ↦ I.response (Function.update v j r) b)) →
      0 ≤ assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a))))) ∧
    ((∀ j, 0 ≤ I.drift.reward u₁ j - I.drift.reward u₀ j) →
      (∀ j, I.drift.reward u₁ j ≠ I.drift.reward u₀ j →
        ∀ v, Antitone (fun r ↦ I.response (Function.update v j r) b)) →
      assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a)))) ≤ 0)) :=
  ⟨residual_increment I.drift u₀ u₁ s a, value_increment I hI u₀ q₀ u₁ q₁ s hs i b a⟩

/-- 19.29.29. Larger coordinatewise absolute surprise weakly increases the
positive gain and magnifies the current signed complete relation bracket: at
an equal complete bracket, a positive bracket's write weakly grows, a negative
one's weakly falls, and the write's magnitude weakly grows. -/
@[clause "19.29" 29]
theorem result_19_29_29_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q u' q' : Fin N → ℝ) (s s' : MindState (Fin N) n T Λ) (i j : Fin N)
    (hF : fullRelationBracket I.drift u' q' s' i j = fullRelationBracket I.drift u q s i j)
    (hδ : ∀ a b, |assembledResidual I.drift u s a b| ≤ |assembledResidual I.drift u' s' a b|) :
    0 < I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) ∧
      I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) ≤
        I.drift.gain (fun a b ↦ |assembledResidual I.drift u' s' a b|) ∧
      (0 ≤ fullRelationBracket I.drift u q s i j →
        assembledDrift I.drift u q s (.inl (i, j)) ≤ assembledDrift I.drift u' q' s' (.inl (i, j))) ∧
      (fullRelationBracket I.drift u q s i j ≤ 0 →
        assembledDrift I.drift u' q' s' (.inl (i, j)) ≤ assembledDrift I.drift u q s (.inl (i, j))) ∧
      |assembledDrift I.drift u q s (.inl (i, j))| ≤ |assembledDrift I.drift u' q' s' (.inl (i, j))| :=
  gain_magnifies I hI u q u' q' s s' i j hF hδ

/-- 19.29.30. Changing the value-learning rates to `η'` (positive) scales each
element's current signed III write by `η'_b/η_b`: its sign is kept, its
magnitude grows when the rate grows, and every activity, relation and trace
drift is unchanged. Not a performance claim. -/
@[clause "19.29" 30]
theorem result_19_29_30_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (η' : Fin n → ℝ) (hη' : ∀ b, 0 < η' b) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (∀ i b a, assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s
        (.inr (.inr (.inl (i, b, a)))) =
      η' b / I.η b * assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))) ∧
    (∀ i b a, (0 < assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s
        (.inr (.inr (.inl (i, b, a)))) ↔ 0 < assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))) ∧
      (assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s
        (.inr (.inr (.inl (i, b, a)))) < 0 ↔ assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) < 0) ∧
      (I.η b ≤ η' b → |assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))| ≤
        |assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s
          (.inr (.inr (.inl (i, b, a))))|)) ∧
    (∀ c, (∀ i b a, c ≠ .inr (.inr (.inl (i, b, a)))) →
      assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s c =
        assembledDrift I.drift u q s c) := by
  have hsc := learning_rate_scales I.drift u q s η' hI.learning_positive
  have h1 : ∀ i b a, assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s
      (.inr (.inr (.inl (i, b, a)))) = η' b / I.η b * assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) :=
    hsc.1
  refine ⟨h1, fun i b a ↦ ?_, fun c hc ↦ ?_⟩
  · have hr : 0 < η' b / I.η b := div_pos (hη' b) (hI.learning_positive b)
    rw [h1]
    refine ⟨⟨fun h ↦ pos_of_mul_pos_right h hr.le, fun h ↦ mul_pos hr h⟩,
      ⟨fun h ↦ neg_of_mul_neg_right h hr.le, fun h ↦ mul_neg_of_pos_of_neg hr h⟩, fun hle ↦ ?_⟩
    rw [abs_mul, abs_of_pos hr]
    have : 1 ≤ η' b / I.η b := by rw [le_div_iff₀ (hI.learning_positive b)]; linarith
    nlinarith [abs_nonneg (assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))))]
  · rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
    · exact hsc.2.1 i j
    · exact hsc.2.2.1 i
    · exact absurd rfl (hc i b a)
    · exact hsc.2.2.2 i l

/-- Positive physical sums used at a row balance. -/
theorem sum_split_nonneg (c x : Fin N → ℝ) (hc : ∀ l, 0 ≤ c l) (hx : ∀ l, 0 ≤ x l) (k : Fin N) :
    0 ≤ (∑ l, c l * x l) - c k * x k := by
  rw [← Finset.add_sum_erase _ _ (mem_univ k), add_sub_cancel_left]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hc l) (hx l)

/-- 19.29.31. At a positive row balance (receiver activity positive, every
relation drift of the row zero) each entry is MT1.20's balanced entry, and with
the other arguments fixed additional own drive strictly raises every balanced
entry with positive presence, at rate `C_j(1-β)/((1-β)S+βx_i)`. -/
@[clause "19.29" 31]
theorem result_19_29_31_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N)
    (hx : 0 < mindActivity s i) (hbal : ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) :
    (∀ j, mindRelation s i j = balancedEntry I.β (I.drive (u i) (q i) (mindValue s i))
      (mindActivity s i) (I.presence (mindTrace s j)) (∑ l, I.presence (mindTrace s l) * mindActivity s l)) ∧
    ∀ j, 0 < I.presence (mindTrace s j) →
      StrictMono (fun e ↦ balancedEntry I.β e (mindActivity s i) (I.presence (mindTrace s j))
        (∑ l, I.presence (mindTrace s l) * mindActivity s l)) ∧
      ∀ e, HasDerivAt (fun e ↦ balancedEntry I.β e (mindActivity s i) (I.presence (mindTrace s j))
        (∑ l, I.presence (mindTrace s l) * mindActivity s l))
        (I.presence (mindTrace s j) * (1 - I.β) /
          ((1 - I.β) * (∑ l, I.presence (mindTrace s l) * mindActivity s l) + I.β * mindActivity s i)) e := by
  have hS : 0 ≤ ∑ l, I.presence (mindTrace s l) * mindActivity s l :=
    sum_nonneg fun l _ ↦ mul_nonneg (hI.presence_nonnegative _ fun l' ↦ hs.2 l l') (hs.1 l)
  have hD : 0 < (1 - I.β) * (∑ l, I.presence (mindTrace s l) * mindActivity s l) + I.β * mindActivity s i := by
    have := mul_nonneg (sub_nonneg.mpr hI.binding_lt_one.le) hS
    have := mul_pos hI.binding_positive hx
    linarith
  exact ⟨((drift_row_balance I hI u q s hs i).1 hx).mp hbal,
    fun j hc ↦ balanced_own_drive hI.binding_lt_one hc hD⟩

/-- Row `i`'s balanced entry `j` as a function of one presence `C_k`, every
other argument fixed (`S₀` the rest of `S`): own when `j = k`, other else. -/
def rowAsPresence {N : ℕ} (β e xi S₀ xk : ℝ) (C : Fin N → ℝ) (j k : Fin N) : ℝ → ℝ :=
  presenceEntry β e xi S₀ xk (C j) (decide (j = k))

/-- 19.29.32. At that same positive row balance, with physical input and
binary attention (so the numerator factor `(1-β)e_i+βx_i` is positive), each
entry `W_ik` is the value at `C_k` of the balanced entry as a function of the
presence `C_k` with every other argument fixed, and that function is strictly
increasing on `[0, ∞)`: increasing one presence raises its own entry. -/
@[clause "19.29" 32]
theorem result_19_29_32_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N)
    (hu : 0 ≤ u i) (hq : q i ∈ ({0, 1} : Set ℝ))
    (hx : 0 < mindActivity s i) (hbal : ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) :
    0 < (1 - I.β) * I.drive (u i) (q i) (mindValue s i) + I.β * mindActivity s i ∧
    ∀ k, mindRelation s i k = rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) k k (I.presence (mindTrace s k)) ∧
      StrictMonoOn (rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) k k) (Set.Ici 0) := by
  have hC : ∀ l, 0 ≤ I.presence (mindTrace s l) := fun l ↦ hI.presence_nonnegative _ fun l' ↦ hs.2 l l'
  have he : 0 ≤ I.drive (u i) (q i) (mindValue s i) := hI.drive_nonnegative (u i) hu (q i) hq _
  have hN : 0 < (1 - I.β) * I.drive (u i) (q i) (mindValue s i) + I.β * mindActivity s i := by
    have := mul_nonneg (sub_nonneg.mpr hI.binding_lt_one.le) he
    have := mul_pos hI.binding_positive hx
    linarith
  have hrow := ((drift_row_balance I hI u q s hs i).1 hx).mp hbal
  have hown : ∀ k, rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
      ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
      (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) k k =
      presenceEntry I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (I.presence (mindTrace s k)) true := fun k ↦ by
    simp only [rowAsPresence, decide_true]
  refine ⟨hN, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [hown k, hrow k, balancedEntry, presenceEntry]
    simp only [ite_true, sub_add_cancel]
  · rw [hown k]
    exact balanced_own_presence hI.binding_lt_one hI.binding_positive hx
      (sum_split_nonneg _ _ hC hs.1 k) (hs.1 k) hN _

/-- 19.29.33. At that same positive row balance, with physical input and
binary attention, for `j ≠ k` with positive presence `C_j` and positive
activity `x_k`, the entry `W_ij` is the value at `C_k` of the balanced entry
as a function of `C_k` with every other argument fixed, and that function is
strictly decreasing on `[0, ∞)`: increasing one presence lowers the other
balanced entries. -/
@[clause "19.29" 33]
theorem result_19_29_33_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N)
    (hu : 0 ≤ u i) (hq : q i ∈ ({0, 1} : Set ℝ))
    (hx : 0 < mindActivity s i) (hbal : ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) :
    ∀ j k, j ≠ k → 0 < I.presence (mindTrace s j) → 0 < mindActivity s k →
      mindRelation s i j = rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) j k (I.presence (mindTrace s k)) ∧
      StrictAntiOn (rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) j k) (Set.Ici 0) := by
  intro j k hjk hcj hxk
  have hoth : rowAsPresence I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
      ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
      (mindActivity s k) (fun l ↦ I.presence (mindTrace s l)) j k =
      presenceEntry I.β (I.drive (u i) (q i) (mindValue s i)) (mindActivity s i)
        ((∑ l, I.presence (mindTrace s l) * mindActivity s l) - I.presence (mindTrace s k) * mindActivity s k)
        (mindActivity s k) (I.presence (mindTrace s j)) false := by
    simp only [rowAsPresence, decide_eq_false hjk]
  have hC : ∀ l, 0 ≤ I.presence (mindTrace s l) := fun l ↦ hI.presence_nonnegative _ fun l' ↦ hs.2 l l'
  have hN := (result_19_29_32_L707 I hI u q s hs i hu hq hx hbal).1
  have hrow := ((drift_row_balance I hI u q s hs i).1 hx).mp hbal
  refine ⟨?_, ?_⟩
  · rw [hoth, hrow j, balancedEntry, presenceEntry]
    simp only [Bool.false_eq_true, ite_false, sub_add_cancel]
  · rw [hoth]
    exact balanced_other_presence hI.binding_lt_one hI.binding_positive hx
      (sum_split_nonneg _ _ hC hs.1 k) hxk hN hcj

/-- The pool after a focus increase grows by exactly the selected input's
change. -/
theorem pool_focus (σ : ℝ) (J₀ J₁ : Fin N → ℝ) (i : Fin N) (h : ∀ j, j ≠ i → J₁ j = J₀ j) :
    pool σ J₁ = pool σ J₀ + (J₁ i - J₀ i) := by
  simp only [pool]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ J₀ (mem_univ i),
    Finset.sum_congr rfl fun j hj ↦ h j (Finset.ne_of_mem_erase hj)]
  ring

theorem selected_below_pool (σ : ℝ) (hσ : 0 < σ) (J₀ : Fin N → ℝ) (hJ : ∀ j, 0 ≤ J₀ j) (i : Fin N) :
    J₀ i < pool σ J₀ := by
  have := Finset.single_le_sum (fun j _ ↦ hJ j) (mem_univ i)
  simp only [pool]; linarith

/-- 19.29.34. An immediate focus increase on content `i` (attention flag from
`0` to `1`, physical input) at a matched complete state changes only `i`'s
transformed input, by `Δ ≥ 0`, positive exactly on the active branch (the
attended raw input is positive); its own normalized share then rises, strictly
exactly on that branch, and its clipped target weakly rises, strictly when the
new share exceeds `g`. -/
@[clause "19.29" 34]
theorem result_19_29_34_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (hu : 0 ≤ u i) (hq : q i = 0) :
    (∀ j, j ≠ i → assembledInputs I.drift u (Function.update q i 1) s j = assembledInputs I.drift u q s j) ∧
    (0 < assembledInputs I.drift u (Function.update q i 1) s i - assembledInputs I.drift u q s i ↔
      0 < rawInput (fun j ↦ I.drive (u j) (Function.update q i 1 j) (mindValue s j))
        (fun j ↦ I.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i) ∧
    (assembledInputs I.drift u q s i / pool I.activity.σ (assembledInputs I.drift u q s) ≤
        assembledInputs I.drift u (Function.update q i 1) s i /
          pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) ∧
      (assembledInputs I.drift u q s i / pool I.activity.σ (assembledInputs I.drift u q s) <
          assembledInputs I.drift u (Function.update q i 1) s i /
            pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) ↔
        0 < assembledInputs I.drift u (Function.update q i 1) s i - assembledInputs I.drift u q s i)) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i ≤
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u (Function.update q i 1) s) i ∧
    (0 < assembledInputs I.drift u (Function.update q i 1) s i - assembledInputs I.drift u q s i →
      I.activity.g < assembledInputs I.drift u (Function.update q i 1) s i /
        pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) →
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i <
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u (Function.update q i 1) s) i) := by
  obtain ⟨hother, hle, hiff⟩ := focus_inputs I hI u q s i hu hq
  set J₀ := assembledInputs I.drift u q s
  set J₁ := assembledInputs I.drift u (Function.update q i 1) s
  have hJ : ∀ j, 0 ≤ J₀ j := fun j ↦ I.transform.nonneg _
  have hpool := pool_focus I.activity.σ J₀ J₁ i hother
  have hbelow := selected_below_pool I.activity.σ I.activity.σ_pos J₀ hJ i
  have hJ1 : J₁ i = J₀ i + (J₁ i - J₀ i) := by ring
  obtain ⟨⟨h1, h2⟩, h3, h4, _⟩ := focus_shares (zi := J₀ i) (zj := 0) (P := pool I.activity.σ J₀)
    (Δ := J₁ i - J₀ i) (g := I.activity.g) (hJ i) le_rfl hbelow (by linarith)
  rw [← hJ1, ← hpool] at h1 h2 h3 h4
  refine ⟨hother, ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by linarith [hiff.mpr h]⟩, ⟨h1, h2⟩, ?_, h4⟩
  simpa only [normalizedTarget] using h3

/-- 19.29.35. Under that same focus increase, every unchanged competitor's
normalized share weakly falls, strictly when it is positive and the selected
input rose; its clipped target weakly falls, strictly when its old share
exceeded `g`; and when its old share was at most `g`, clipping keeps its
target at zero, erasing the strict effect. -/
@[clause "19.29" 35]
theorem result_19_29_35_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (hu : 0 ≤ u i) (hq : q i = 0) :
    ∀ j, j ≠ i →
      assembledInputs I.drift u (Function.update q i 1) s j = assembledInputs I.drift u q s j ∧
      assembledInputs I.drift u q s j /
          pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) ≤
        assembledInputs I.drift u q s j / pool I.activity.σ (assembledInputs I.drift u q s) ∧
      (0 < assembledInputs I.drift u q s j →
        0 < assembledInputs I.drift u (Function.update q i 1) s i - assembledInputs I.drift u q s i →
        assembledInputs I.drift u q s j /
            pool I.activity.σ (assembledInputs I.drift u (Function.update q i 1) s) <
          assembledInputs I.drift u q s j / pool I.activity.σ (assembledInputs I.drift u q s)) ∧
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u (Function.update q i 1) s) j ≤
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j ∧
      (0 < assembledInputs I.drift u q s j →
        0 < assembledInputs I.drift u (Function.update q i 1) s i - assembledInputs I.drift u q s i →
        I.activity.g < assembledInputs I.drift u q s j / pool I.activity.σ (assembledInputs I.drift u q s) →
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u (Function.update q i 1) s) j <
          normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j) ∧
      (assembledInputs I.drift u q s j / pool I.activity.σ (assembledInputs I.drift u q s) ≤ I.activity.g →
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u (Function.update q i 1) s) j =
          normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j) := by
  intro j hj
  obtain ⟨hother, hle, _⟩ := focus_inputs I hI u q s i hu hq
  set J₀ := assembledInputs I.drift u q s
  set J₁ := assembledInputs I.drift u (Function.update q i 1) s
  have hJ : ∀ j, 0 ≤ J₀ j := fun j ↦ I.transform.nonneg _
  have hpool := pool_focus I.activity.σ J₀ J₁ i hother
  have hbelow := selected_below_pool I.activity.σ I.activity.σ_pos J₀ hJ i
  obtain ⟨_, _, _, ⟨c1, c2⟩, c3, c4, c5⟩ := focus_shares (zi := J₀ i) (zj := J₀ j)
    (P := pool I.activity.σ J₀) (Δ := J₁ i - J₀ i) (g := I.activity.g) (hJ i) (hJ j) hbelow
    (by linarith)
  rw [← hpool] at c1 c2 c3 c4 c5
  refine ⟨hother j hj, c1, c2, ?_, ?_, ?_⟩
  · simpa only [normalizedTarget, hother j hj] using c3
  · intro h1 h2 h3
    simpa only [normalizedTarget, hother j hj] using c4 h1 h2 h3
  · intro h
    simpa only [normalizedTarget, hother j hj] using c5 h

/-- 19.29.36. With the other arguments fixed, value magnitude weakly raises
the direct drive under `D`'s declared response: for physical input and either
attention value, coordinatewise larger value magnitudes give a drive at least
as large, so a content's drive term in its raw input does not fall. -/
@[clause "19.29" 36]
theorem result_19_29_36_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I) :
    (∀ u : ℝ, 0 ≤ u → ∀ q ∈ ({0, 1} : Set ℝ), ∀ v w : Fin n → T → ℝ,
      (∀ b t, |v b t| ≤ |w b t|) → I.drive u q v ≤ I.drive u q w) ∧
    ∀ (u q : Fin N → ℝ) (s s' : MindState (Fin N) n T Λ) (i : Fin N), 0 ≤ u i → q i ∈ ({0, 1} : Set ℝ) →
      (∀ b t, |mindValue s i b t| ≤ |mindValue s' i b t|) →
      I.drive (u i) (q i) (mindValue s i) ≤ I.drive (u i) (q i) (mindValue s' i) :=
  ⟨fun u hu q hq v w h ↦ hI.drive_magnitude_monotone u hu q hq v w h,
    fun u q _ _ i hu hq h ↦ hI.drive_magnitude_monotone (u i) hu (q i) hq _ _ h⟩

/-- 19.29.37, MT1.11-MT1.12. On a segment with a held target band
`[T⁻, T⁺]` and entering activity in `[x⁻, x⁺]`, Equation I's zero-innovation
reference stays within the exponential envelopes; a longer message latency
`d₂ > d₁` leaves strictly less response time `H - d` before a deadline `H`
and, at fixed entering state and target, a weakly lower certified endpoint
(strictly lower when the entering bound is below the target); the held-target
crossing time is `ν⁻¹ log((T-x)/(T-b))`, and a deadline met at the longer
latency is met at the shorter. -/
@[clause "19.29" 37]
theorem result_19_29_37_L707 :
    (∀ (ν Tlo Thi xlo xhi h : ℝ), 0 < ν → 0 ≤ h → ∀ x T : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 h, HasDerivAt x (ν * (T t - x t)) t) →
      (∀ t ∈ Set.Icc 0 h, Tlo ≤ T t ∧ T t ≤ Thi) → xlo ≤ x 0 ∧ x 0 ≤ xhi →
      Tlo + (xlo - Tlo) * Real.exp (-ν * h) ≤ x h ∧ x h ≤ Thi + (xhi - Thi) * Real.exp (-ν * h)) ∧
    (∀ (ν Tlo xlo H d₁ d₂ : ℝ), 0 < ν → d₁ < d₂ →
      H - d₂ < H - d₁ ∧
      (xlo ≤ Tlo → lowerEnvelope ν Tlo xlo H d₂ ≤ lowerEnvelope ν Tlo xlo H d₁) ∧
      (xlo < Tlo → lowerEnvelope ν Tlo xlo H d₂ < lowerEnvelope ν Tlo xlo H d₁)) ∧
    ∀ (ν T x b : ℝ), 0 < ν → x < b → b < T →
      0 < ν⁻¹ * Real.log ((T - x) / (T - b)) ∧
      T + (x - T) * Real.exp (-ν * (ν⁻¹ * Real.log ((T - x) / (T - b)))) = b ∧
      ∀ d₁ d₂ deadline : ℝ, d₁ ≤ d₂ → d₂ + ν⁻¹ * Real.log ((T - x) / (T - b)) < deadline →
        d₁ + ν⁻¹ * Real.log ((T - x) / (T - b)) < deadline :=
  ⟨fun _ _ _ _ _ _ hν hh x T hx hT hx0 ↦ held_envelope hν hh x T hx hT hx0,
    fun _ _ _ _ _ _ hν hd ↦ latency_envelope hν hd,
    fun _ _ _ _ hν hxb hbT ↦ held_crossing hν hxb hbT⟩

/-- 19.29.39. A signed value component changes focus or action qualification
according to the chosen readout's declared monotonic direction: for each value
coordinate, either raising it keeps every qualified action read
(`O ≥` the action bar) qualified at every activity and other values, or
lowering it does; likewise for the attention read against the attention bar.
The direction is the instance's declared one, not a universal sign. -/
@[clause "19.29" 39]
theorem result_19_29_39_L707 (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I) :
    (∀ b t, (∀ (x : NNReal) (v : Fin n → T → ℝ) (r r' : ℝ), r ≤ r' →
        I.reads.actionBar ≤ I.reads.output ⟨(x, Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩ →
        I.reads.actionBar ≤ I.reads.output ⟨(x, Function.update v b (Function.update (v b) t r')), x.coe_nonneg⟩) ∨
      (∀ (x : NNReal) (v : Fin n → T → ℝ) (r r' : ℝ), r' ≤ r →
        I.reads.actionBar ≤ I.reads.output ⟨(x, Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩ →
        I.reads.actionBar ≤ I.reads.output ⟨(x, Function.update v b (Function.update (v b) t r')), x.coe_nonneg⟩)) ∧
    (∀ b t, (∀ (x : NNReal) (v : Fin n → T → ℝ) (r r' : ℝ), r ≤ r' →
        I.reads.attentionBar ≤ I.reads.attention ⟨(x, Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩ →
        I.reads.attentionBar ≤ I.reads.attention ⟨(x, Function.update v b (Function.update (v b) t r')), x.coe_nonneg⟩) ∨
      (∀ (x : NNReal) (v : Fin n → T → ℝ) (r r' : ℝ), r' ≤ r →
        I.reads.attentionBar ≤ I.reads.attention ⟨(x, Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩ →
        I.reads.attentionBar ≤ I.reads.attention ⟨(x, Function.update v b (Function.update (v b) t r')), x.coe_nonneg⟩)) := by
  refine ⟨fun b t ↦ ?_, fun b t ↦ ?_⟩
  · rcases hI.output_value_monotone b t with h | h
    · exact Or.inl fun x v r r' hr hq ↦ hq.trans (h x v hr)
    · exact Or.inr fun x v r r' hr hq ↦ hq.trans (h x v hr)
  · rcases hI.attention_value_monotone b t with h | h
    · exact Or.inl fun x v r r' hr hq ↦ hq.trans (h x v hr)
    · exact Or.inr fun x v r r' hr hq ↦ hq.trans (h x v hr)

end PartEight

section Stationary
open GroupsWorld ItoFiltration A617Market
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.29.26. In an existing stationary noisy regime of the complete coupled
experiment (any finite group, here the pair) at horizon `H > 0`, in its
physical range, with the stated occupation moments: the time-averaged full II
products, every III kind and horizon, D4 and activity balances hold with each
original innovation's expectation retained; when the original activity,
relation and value innovations have zero mean at that horizon (their true
martingale property), the full II and III expected writes vanish, mean traces
equal mean activities, and the activity balance includes the reflecting
regulator's nonnegative rate. The regime's existence is not a conclusion. -/
@[clause "19.29" 26]
theorem result_19_29_26_L707
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (hH : 0 < H) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E (fun _ ↦ H) a c)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H) (activityTarget E a i)) :
    CompleteBalances E (fun _ ↦ H) ∧
      ((∀ a c, (∫ ω, CountableScopeRepair.CompleteProjection.coordinateInnovation E a c H ω ∂μ) = 0) →
        A666Repairs.CenteredBalances E H) :=
  ⟨complete_balances E (fun _ ↦ H) hphysical h hx hr hT,
    fun hz ↦ A666Repairs.centered_balances E H hH hphysical h hz hx hr hT⟩

end Stationary

end
end MindFormal.A705SharedDescriptions
