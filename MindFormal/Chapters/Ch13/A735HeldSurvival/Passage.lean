import MindFormal.Tools.A735HeldSurvival.HeldRace
import MindFormal.Chapters.Ch13.HeldRace
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.A699Shared
open scoped NNReal ENNReal

/-- 16.12.8, (RT1.6): the independent held reflected comparison has the displayed explicit passage
probabilities. On every filtered probability space carrying finitely many independent original
Brownian sources, each offered option `i` is held at its target `T i` with rate `ν`, its own
constant amplitude `ς i > 0` and its own source, starts at rest, is reflected at zero only and is
absorbed at its requirement `b i > 0` (`raceHit` its first closed hit, `⊤` no arrival; `raceTime`
the real time). With `a = ς²/2`, `𝒰_χ = passageU ν T ς χ` is the printed power series with
`γ₀ = 1, γ₁ = 0` and the printed three-term recursion; it is entire, solves
`(ς²/2)𝒰'' + ν(T - x)𝒰' = χ𝒰` with `𝒰(0) = 1` and reflecting derivative `𝒰'(0) = 0`. Every hit is
almost surely finite, `E[e^{-χτᵢ}] = 1/𝒰_χ(bᵢ)` with `𝒰_χ(bᵢ) ≥ 1` for every `χ > 0`.
`heldS ν T ς b` and `heldF ν T ς b` are fixed functions (computed once on Wiener's canonical ground);
on this ground `Sᵢ(t) = P(τᵢ > t)` equals `heldS`, whose Laplace transform is `(1 - 1/𝒰_χ(bᵢ))/χ`
for every `χ > 0`, i.e. it is the printed inverse Laplace transform; `fᵢ = heldF` is its density:
`Sᵢ(t) = 1 - ∫₀ᵗ fᵢ` for `t ≥ 0` and `Sᵢ' = -fᵢ` almost everywhere on `(0, ∞)`. Then
`G_i = P(i first by H) = ∫₀ᴴ fᵢ ∏_{j≠i} Sⱼ dt` for every priority convention among rivals (ties
are null), `G_⊥ = P(no arrival by H) = ∏ⱼ Sⱼ(H)`, and `∑ᵢ Gᵢ + G_⊥ = 1`. The no-act mass is retained.
The statement holds for every rate `ν ≥ 0` and every real target. Steps: none. -/
@[clause "16.12" 8]
theorem result_16_12_8_L735 {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : ι → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    (T : ι → ℝ) {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) :
    (∀ i χ x, ς i ^ 2 / 2 * deriv (deriv (passageU ν (T i) (ς i) χ)) x +
        ν * (T i - x) * deriv (passageU ν (T i) (ς i) χ) x = χ * passageU ν (T i) (ς i) χ x) ∧
    (∀ i χ, passageU ν (T i) (ς i) χ 0 = 1 ∧ deriv (passageU ν (T i) (ς i) χ) 0 = 0) ∧
    (∀ i, μ {ω | raceHit hB ν T ς b i ω = ⊤} = 0) ∧
    (∀ i χ, 0 < χ → 1 ≤ passageU ν (T i) (ς i) χ (b i) ∧
      ∫ ω, Real.exp (-χ * raceTime hB ν T ς b i ω) ∂μ = 1 / passageU ν (T i) (ς i) χ (b i)) ∧
    (∀ i t, μ.real {ω | t < raceTime hB ν T ς b i ω} = heldS ν (T i) (ς i) (b i) t) ∧
    (∀ i χ, 0 < χ → ∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * heldS ν (T i) (ς i) (b i) t =
      (1 - 1 / passageU ν (T i) (ς i) χ (b i)) / χ) ∧
    (∀ i t, 0 ≤ t → heldS ν (T i) (ς i) (b i) t = 1 - ∫ s in (0 : ℝ)..t, heldF ν (T i) (ς i) (b i) s) ∧
    (∀ i, ∀ᵐ t, 0 < t → HasDerivAt (heldS ν (T i) (ς i) (b i)) (-heldF ν (T i) (ς i) (b i) t) t) ∧
    (∀ i (H : ℝ≥0) (strict : ι → Bool), μ.real (raceFirst (raceHit hB ν T ς b) i H strict) =
      ∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i) t *
        ∏ j ∈ Finset.univ.erase i, heldS ν (T j) (ς j) (b j) t) ∧
    (∀ H : ℝ≥0, μ.real (raceNone (raceHit hB ν T ς b) H) = ∏ j, heldS ν (T j) (ς j) (b j) H) ∧
    (∀ H : ℝ≥0, (∑ i, μ.real (raceFirst (raceHit hB ν T ς b) i H fun _ ↦ true)) +
      μ.real (raceNone (raceHit hB ν T ς b) H) = 1) := by
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  have hcanon (i : ι) := held_hit_ac canon_ground canonSource_continuous ν (T i) (hς i) (hb i)
  have hYc (i : ι) := heldTime_measurable canon_ground canonSource_continuous ν (T i) (ς i) (b i)
  refine ⟨fun i χ x ↦ passageU_equation hν (hς i).ne' x,
    fun i χ ↦ ⟨passageU_at_zero, passageU_deriv_zero hν (hς i).ne'⟩,
    fun i ↦ (held_passage_law (optionGround hB i) (optionSource_continuous hB i) ν (T i)
      (hς i).ne' (hb i)).1,
    fun i χ hχ ↦ (held_passage_law (optionGround hB i) (optionSource_continuous hB i) ν (T i)
      (hς i).ne' (hb i)).2 χ hχ,
    fun i t ↦ raceTime_survival hB ν T hς hb i t,
    fun i χ hχ ↦ held_survival_laplace canon_ground canonSource_continuous ν (T i) (hς i).ne' hχ
      (hb i),
    fun i t ht ↦ survival_eq_density (hYc i) (hcanon i) (fun w ↦ NNReal.coe_nonneg _) ht,
    fun i ↦ survival_hasDerivAt (hYc i) (hcanon i) (fun w ↦ NNReal.coe_nonneg _),
    fun i H strict ↦ held_first_mass hB ν T hς hb i H strict,
    fun H ↦ held_none_mass hB ν T hς hb H,
    fun H ↦ held_race_normalization hB ν T hς hb H⟩

/-- 16.12.28, (RT1.6): one common pair represents the independent noisy held table iff it gives all
stated probabilities. For finite menus `menu ℓ` of `N` options, background loads, pool floor `σ`,
cutoff `g`, positive deadlines' horizons `deadline ℓ`, rate `ν` and constant amplitudes `ς i > 0`,
the targets are computed from one common nonnegative support `z` through each menu's complete pool,
`T_ℓ i = [z_i/(σ + bg_ℓ + ∑_{j∈menu ℓ} z_j) - g]_+` (`Choice.menu_target`, as in RT1.5), and
`need > 0` is one common requirement vector. On every filtered space with independent original
sources, a choice/deferral table `table ℓ (some i)`, `table ℓ none` is represented by the
constructed independent held reflected diffusions with some common pair (left side: the actual
first-arrival and no-arrival probabilities within each menu) iff some common pair gives all of
RT1.6's stated probabilities `∫₀^{H_ℓ} f_{ℓi} ∏_{j∈menu ℓ, j≠i} S_{ℓj} dt` and
`∏_{j∈menu ℓ} S_{ℓj}(H_ℓ)` (right side), with `S`, `f` the fixed functions of 16.12.8 at each
menu's target. The forward direction is RT1.6's evaluation; the converse constructs the
diffusions. Ties are null, so the strict convention used is immaterial. Steps: none. -/
@[clause "16.12" 28]
theorem result_16_12_28_L735 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {N L : ℕ}
    {B : Fin N → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (σ g : ℝ) (ν : ℝ≥0)
    {ς : Fin N → ℝ} (hς : ∀ i, 0 < ς i) (menu : Fin L → Finset (Fin N))
    (background : Fin L → ℝ) (deadline : Fin L → ℝ≥0) (table : Fin L → Option (Fin N) → ℝ) :
    (∃ z need : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 < need i) ∧ ∀ ℓ,
      (∀ i ∈ menu ℓ, table ℓ (some i) = μ.real (menuFirst
        (raceHit hB ν (Choice.menu_target σ g menu background z ℓ) ς need) (menu ℓ) i
          (deadline ℓ) fun _ ↦ true)) ∧
      table ℓ none = μ.real (menuNone
        (raceHit hB ν (Choice.menu_target σ g menu background z ℓ) ς need) (menu ℓ) (deadline ℓ))) ↔
    (∃ z need : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 < need i) ∧ ∀ ℓ,
      (∀ i ∈ menu ℓ, table ℓ (some i) = ∫ t in (0 : ℝ)..deadline ℓ,
        heldF ν (Choice.menu_target σ g menu background z ℓ i) (ς i) (need i) t *
          ∏ j ∈ (menu ℓ).erase i,
            heldS ν (Choice.menu_target σ g menu background z ℓ j) (ς j) (need j) t) ∧
      table ℓ none = ∏ j ∈ menu ℓ,
        heldS ν (Choice.menu_target σ g menu background z ℓ j) (ς j) (need j) (deadline ℓ)) := by
  refine exists_congr fun z ↦ exists_congr fun need ↦ and_congr_right fun _ ↦
    and_congr_right fun hneed ↦ forall_congr' fun ℓ ↦ ?_
  rw [held_menu_none hB ν _ hς hneed (menu ℓ) (deadline ℓ)]
  refine and_congr_left fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [held_menu_first hB ν _ hς hneed (menu ℓ) i (deadline ℓ)]

end
end MindFormal.A735HeldSurvival
