import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirClause
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirAware
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38 with both count orders stated: at either bar the `τ = 1` gain pair has more links than
the `τ = 1/500` pair, and each bar change of the base pair orders its aware sets. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- At any bar `α`, with probability at least `63/64`, the `τ = 1` gain pair's mind `a` has more
links at least `36/10000` at `11/2` than the `τ = 1/500` pair's: the chains' link bands are free of
the bar. -/
theorem link_count_order_at (α : ℚ) (h1 : ∀ a, (dirData (gParams 1 1 α) a).Admissible)
    (h500 : ∀ a, (dirData (gParams 1 (1 / 500) α) a).Admissible) (X : PairSetup ℱ)
    (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9) (a : Bool) :
    1 - 1 / 64 ≤ μ.real {ω |
      linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) α h500) X).observed.path a tq ω) <
      linkCount θlink ((famExperiment hB hnull (gFam 1 1 α h1) X).observed.path a tq ω)} := by
  obtain ⟨-, -, -, -, -, -, hlow, ⟨i0, j0, hhigh⟩⟩ := gBars
  have e1 := (g_risks (hB := hB) (hnull := hnull) (hadm := h1) X hX heX GD1.ok
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩ rfl a).2.2.2
  have e3 := (g_risks (hB := hB) (hnull := hnull) (hadm := h500) X hX heX GD3.ok
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩ rfl a).2.2.2
  obtain ⟨G1, hG1m, hG1, hl1⟩ := e1
  obtain ⟨G3, hG3m, hG3, hl3⟩ := e3
  have hsub : G1 ∩ G3 ∩ univ ⊆ {ω |
      linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) α h500) X).observed.path a tq ω) <
      linkCount θlink ((famExperiment hB hnull (gFam 1 1 α h1) X).observed.path a tq ω)} := by
    rintro ω ⟨⟨h1ω, h3ω⟩, -⟩
    have hz : linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) α h500) X).observed.path a tq ω) = 0 := by
      unfold linkCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ -
      have hl := ratR_lt (hlow i j)
      push_cast at hl
      have := (hl3 ω h3ω i j).2
      unfold θlink
      linarith
    have hp : 0 < linkCount θlink ((famExperiment hB hnull (gFam 1 1 α h1) X).observed.path a tq ω) := by
      unfold linkCount
      apply Finset.card_pos.mpr
      refine ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hh := ratR_le hhigh
      push_cast at hh
      have := (hl1 ω h1ω i0 j0).1
      unfold θlink
      linarith
    simp only [Set.mem_ofPred_eq, hz]; exact hp
  have m := mass_inter_two (μ := μ) univ hG1m hG3m hG1 hG3
  rw [probReal_univ] at m
  exact m.trans (measureReal_mono hsub)

/-- **19.29.38.** Link count, awareness count, noise, horizon, learning rate or diversity alone
implies no universal performance direction for the fully responding native pair.

On 19.29.21's pair world (training, blank, own bit, the partner's actual first act copied), with
fair bits independent of the 36 original sources, each of the six quantities has an admitted, fully
moving pair (live gain, values, focus and deliveries, finitely many original sources) with more of
it and lower risk, and one with more of it and higher risk. The risk is mind `a`'s squared risk of
its awareness read at `19/2` against `PQ` (against `P` where stated):
* link count: the gain pairs `gParams λ τ α` (value rates `λ·(1,2)`, `λ·(2,1)`, horizon `τ`, gain
  `1 + 200 Σ min(|δ|, 1/400)`, bar `α`). At each bar `3·10⁻⁵` and `16·10⁻⁵`, with probability at
  least `63/64` the `τ = 1` pair has more links at least `36/10000` at `11/2` than the `τ = 1/500`
  pair; its risk is higher at bar `3·10⁻⁵` and lower at bar `16·10⁻⁵`;
* awareness count: the aware set is the contents at or above the mind's own bar at `19/2`.
  19.29.21's pair (bar `10⁻⁵`) has an aware set containing that of the same pair with both bars
  raised to `3/20000` with probability at least `63/64`, strictly with probability at least
  `15/64`, and lower risk; the same pair with both bars lowered to `0` has an aware set containing
  19.29.21's with probability at least `63/64`, strictly with probability at least `47/64`, and
  higher risk;
* noise: raising the original loading from `10⁻¹⁵` to `10⁻⁹` lowers the risk of the noise variant
  (`nParams`: its actions read activity plus value, its value coordinates loaded `10⁶` times);
  raising it from `10⁻⁹` to `1` raises 19.29.21's pair's risk;
* horizon: with the input ended at `19/2`, reading at `19/2` rather than `13/2` lowers the risk and
  reading at `23/2` rather than `19/2` raises it; a value horizon `1` rather than `1/500` raises the
  gain pair's risk at bar `3·10⁻⁵` and lowers it at bar `16·10⁻⁵`;
* learning rate: value rates scaled by `1` rather than `1/200` (horizon `1/500`) lower the risk at bar
  `3·10⁻⁵` and raise it at bar `16·10⁻⁵`;
* diversity: the unlike pair with private bits beats copies of one kind that both receive `P` on the
  target `PQ`, and loses to them on the target `P`. -/
@[clause "19.29" 38]
theorem result_19_29_38_L757 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ) [ℱ.IsRightContinuous]
    (B : Fin 36 → ℝ≥0 → Ω → ℝ) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (X : PairSetup ℱ)
    (hX : FairBits μ X.P X.Q)
    (hind : IndepFun (fun ω ↦ (X.P ω, X.Q ω)) (fun ω (j : Fin 36) (t : ℝ≥0) ↦ B j t ω) μ) (a : Bool) :
    -- link count: more links, higher risk at bar `3·10⁻⁵`; more links, lower risk at bar `16·10⁻⁵`
    (1 - 1 / 64 ≤ μ.real {ω |
        linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9).observed.path a tq ω) <
        linkCount θlink ((famExperiment hB hnull (gFam 1 1 αlo adm_1_1_lo) X.e9).observed.path a tq ω)} ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αlo adm_1_1_lo) X.e9 pairH a) ∧
      1 - 1 / 64 ≤ μ.real {ω |
        linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αhi adm_1_500_hi) X.e9).observed.path a tq ω) <
        linkCount θlink ((famExperiment hB hnull (gFam 1 1 αhi adm_1_1_hi) X.e9).observed.path a tq ω)} ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αhi adm_1_1_hi) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αhi adm_1_500_hi) X.e9 pairH a)) ∧
    -- awareness count: more aware, lower risk (bar `10⁻⁵` over `3/20000`); more aware, higher risk
    -- (bar `0` over `10⁻⁵`)
    (1 - 1 / 64 ≤ μ.real {ω |
        famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) id (fun a ↦ base_adm15 (id a)) false) X.e9 pairH a ω ⊆
          famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a ω} ∧
      1 / 4 - 1 / 64 ≤ μ.real {ω |
        famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) id (fun a ↦ base_adm15 (id a)) false) X.e9 pairH a ω ⊂
          famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a ω} ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 3 / 20000) id (fun a ↦ base_adm15 (id a)) false) X.e9 pairH a) ∧
      1 - 1 / 64 ≤ μ.real {ω |
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a ω ⊆
          famAware hB hnull (baseFam (fun _ ↦ 0) id (fun a ↦ base_adm0 (id a)) false) X.e9 pairH a ω} ∧
      3 / 4 - 1 / 64 ≤ μ.real {ω |
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a ω ⊂
          famAware hB hnull (baseFam (fun _ ↦ 0) id (fun a ↦ base_adm0 (id a)) false) X.e9 pairH a ω} ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 0) id (fun a ↦ base_adm0 (id a)) false) X.e9 pairH a)) ∧
    -- noise
    (pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull nFam X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull nFam X.e15 pairH a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e1 pairH a)) ∧
    -- horizon
    (pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) true) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) true) X.e9 t13 a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) true) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) true) X.e9 baseH a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αlo adm_1_1_lo) X.e9 pairH a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αhi adm_1_1_hi) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αhi adm_1_500_hi) X.e9 pairH a)) ∧
    -- learning rate
    (pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (gFam (1 / 200) (1 / 500) αlo adm_200_500_lo) X.e9 pairH a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (gFam (1 / 200) (1 / 500) αhi adm_200_500_hi) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αhi adm_1_500_hi) X.e9 pairH a)) ∧
    -- diversity
    (pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) (fun _ ↦ false) (fun _ ↦ base_adm5 false) false)
            X.e9.copyP pairH a) ∧
      pairRisk μ X.P
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) (fun _ ↦ false) (fun _ ↦ base_adm5 false) false)
          X.e9.copyP pairH a) <
        pairRisk μ X.P
          (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a)) := by
  have he9 : X.e9.e ≤ 1 / 10 ^ 9 := le_refl _
  obtain ⟨b1lo, b3lo, b1hi, b3hi, bplo, bphi, -, -⟩ := gBars
  have gm (lam tau α : ℚ) (C : GChain) (h : C.K = ⟨tau, lam, 1, 200, 1 / 400, 1 / 10 ^ 6⟩) :
      GMatch (gParams lam tau α) C.K := by
    rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, by norm_num, by norm_num⟩
  have r1lo := g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_1_lo) X.e9 hX he9 GD1.ok
    (gm 1 1 αlo GD1.C (by rfl)) rfl a
  have r3lo := g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_500_lo) X.e9 hX he9 GD3.ok
    (gm 1 (1 / 500) αlo GD3.C (by rfl)) rfl a
  have r1hi := g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_1_hi) X.e9 hX he9 GD1.ok
    (gm 1 1 αhi GD1.C (by rfl)) rfl a
  have r3hi := g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_500_hi) X.e9 hX he9 GD3.ok
    (gm 1 (1 / 500) αhi GD3.C (by rfl)) rfl a
  have rplo := g_risks (hB := hB) (hnull := hnull) (hadm := adm_200_500_lo) X.e9 hX he9 GD1p.ok
    (gm (1 / 200) (1 / 500) αlo GD1p.C (by rfl)) rfl a
  have rphi := g_risks (hB := hB) (hnull := hnull) (hadm := adm_200_500_hi) X.e9 hX he9 GD1p.ok
    (gm (1 / 200) (1 / 500) αhi GD1p.C (by rfl)) rfl a
  have g1lo := r1lo.2.1 b1lo
  have g3lo := r3lo.1 b3lo
  have g1hi := r1hi.1 b1hi
  have g3hi := r3hi.2.2.1 b3hi
  have gplo := rplo.2.1 bplo
  have gphi := rphi.1 bphi
  have hlinklo := link_count_order_at (hB := hB) (hnull := hnull) αlo adm_1_1_lo adm_1_500_lo X.e9 hX he9 a
  have hlinkhi := link_count_order_at (hB := hB) (hnull := hnull) αhi adm_1_1_hi adm_1_500_hi X.e9 hX he9 a
  obtain ⟨ac1, ac2⟩ := aware_count_order (hB := hB) (hnull := hnull) X.e9 hX he9 id a
  obtain ⟨az1, az2⟩ := aware_zero_order (hB := hB) (hnull := hnull) X.e9 hX he9 id a
  obtain ⟨c5, c5e, c15, c0, c13, c23, cP⟩ := base_risks (hB := hB) (hnull := hnull) X.e9 hX he9 id a
  obtain ⟨kP, kPQ⟩ := copy_risks (hB := hB) (hnull := hnull) X.e9 hX he9 (fun _ ↦ false) a
  have loud := base_risk_loud (hB := hB) (hnull := hnull) X.e1 hX rfl id a
  have ntiny := n_risk_tiny (hB := hB) (hnull := hnull) X.e15 hX (le_refl _) a
  have nmod := n_risk_mod (hB := hB) (hnull := hnull) X.e9 hX hind rfl a
  change 1 / 4 - 1 / 128 ≤ pairRisk μ _ _ at ntiny
  change pairRisk μ _ _ ≤ 1 / 4 - 1 / 10 + 1 / 128 at nmod
  have eP9 : X.e9.P = X.P := rfl
  have eQ9 : X.e9.Q = X.Q := rfl
  have eP15 : X.e15.P = X.P := rfl
  have eQ15 : X.e15.Q = X.Q := rfl
  have eP1 : X.e1.P = X.P := rfl
  have eQ1 : X.e1.Q = X.Q := rfl
  simp only [eP9, eQ9, eP15, eQ15, eP1, eQ1] at g1lo g3lo g1hi g3hi gplo gphi c5 c5e c15 c0 c13 c23 cP kP kPQ loud ntiny nmod
  refine ⟨⟨hlinklo, by linarith, hlinkhi, by linarith⟩, ⟨ac1, ac2, by linarith, az1, az2, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, ?_⟩⟩
  linarith

end
end MindFormal.A705SharedDescriptions
