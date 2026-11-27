import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRisks
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGD1
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGD1p
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGD3
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: no single quantity sets the fully responding native pair's performance. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal

/-- The lower and upper awareness bars of the gain variants, and the link threshold. -/
def αlo : ℚ := 3 / 100000
def αhi : ℚ := 16 / 100000
def θlink : ℝ := 36 / 10000

theorem gadm (lam tau α : ℚ) (h : ∀ a, (dirData (gParams lam tau α) a).Admissible) :
    ∀ a, (dirData (gParams lam tau α) a).Admissible := h

theorem adm_1_1_lo : ∀ a, (dirData (gParams 1 1 αlo) a).Admissible := by
  intro a; cases a <;> decide +kernel
theorem adm_1_1_hi : ∀ a, (dirData (gParams 1 1 αhi) a).Admissible := by
  intro a; cases a <;> decide +kernel
theorem adm_1_500_lo : ∀ a, (dirData (gParams 1 (1 / 500) αlo) a).Admissible := by
  intro a; cases a <;> decide +kernel
theorem adm_1_500_hi : ∀ a, (dirData (gParams 1 (1 / 500) αhi) a).Admissible := by
  intro a; cases a <;> decide +kernel
theorem adm_200_500_lo : ∀ a, (dirData (gParams (1 / 200) (1 / 500) αlo) a).Admissible := by
  intro a; cases a <;> decide +kernel
theorem adm_200_500_hi : ∀ a, (dirData (gParams (1 / 200) (1 / 500) αhi) a).Admissible := by
  intro a; cases a <;> decide +kernel

/-- The chains' bands against the bars, decided by the kernel. -/
def GBars : Prop :=
  αlo ≤ GD1.C.S3o.ml 2 - 2 * PairPhase.pw ∧
  (GD3.C.S3o.mh 2 + 2 * PairPhase.pw < αlo ∧ GD3.C.S3f.mh 2 + 2 * PairPhase.pw < αlo ∧
    αlo ≤ GD3.C.S3b.ml 2 - 2 * PairPhase.pw) ∧
  (GD1.C.S3o.mh 2 + 2 * PairPhase.pw < αhi ∧ GD1.C.S3f.mh 2 + 2 * PairPhase.pw < αhi ∧
    αhi ≤ GD1.C.S3b.ml 2 - 2 * PairPhase.pw) ∧
  GD3.C.S3b.mh 2 + 2 * PairPhase.pw < αhi ∧
  αlo ≤ GD1p.C.S3o.ml 2 - 2 * PairPhase.pw ∧
  (GD1p.C.S3o.mh 2 + 2 * PairPhase.pw < αhi ∧ GD1p.C.S3f.mh 2 + 2 * PairPhase.pw < αhi ∧
    αhi ≤ GD1p.C.S3b.ml 2 - 2 * PairPhase.pw) ∧
  (∀ i j, GD3.C.Sq.wh i j + 1 / 10 ^ 6 < 36 / 10000) ∧
  (∃ i j, (36 / 10000 : ℚ) ≤ GD1.C.Sq.wl i j - 1 / 10 ^ 6)

instance : Decidable GBars := by unfold GBars; infer_instance

theorem gBars : GBars := by decide +kernel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

theorem link_count_order (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9) (a : Bool) :
    1 - 1 / 64 ≤ μ.real {ω |
      linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X).observed.path a tq ω) <
      linkCount θlink ((famExperiment hB hnull (gFam 1 1 αlo adm_1_1_lo) X).observed.path a tq ω)} := by
  obtain ⟨-, -, -, -, -, -, hlow, ⟨i0, j0, hhigh⟩⟩ := gBars
  have e1 := (g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_1_lo) X hX heX GD1.ok
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩ rfl a).2.2.2
  have e3 := (g_risks (hB := hB) (hnull := hnull) (hadm := adm_1_500_lo) X hX heX GD3.ok
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩ rfl a).2.2.2
  obtain ⟨G1, hG1m, hG1, hl1⟩ := e1
  obtain ⟨G3, hG3m, hG3, hl3⟩ := e3
  have hsub : G1 ∩ G3 ⊆ {ω |
      linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X).observed.path a tq ω) <
      linkCount θlink ((famExperiment hB hnull (gFam 1 1 αlo adm_1_1_lo) X).observed.path a tq ω)} := by
    rintro ω ⟨h1, h3⟩
    have hz : linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X).observed.path a tq ω) = 0 := by
      unfold linkCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ -
      have hl := ratR_lt (hlow i j)
      push_cast at hl
      have := (hl3 ω h3 i j).2
      unfold θlink
      linarith
    have hp : 0 < linkCount θlink ((famExperiment hB hnull (gFam 1 1 αlo adm_1_1_lo) X).observed.path a tq ω) := by
      unfold linkCount
      apply Finset.card_pos.mpr
      refine ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hh := ratR_le hhigh
      push_cast at hh
      have := (hl1 ω h1 i0 j0).1
      unfold θlink
      linarith
    simp only [Set.mem_ofPred_eq, hz]; exact hp
  have hu := measureReal_union_le (μ := μ) G1ᶜ G3ᶜ
  have hc : (G1 ∩ G3)ᶜ = G1ᶜ ∪ G3ᶜ := compl_inter G1 G3
  have h1c : μ.real G1ᶜ = 1 - μ.real G1 := by rw [measureReal_compl hG1m, probReal_univ]
  have h3c : μ.real G3ᶜ = 1 - μ.real G3 := by rw [measureReal_compl hG3m, probReal_univ]
  have hic : μ.real (G1 ∩ G3)ᶜ = 1 - μ.real (G1 ∩ G3) := by
    rw [measureReal_compl (hG1m.inter hG3m), probReal_univ]
  rw [hc] at hic
  have := measureReal_mono hsub (μ := μ)
  linarith


/-- The pair world at original loading `10⁻⁹`. -/
def PairSetup.e9 (X : PairSetup ℱ) : PairSetup ℱ := X.withE (1 / 10 ^ 9) (by norm_num)
/-- The pair world at original loading `10⁻¹⁵`. -/
def PairSetup.e15 (X : PairSetup ℱ) : PairSetup ℱ := X.withE (1 / 10 ^ 15) (by norm_num)
/-- The pair world at original loading `1`. -/
def PairSetup.e1 (X : PairSetup ℱ) : PairSetup ℱ := X.withE 1 one_pos

/-- **19.29.38.** Link count, awareness count, noise, horizon, learning rate or diversity alone
implies no universal performance direction for the fully responding native pair.

On 19.29.21's pair world (training, blank, own bit, the partner's actual first act copied), with
fair bits independent of the 36 original sources, each mind `a`'s squared risk of its awareness
read at `19/2` moves in both directions with each quantity, every variant an admitted, fully moving
pair (live gain, values, focus and deliveries) on finitely many original sources:
* link count: the gain pairs `gParams λ τ α` (value rates `λ·(1,2)`, `λ·(2,1)`, horizon `τ`, gain
  `1 + 200 Σ min(|δ|, 1/400)`, bar `α`). At `11/2` the `τ = 1` pair has, with probability at least
  `63/64`, more links at least `36/10000` than the `τ = 1/500` pair; its risk is higher at bar
  `3·10⁻⁵` and lower at bar `16·10⁻⁵`;
* awareness count: lowering both bars of 19.29.21's pair from `3/20000` to `10⁻⁵` lowers the risk;
  lowering them on to `0`, every content aware, raises it;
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
theorem result_19_29_38_L707 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ) [ℱ.IsRightContinuous]
    (B : Fin 36 → ℝ≥0 → Ω → ℝ) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (X : PairSetup ℱ)
    (hX : FairBits μ X.P X.Q)
    (hind : IndepFun (fun ω ↦ (X.P ω, X.Q ω)) (fun ω (j : Fin 36) (t : ℝ≥0) ↦ B j t ω) μ) (a : Bool) :
    -- link count
    (1 - 1 / 64 ≤ μ.real {ω |
        linkCount θlink ((famExperiment hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9).observed.path a tq ω) <
        linkCount θlink ((famExperiment hB hnull (gFam 1 1 αlo adm_1_1_lo) X.e9).observed.path a tq ω)} ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αlo adm_1_500_lo) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αlo adm_1_1_lo) X.e9 pairH a) ∧
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 1 αhi adm_1_1_hi) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam 1 (1 / 500) αhi adm_1_500_hi) X.e9 pairH a)) ∧
    -- awareness count
    (pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) id (fun a ↦ base_adm5 (id a)) false) X.e9 pairH a) <
        pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
          (famRead hB hnull (baseFam (fun _ ↦ 3 / 20000) id (fun a ↦ base_adm15 (id a)) false) X.e9 pairH a) ∧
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
  have hlink := link_count_order (hB := hB) (hnull := hnull) X.e9 hX he9 a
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
  refine ⟨⟨hlink, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩⟩
  linarith

end
end MindFormal.A705SharedDescriptions
