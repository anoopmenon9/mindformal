import MindFormal.Run.RestartedExcursion
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7's error bill: the actual conditional-error identity (PG3.5) and the sufficient
certificate bound (PG3.6), with the gate and preparation prices paid by the original restarted
innovations. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A prefix probability is the product of any factors agreeing with the actual conditional
successes on every prefix of positive probability; later factors are immaterial. -/
theorem prefix_probability_of_agree (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω)
    (c : ℕ → ℝ) (hc : ∀ j, μ.real (prefixEvent E j) ≠ 0 → c j = conditionalSuccess μ E j) :
    ∀ m, μ.real (prefixEvent E m) = ∏ j ∈ Finset.range m, c j := by
  intro m
  induction m with
  | zero => simp [prefixEvent]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    by_cases hz : μ.real (prefixEvent E m) = 0
    · have hle : μ.real (prefixEvent E (m + 1)) ≤ μ.real (prefixEvent E m) :=
        measureReal_mono inter_subset_left
      rw [hz, zero_mul]
      exact le_antisymm (hle.trans_eq hz) measureReal_nonneg
    · rw [hc m hz, conditionalSuccess]
      field_simp

/-- 25.7, clause 4 (PG3.5), on every admitted own-noise mind: every finite configuration
prefix has the actual conditional-error identity, without independence of step errors.
Hypotheses: `E` is an original admitted own-noise `StateExperiment` (every writer, gain, value,
focus, act and causal return native); `Conf 0` is the event of correct initialization and selected
program and `Conf j` the event of the correct complete machine configuration after step `j`, any
measurable events of the run (`hConf`); `steps` is the prefix length. With actual conditional errors
`ε₀ = Pr(Conf 0ᶜ)` and `ε_j = Pr(Conf jᶜ | Conf 0, …, Conf (j-1))` (one minus the actual conditional
success; a ratio of joint probabilities, never a marginal accuracy), conclusions: `Pr(an incorrect
configuration through steps) = 1 - (1-ε₀) ∏_{j=1}^{steps} (1-ε_j)`; `ε₀` is the initial failure and,
on every prefix of positive probability, `ε_j` is the conditional failure ratio; and when a correct
prefix has probability zero the later factors are immaterial: any factors agreeing with the actual
ones on the positive-probability prefixes give the same identity. No independence of gate errors,
focus histories, learned values or page failures is used. Supplied steps: none. -/
@[clause "25.7" 4]
theorem result_25_7_4_L706 (E : StateExperiment Ω N n T Λ J) (Conf : ℕ → Set Ω)
    (hConf : ∀ j, MeasurableSet (Conf j)) (steps : ℕ) :
    let μ := E.ground.μ
    let εact : ℕ → ℝ := fun j ↦ 1 - conditionalSuccess μ Conf j
    μ.real (prefixEvent Conf (steps + 1))ᶜ =
        1 - (1 - εact 0) * ∏ j ∈ Finset.range steps, (1 - εact (j + 1)) ∧
      εact 0 = μ.real (Conf 0)ᶜ ∧
      (∀ j, μ.real (prefixEvent Conf j) ≠ 0 →
        εact j = μ.real (prefixEvent Conf j ∩ (Conf j)ᶜ) / μ.real (prefixEvent Conf j)) ∧
      ∀ c : ℕ → ℝ, (∀ j, μ.real (prefixEvent Conf j) ≠ 0 → c j = εact j) →
        μ.real (prefixEvent Conf (steps + 1))ᶜ =
          1 - (1 - c 0) * ∏ j ∈ Finset.range steps, (1 - c (j + 1)) := by
  intro μ εact
  have : IsProbabilityMeasure μ := E.ground.probability
  have hm : ∀ k, MeasurableSet (prefixEvent Conf k) := by
    intro k
    induction k with
    | zero => exact MeasurableSet.univ
    | succ k ih => exact ih.inter (hConf k)
  have hgen (c : ℕ → ℝ) (hc : ∀ j, μ.real (prefixEvent Conf j) ≠ 0 → c j = εact j) :
      μ.real (prefixEvent Conf (steps + 1))ᶜ =
        1 - (1 - c 0) * ∏ j ∈ Finset.range steps, (1 - c (j + 1)) := by
    have hp := prefix_probability_of_agree μ Conf (fun j ↦ 1 - c j)
      (fun j hj ↦ by rw [hc j hj]; simp [εact]) (steps + 1)
    rw [measureReal_compl (hm _), probReal_univ, hp, Finset.prod_range_succ']
    ring
  refine ⟨hgen εact (fun _ _ ↦ rfl), ?_, fun j hj ↦ ?_, hgen⟩
  · simp only [εact, conditionalSuccess, prefixEvent, univ_inter, probReal_univ, div_one]
    rw [measureReal_compl (hConf 0), probReal_univ]
  · simp only [εact, conditionalSuccess, prefixEvent]
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := prefixEvent Conf j) (hConf j)
    rw [sdiff_eq] at hsplit
    have hdiff : μ.real (prefixEvent Conf j ∩ (Conf j)ᶜ) =
        μ.real (prefixEvent Conf j) - μ.real (prefixEvent Conf j ∩ Conf j) := by linarith
    rw [hdiff]
    field_simp

/-- The selected restarted innovations' price: each nonzero row with loading norm at most `ς`
pays at most the scalar Brownian maximum price at amplitude `ς`. -/
theorem selected_price_le {D : Type*} [Fintype D] (a : D → J → ℝ) {b ς h : ℝ}
    (hh : 0 < h) (ha : ∀ d, loadNormSq (a d) ≤ ς ^ 2) :
    ∑ d ∈ Finset.univ.filter (fun d ↦ a d ≠ 0),
        2 * Real.exp (-(b ^ 2 / (2 * loadNormSq (a d) * h))) ≤
      2 * Fintype.card D * Real.exp (-(b ^ 2 / (2 * ς ^ 2 * h))) := by
  classical
  calc _ ≤ ∑ _d ∈ Finset.univ.filter (fun d ↦ a d ≠ 0),
        2 * Real.exp (-(b ^ 2 / (2 * ς ^ 2 * h))) := by
        apply Finset.sum_le_sum
        intro d hd
        have hne : a d ≠ 0 := (Finset.mem_filter.mp hd).2
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        have hj' : a d j ≠ 0 := by simpa using hj
        have hpos : 0 < loadNormSq (a d) :=
          Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj'))⟩
        have hq : b ^ 2 / (2 * ς ^ 2 * h) ≤ b ^ 2 / (2 * loadNormSq (a d) * h) :=
          div_le_div_of_nonneg_left (sq_nonneg b) (mul_pos (mul_pos two_pos hpos) hh)
            (by nlinarith [ha d])
        have := Real.exp_le_exp.mpr (neg_le_neg hq)
        linarith
    _ ≤ ∑ _d : D, 2 * Real.exp (-(b ^ 2 / (2 * ς ^ 2 * h))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Weierstrass's product inequality on a finite chain of failure allowances in `[0,1]`. -/
theorem chain_product_bound (a : ℝ) (b : ℕ → ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    0 ≤ (1 - a) * ∏ i ∈ Finset.range m, (1 - b i) ∧
      (1 - a) * ∏ i ∈ Finset.range m, (1 - b i) ≤ 1 ∧
      1 - a - ∑ i ∈ Finset.range m, b i ≤ (1 - a) * ∏ i ∈ Finset.range m, (1 - b i) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_one,
      sub_zero]; exact ⟨by linarith [ha.2], by linarith [ha.1], le_rfl⟩
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have hb0 := (hb m).1
    have hb1 := (hb m).2
    refine ⟨mul_nonneg h0 (by linarith), by nlinarith, by nlinarith⟩

/-- 25.7, clause 5 (PG3.6), on every admitted own-noise mind with constant noise loadings: the
preparation, gate and interface certificates give the finite-prefix sufficient error bound.
Hypotheses: `E` is an original admitted own-noise `StateExperiment` with constant loading matrix
`C` (every writer, gain, value, focus, act and causal return native; this is the independent
constant-noise family of the source); `rows` are the selected activity/relation innovations (twelve
in the source; any finite family here), each with loading norm at most `ς` (`hload`); the
preparation allowance `𝔟 > 0` over the preparation horizon `0 < H_prep ≤` the run's horizon; the
gate allowance `b_gate > 0` over each block of length `0 < h`; `G` blocks with stopping starts `σ j`
within the horizon. `Prep` is the preparation certificate, which holds whenever no selected
innovation measured from time zero reaches `𝔟` by `H_prep` (`hPrep`); `Init` the initialization
certificate with failure at most `ε_init ≥ 0`; `Page j` the block-`j` interface certificate. The
whole certificate through block `j` is `Cert j = Prep ∩ Init ∩ ⋂_{i<j} (no gate excursion in block i
∩ Page i)`; it is known at the block start (`hknown`), and the world's page bill is conditional:
`Pr(Cert j ∩ Page jᶜ) ≤ ε_page j · Pr(Cert j)` with `ε_page j ≥ 0` (`hpage`). These interface
allowances are the world's premises; the preparation and gate prices are derived from the
original restarted Brownian innovations (strong Markov restart at each stopping start), with no
independence between gates, focus histories, learned values or page failures. With
`p_prep = min{1, 2|rows| e^{-𝔟²/(2ς²H_prep)}}`, `π_gate = min{1, 2|rows| e^{-b_gate²/(2ς²h)}}`,
`ε₀ = min{1, p_prep + ε_init}` and `ε_j = min{1, π_gate + ε_page j}`, conclusion: for every
configuration event `K` that the whole certificate implies (`Cert G ⊆ K`, the certificate's
sufficiency), `Pr(Kᶜ) ≤ 1 - (1-ε₀)∏_{j<G}(1-ε_j) ≤ min{1, p_prep + ε_init + Gπ_gate + Σ_{j<G} ε_page j}`;
with twelve rows `2|rows| = 24` as printed. Supplied steps: none. -/
@[clause "25.7" 5]
theorem result_25_7_5_L706 (E : StateExperiment Ω N n T Λ J) (C : ConstantInstanceNoise E.mind)
    {D : Type*} [Fintype D] [Countable D] (rows : D → CoordinateIndex (Fin N) n T Λ)
    {ς : ℝ} (hload : ∀ d, loadNormSq (C.matrix (rows d)) ≤ ς ^ 2)
    {𝔟 bgate : ℝ} (h𝔟 : 0 < 𝔟) (hbg : 0 < bgate)
    {Hprep h : ℝ≥0} (hHp : 0 < Hprep) (hh : 0 < h) (hHprep : Hprep ≤ E.horizon)
    (G : ℕ) (σ : ℕ → Ω → ℝ≥0)
    (hσ : ∀ j, IsStoppingTime E.ground.filtration (fun ω ↦ (σ j ω : WithTop ℝ≥0)))
    (hσH : ∀ j < G, ∀ᵐ ω ∂E.ground.μ, σ j ω + h ≤ E.horizon)
    (Prep Init : Set Ω) (Page : ℕ → Set Ω)
    (hPrep : (E.ownExcursion rows (fun _ ↦ 𝔟) (fun _ ↦ 0) Hprep)ᶜ ⊆ Prep)
    (hPrepm : MeasurableSet Prep) (hInitm : MeasurableSet Init)
    (hPagem : ∀ j, MeasurableSet (Page j))
    {εinit : ℝ} (hεinit : 0 ≤ εinit) (hInit : E.ground.μ.real Initᶜ ≤ εinit)
    (εpage : ℕ → ℝ) (hεpage : ∀ j, 0 ≤ εpage j)
    (hknown : ∀ j < G, MeasurableSet[(hσ j).measurableSpace] (Prep ∩ Init ∩
      prefixEvent (fun i ↦ (E.ownExcursion rows (fun _ ↦ bgate) (σ i) h)ᶜ ∩ Page i) j))
    (hpage : ∀ j < G, E.ground.μ.real ((Prep ∩ Init ∩
        prefixEvent (fun i ↦ (E.ownExcursion rows (fun _ ↦ bgate) (σ i) h)ᶜ ∩ Page i) j) ∩
          (Page j)ᶜ) ≤ εpage j * E.ground.μ.real (Prep ∩ Init ∩
        prefixEvent (fun i ↦ (E.ownExcursion rows (fun _ ↦ bgate) (σ i) h)ᶜ ∩ Page i) j)) :
    let pprep := min 1 (2 * Fintype.card D * Real.exp (-(𝔟 ^ 2 / (2 * ς ^ 2 * Hprep))))
    let πgate := min 1 (2 * Fintype.card D * Real.exp (-(bgate ^ 2 / (2 * ς ^ 2 * h))))
    let ε₀ := min 1 (pprep + εinit)
    let εblock : ℕ → ℝ := fun j ↦ min 1 (πgate + εpage j)
    ∀ K : Set Ω, Prep ∩ Init ∩
        prefixEvent (fun i ↦ (E.ownExcursion rows (fun _ ↦ bgate) (σ i) h)ᶜ ∩ Page i) G ⊆ K →
      E.ground.μ.real Kᶜ ≤ 1 - (1 - ε₀) * ∏ j ∈ Finset.range G, (1 - εblock j) ∧
      1 - (1 - ε₀) * ∏ j ∈ Finset.range G, (1 - εblock j) ≤
        min 1 (pprep + εinit + G * πgate + ∑ j ∈ Finset.range G, εpage j) := by
  intro pprep πgate ε₀ εblock K hK
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  set μ := E.ground.μ with hμ
  let exc : ℕ → Set Ω := fun i ↦ E.ownExcursion rows (fun _ ↦ bgate) (σ i) h
  let gateOK : ℕ → Set Ω := fun i ↦ (exc i)ᶜ ∩ Page i
  let Cert : ℕ → Set Ω := fun j ↦ Prep ∩ Init ∩ prefixEvent gateOK j
  have hpprep0 : 0 ≤ pprep := le_min zero_le_one (by positivity)
  have hπ0 : 0 ≤ πgate := le_min zero_le_one (by positivity)
  have hε₀ : ε₀ ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  have hεb (j : ℕ) : εblock j ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hεpage j]), min_le_left _ _⟩
  -- the preparation price, from the original innovations restarted at zero
  have hprepPrice : μ.real Prepᶜ ≤ pprep := by
    have hτ0 : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) :=
      isStoppingTime_const _ _
    have hexc := E.ownExcursion_probability C rows (fun _ ↦ 𝔟) (fun _ ↦ h𝔟) hτ0 Hprep hHp
      (Filter.Eventually.of_forall fun _ ↦ by simpa using hHprep)
    have hprice := selected_price_le (b := 𝔟) (fun d ↦ C.matrix (rows d))
      (show (0:ℝ) < Hprep from hHp) hload
    have hsub : μ.real Prepᶜ ≤ μ.real (E.ownExcursion rows (fun _ ↦ 𝔟) (fun _ ↦ 0) Hprep) :=
      measureReal_mono (compl_subset_comm.mp hPrep)
    exact le_min ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
      (hsub.trans (hexc.trans hprice))
  have hexcm (i : ℕ) (hi : i < G) : MeasurableSet (exc i) :=
    E.ownExcursion_measurable C rows _ (hσ i) h (hσH i hi)
  have hCertm : ∀ j ≤ G, MeasurableSet (Cert j) := by
    intro j
    induction j with
    | zero => intro _; exact (hPrepm.inter hInitm).inter MeasurableSet.univ
    | succ j ih =>
      intro hj
      have hc := (ih (Nat.le_of_succ_le hj)).inter
        (((hexcm j (Nat.lt_of_succ_le hj)).compl).inter (hPagem j))
      simpa only [Cert, prefixEvent, inter_assoc] using hc
  -- entering certificate
  have hstart : (1 - ε₀) ≤ μ.real (Cert 0) := by
    have hc0 : Cert 0 = Prep ∩ Init := by simp [Cert, prefixEvent]
    have hfail : μ.real (Prep ∩ Init)ᶜ ≤ pprep + εinit := by
      rw [compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add hprepPrice hInit)
    have hcompl := measureReal_compl (μ := μ) (hPrepm.inter hInitm)
    rw [probReal_univ] at hcompl
    rw [hc0]
    have hle1 : μ.real (Prep ∩ Init)ᶜ ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have : μ.real (Prep ∩ Init)ᶜ ≤ ε₀ := le_min hle1 hfail
    linarith
  -- each block's conditional failure
  have hstep : ∀ j < G, μ.real (Cert j) * (1 - εblock j) ≤ μ.real (Cert (j + 1)) := by
    intro j hj
    have hA := hknown j hj
    have hcond := E.ownExcursion_conditional C rows (fun _ ↦ bgate) (fun _ ↦ hbg) (hσ j) h hh
      (hσH j hj) hA
    have hprice := selected_price_le (b := bgate) (fun d ↦ C.matrix (rows d))
      (show (0:ℝ) < h from hh) hload
    have hgate : μ.real (Cert j ∩ exc j) ≤ πgate * μ.real (Cert j) := by
      have hle : μ.real (Cert j ∩ exc j) ≤ μ.real (Cert j) := measureReal_mono inter_subset_left
      by_cases hz : μ.real (Cert j) = 0
      · rw [hz, mul_zero]; exact hle.trans_eq hz
      · have hpos : 0 < μ.real (Cert j) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
        have hr : μ.real (Cert j ∩ exc j) / μ.real (Cert j) ≤
            2 * Fintype.card D * Real.exp (-(bgate ^ 2 / (2 * ς ^ 2 * h))) :=
          hcond.trans hprice
        rw [div_le_iff₀ hpos] at hr
        rcases le_total 1 (2 * Fintype.card D * Real.exp (-(bgate ^ 2 / (2 * ς ^ 2 * h)))) with h1 | h1
        · rw [show πgate = 1 from min_eq_left h1, one_mul]; exact hle
        · rw [show πgate = _ from min_eq_right h1]; linarith
    have hsucc : Cert (j + 1) = Cert j ∩ gateOK j := by
      simp only [Cert, prefixEvent, inter_assoc]
    have hloss : μ.real (Cert j) - μ.real (Cert (j + 1)) ≤
        μ.real (Cert j ∩ exc j) + μ.real (Cert j ∩ (Page j)ᶜ) := by
      have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := Cert j)
        (((hexcm j hj).compl).inter (hPagem j))
      rw [← hsucc] at hsplit
      have hd : Cert j \ gateOK j ⊆ (Cert j ∩ exc j) ∪ (Cert j ∩ (Page j)ᶜ) := by
        rintro ω ⟨hω, hn⟩
        by_cases he : ω ∈ exc j
        · exact Or.inl ⟨hω, he⟩
        · exact Or.inr ⟨hω, fun hp ↦ hn ⟨he, hp⟩⟩
      have := (measureReal_mono (μ := μ) hd (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      linarith
    have hpg := hpage j hj
    have hle : μ.real (Cert (j + 1)) ≤ μ.real (Cert j) := by
      rw [hsucc]; exact measureReal_mono inter_subset_left
    have hnn : 0 ≤ μ.real (Cert (j + 1)) := measureReal_nonneg
    rcases le_total 1 (πgate + εpage j) with h1 | h1
    · rw [show εblock j = 1 from min_eq_left h1, sub_self, mul_zero]; exact hnn
    · rw [show εblock j = πgate + εpage j from min_eq_right h1]
      have : μ.real (Cert j ∩ (Page j)ᶜ) ≤ εpage j * μ.real (Cert j) := hpg
      nlinarith
  have hchain : ∀ j ≤ G, (1 - ε₀) * ∏ i ∈ Finset.range j, (1 - εblock i) ≤ μ.real (Cert j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hstart
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ← mul_assoc]
      have h1 := ih (Nat.le_of_succ_le hj)
      have hf : 0 ≤ 1 - εblock j := by linarith [(hεb j).2]
      exact (mul_le_mul_of_nonneg_right h1 hf).trans (hstep j (Nat.lt_of_succ_le hj))
  obtain ⟨hP0, hP1, hP2⟩ := chain_product_bound ε₀ εblock hε₀ hεb G
  refine ⟨?_, ?_⟩
  · have hKc : μ.real Kᶜ ≤ μ.real (Cert G)ᶜ := measureReal_mono (compl_subset_compl.mpr hK)
    rw [measureReal_compl (hCertm G le_rfl), probReal_univ] at hKc
    linarith [hchain G le_rfl]
  · apply le_min (by linarith)
    have hsum : ∑ j ∈ Finset.range G, εblock j ≤ G * πgate + ∑ j ∈ Finset.range G, εpage j := by
      calc ∑ j ∈ Finset.range G, εblock j ≤ ∑ j ∈ Finset.range G, (πgate + εpage j) :=
            Finset.sum_le_sum fun j _ ↦ min_le_right _ _
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : ε₀ ≤ pprep + εinit := min_le_right _ _
    linarith

end
end MindFormal.A705SupportPrograms
