import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRisks
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirAwareRun

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the base pair's aware sets at `19/2`. On one original-noise event of probability at
least `1 − 1/128`, each mind's own content is at least `3/20000` when its bit is one and below
`10⁻⁵` otherwise, its returned content likewise with the partner's bit, and its answer content in
`[10⁻⁵, 3/20000)` when both bits are one and below `10⁻⁵` otherwise. So the bar-`10⁻⁵` run's aware
set contains the bar-`3/20000` run's, strictly when both bits are one, and the bar-`0` run's (every
content) contains the bar-`10⁻⁵` run's, strictly unless both bits are one. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- Mind `a`'s aware set at time `Hr`: the contents whose activity is at least its own bar. -/
def famAware {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (F : PairFamily) (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) (ω : Ω) : Finset (Fin 3) :=
  Finset.univ.filter fun i ↦
    ((F.D a).awarenessBar : ℝ) ≤ mindActivity ((famExperiment hB hnull F X).observed.path a Hr ω) i

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

theorem mem_famAware_base (c : ℚ) (κ : Bool → Bool) (hα : ∀ a, (baseData c (κ a)).Admissible)
    (endq : Bool) (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) (ω : Ω) (i : Fin 3) :
    i ∈ famAware hB hnull (baseFam (fun _ ↦ c) κ hα endq) X Hr a ω ↔
      (c : ℝ) ≤ mindActivity ((famExperiment hB hnull (baseFam (fun _ ↦ c) κ hα endq) X).observed.path a Hr ω) i := by
  unfold famAware
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Two events of probability at least `1 − 1/128` meet any set `S` in mass at least
`μ(S) − 1/64`. -/
theorem mass_inter_two {G1 G2 : Set Ω} (S : Set Ω) (h1m : MeasurableSet G1) (h2m : MeasurableSet G2)
    (h1 : 1 - 1 / 128 ≤ μ.real G1) (h2 : 1 - 1 / 128 ≤ μ.real G2) :
    μ.real S - 1 / 64 ≤ μ.real (G1 ∩ G2 ∩ S) := by
  have hsub : S ⊆ (G1 ∩ G2 ∩ S) ∪ G1ᶜ ∪ G2ᶜ := by
    intro ω hω
    by_cases a1 : ω ∈ G1
    · by_cases a2 : ω ∈ G2
      · exact Or.inl (Or.inl ⟨⟨a1, a2⟩, hω⟩)
      · exact Or.inr a2
    · exact Or.inl (Or.inr a1)
  have hu1 := measureReal_union_le (μ := μ) ((G1 ∩ G2 ∩ S) ∪ G1ᶜ) G2ᶜ
  have hu2 := measureReal_union_le (μ := μ) (G1 ∩ G2 ∩ S) G1ᶜ
  have hm := measureReal_mono hsub (μ := μ)
  have c1 : μ.real G1ᶜ = 1 - μ.real G1 := by rw [measureReal_compl h1m, probReal_univ]
  have c2 : μ.real G2ᶜ = 1 - μ.real G2 := by rw [measureReal_compl h2m, probReal_univ]
  linarith

variable {α : Bool → ℚ} {κ : Bool → Bool} {hα : ∀ a, (baseData (α a) (κ a)).Admissible} {endq : Bool}

/-- The base family's event at loadings at most `10⁻⁹`: every content of each mind located at
`19/2`. -/
theorem aware_event (X : PairSetup ℱ) (heX : X.e ≤ 1 / 10 ^ 9) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 128 ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a,
      (∀ i, 0 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) i) ∧
      (X.bit a ω = 1 → 3 / 20000 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 0) ∧
      (X.bit a ω = 0 → mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 0 < 1 / 100000) ∧
      (X.bit (!a) ω = 1 → 3 / 20000 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 1) ∧
      (X.bit (!a) ω = 0 → mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 1 < 1 / 100000) ∧
      (X.bit a ω = 1 ∧ X.bit (!a) ω = 1 →
        1 / 100000 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 ∧
        mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 < 3 / 20000) ∧
      (¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) →
        mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 < 1 / 100000) := by
  have he := X.e_pos
  obtain ⟨good, hgm, hmass, hgood⟩ := fam_noise_event (hB := hB) (hnull := hnull)
    (F := baseFam α κ hα endq) X pairH (fun _ ↦ 1 / 10 ^ 6) (fun _ ↦ by norm_num)
    (fun _ _ ↦ 6 * X.e) (fun a c z ↦ pair_row (κ a) X.e z c)
  refine ⟨good, hgm, ?_, fun ω hω a ↦ ?_⟩
  · have hcard : Fintype.card (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) = 42 := by
      simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
    have hprice : rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 2 / 20000 := by
      apply rowPrice_le_small (by rw [pairH_coe]; positivity)
      rw [pairH_coe]
      have : X.e ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ he.le heX 2
      nlinarith
    have hsum : ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
        rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 1 / 128 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast
      linarith
    have := min_le_right 1 (∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)))
    linarith
  obtain ⟨h0, hR⟩ := hgood ω hω
  obtain ⟨R, hξ⟩ := hR a
  obtain ⟨R', hξ'⟩ := hR (!a)
  have hH : (19 / 2 : ℝ) ≤ (pairH : ℝ) := by rw [pairH_coe]
  have hs : (famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω = R.path.state (19 / 2) := by
    rw [R.state (19 / 2)]; congr 1; ext; rw [time_toNNReal _ (by norm_num), pairH_coe]
  rw [hs]
  obtain ⟨-, hboth2, hnot2⟩ := base_answer hH R R' h0 hξ hξ'
  refine ⟨fun i ↦ (R.path.physical (19 / 2)).1 i, ?_⟩
  have hG := base_data R
  have hξ19 : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  obtain ⟨hq, -⟩ := base_first_act hH R (h0 a) hξ
  obtain ⟨-, hact'⟩ := base_first_act hH R' (h0 (!a)) hξ'
  have hb' := X.bit_binary (!a) ω
  have hlate : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i =
      (if i.val = 0 then X.bit a ω / 20 else 0) + (if X.bit (!a) ω = 1 ∧ i.val = 1 then 1 / 20 else 0) := by
    intro s hs i
    rw [fam_input_query R hH hs i]
    congr 1
    have := sendsOn_of_firstAct hact' hb' i
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (this.mp h1) h2
    · exact absurd (this.mpr h2) h1
    · rfl
  have hearly : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i =
      if i.val = 0 then X.bit a ω / 20 else 0 := by
    intro s hs i
    rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1] : ¬ s < 4),
      zero_add]
    simp only [show (11 / 2 : ℝ) ≤ s from hs.1, true_and]
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  rcases X.bit_binary a ω with ha0 | ha1
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i; rw [hearly s hs i, ha0]; split_ifs <;> norm_num
    obtain ⟨hoff, -⟩ := pair_off R.path hG hξ19 hq hu
    have hnb : ¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) := fun h ↦ h01 (ha0.symm.trans h.1)
    rcases hb' with hb0 | hb1
    · obtain ⟨x0, x1⟩ := aware_none R.path hG hH hξ hoff (fun s hs i ↦ by
        rw [hlate s hs i, ha0, hb0]; fin_cases i <;> norm_num)
      exact ⟨fun h ↦ absurd (ha0.symm.trans h) h01, fun _ ↦ x0, fun h ↦ absurd (hb0.symm.trans h) h01,
        fun _ ↦ x1, fun h ↦ absurd h hnb, hnot2⟩
    · obtain ⟨x0, x1⟩ := aware_ret R.path hG hH hξ hoff (fun s hs i ↦ by
        rw [hlate s hs i, ha0, hb1]; unfold pairQuery; fin_cases i <;> norm_num)
      exact ⟨fun h ↦ absurd (ha0.symm.trans h) h01, fun _ ↦ x0, fun _ ↦ x1,
        fun h ↦ absurd (h.symm.trans hb1) h01, fun h ↦ absurd h hnb, hnot2⟩
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i; rw [hearly s hs i, ha1]; unfold pairQuery; fin_cases i <;> norm_num
    obtain ⟨hon, -⟩ := pair_on R.path hG hξ19 hq hu
    rcases hb' with hb0 | hb1
    · have hnb : ¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) := fun h ↦ h01 (hb0.symm.trans h.2)
      obtain ⟨x0, x1⟩ := aware_own R.path hG hH hξ hon (fun s hs i ↦ by
        rw [hlate s hs i, ha1, hb0]; unfold pairQuery; fin_cases i <;> norm_num)
      exact ⟨fun _ ↦ x0, fun h ↦ absurd (h.symm.trans ha1) h01, fun h ↦ absurd (hb0.symm.trans h) h01,
        fun _ ↦ x1, fun h ↦ absurd h hnb, hnot2⟩
    · obtain ⟨x0, x1⟩ := aware_both R.path hG hH hξ hon (fun s hs i ↦ by
        rw [hlate s hs i, ha1, hb1]; unfold pairQuery; fin_cases i <;> norm_num)
      exact ⟨fun _ ↦ x0, fun h ↦ absurd (h.symm.trans ha1) h01, fun _ ↦ x1,
        fun h ↦ absurd (h.symm.trans hb1) h01, fun h ↦ ⟨(hboth2 h).1, (hboth2 h).2.1⟩, hnot2⟩

/-- Raising both bars of 19.29.21's pair from `10⁻⁵` to `3/20000` shrinks each mind's aware set at
`19/2`: with probability at least `1 − 1/64` the bar-`3/20000` run's aware set is inside the
bar-`10⁻⁵` run's, and with probability at least `1/4 − 1/64` strictly inside. -/
theorem aware_count_order (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9)
    (κ : Bool → Bool) (a : Bool) :
    1 - 1 / 64 ≤ μ.real {ω |
      famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω} ∧
    1 / 4 - 1 / 64 ≤ μ.real {ω |
      famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a ω ⊂
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω} := by
  obtain ⟨G15, hm15, hp15, hg15⟩ := aware_event (hB := hB) (hnull := hnull) (α := fun _ ↦ 3 / 20000) (κ := κ)
    (hα := fun a ↦ base_adm15 (κ a)) (endq := false) X heX
  obtain ⟨G5, hm5, hp5, hg5⟩ := aware_event (hB := hB) (hnull := hnull) (α := fun _ ↦ 1 / 100000) (κ := κ)
    (hα := fun a ↦ base_adm5 (κ a)) (endq := false) X heX
  have hsub : ∀ ω ∈ G15 ∩ G5,
      famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω := by
    rintro ω ⟨h15, h5⟩ i hi
    rw [mem_famAware_base] at hi ⊢
    push_cast at hi ⊢
    obtain ⟨-, -, b0, -, b1, c2, d2⟩ := hg15 ω h15 a
    obtain ⟨-, a0', -, a1', -, -, -⟩ := hg5 ω h5 a
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rcases X.bit_binary a ω with h | h
      · linarith [b0 h]
      · linarith [a0' h]
    · rcases X.bit_binary (!a) ω with h | h
      · linarith [b1 h]
      · linarith [a1' h]
    · by_cases hb : X.bit a ω = 1 ∧ X.bit (!a) ω = 1
      · linarith [(c2 hb).2]
      · linarith [d2 hb]
  have hstrict : G15 ∩ G5 ∩ {ω | X.P ω * X.Q ω = 1} ⊆ {ω |
      famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a ω ⊂
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω} := by
    rintro ω ⟨⟨h15, h5⟩, hs⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub ω ⟨h15, h5⟩, fun he ↦ ?_⟩
    have hb := bits_one a (show X.P ω * X.Q ω = 1 from hs)
    obtain ⟨-, -, -, -, -, c2, -⟩ := hg15 ω h15 a
    obtain ⟨-, -, -, -, -, c2', -⟩ := hg5 ω h5 a
    have h2 : (2 : Fin 3) ∈
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω := by
      rw [mem_famAware_base]; push_cast; exact (c2' hb).1
    rw [← he, mem_famAware_base] at h2
    push_cast at h2
    linarith [(c2 hb).2]
  have hall : G15 ∩ G5 ∩ univ ⊆ {ω |
      famAware hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω} :=
    fun ω hω ↦ hsub ω hω.1
  have m1 := mass_inter_two (μ := μ) univ hm15 hm5 hp15 hp5
  have m2 := mass_inter_two (μ := μ) {ω | X.P ω * X.Q ω = 1} hm15 hm5 hp15 hp5
  rw [probReal_univ] at m1
  rw [(fair_masses hX).1] at m2
  exact ⟨m1.trans (measureReal_mono hall), m2.trans (measureReal_mono hstrict)⟩

/-- Lowering both bars of 19.29.21's pair from `10⁻⁵` to `0` grows each mind's aware set at `19/2`
to every content: with probability at least `1 − 1/64` the bar-`10⁻⁵` run's aware set is inside the
bar-`0` run's, and with probability at least `3/4 − 1/64` strictly inside. -/
theorem aware_zero_order (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9)
    (κ : Bool → Bool) (a : Bool) :
    1 - 1 / 64 ≤ μ.real {ω |
      famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω} ∧
    3 / 4 - 1 / 64 ≤ μ.real {ω |
      famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω ⊂
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω} := by
  obtain ⟨G5, hm5, hp5, hg5⟩ := aware_event (hB := hB) (hnull := hnull) (α := fun _ ↦ 1 / 100000) (κ := κ)
    (hα := fun a ↦ base_adm5 (κ a)) (endq := false) X heX
  obtain ⟨G0, hm0, hp0, hg0⟩ := aware_event (hB := hB) (hnull := hnull) (α := fun _ ↦ 0) (κ := κ)
    (hα := fun a ↦ base_adm0 (κ a)) (endq := false) X heX
  have hsub : ∀ ω ∈ G5 ∩ G0,
      famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω := by
    rintro ω ⟨-, h0⟩ i -
    rw [mem_famAware_base]
    push_cast
    exact (hg0 ω h0 a).1 i
  have hpq (ω : Ω) : X.P ω * X.Q ω = X.bit a ω * X.bit (!a) ω := by
    cases a <;> simp [PairSetup.bit, mul_comm]
  have hstrict : G5 ∩ G0 ∩ {ω | X.P ω * X.Q ω = 0} ⊆ {ω |
      famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω ⊂
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω} := by
    rintro ω ⟨⟨h5, h0⟩, hs⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub ω ⟨h5, h0⟩, fun he ↦ ?_⟩
    have hnb : ¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) := fun h ↦ by
      have h1 : X.P ω * X.Q ω = 1 := by rw [hpq, h.1, h.2]; norm_num
      rw [show X.P ω * X.Q ω = 0 from hs] at h1; norm_num at h1
    obtain ⟨-, -, -, -, -, -, d2⟩ := hg5 ω h5 a
    have h2 : (2 : Fin 3) ∈
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω := by
      rw [mem_famAware_base]; push_cast; exact (hg0 ω h0 a).1 2
    rw [← he, mem_famAware_base] at h2
    push_cast at h2
    linarith [d2 hnb]
  have hall : G5 ∩ G0 ∩ univ ⊆ {ω |
      famAware hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a ω ⊆
        famAware hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a ω} :=
    fun ω hω ↦ hsub ω hω.1
  have m1 := mass_inter_two (μ := μ) univ hm5 hm0 hp5 hp0
  have m2 := mass_inter_two (μ := μ) {ω | X.P ω * X.Q ω = 0} hm5 hm0 hp5 hp0
  rw [probReal_univ] at m1
  rw [(fair_masses hX).2.1] at m2
  exact ⟨m1.trans (measureReal_mono hall), m2.trans (measureReal_mono hstrict)⟩

end
end MindFormal.A705SharedDescriptions
