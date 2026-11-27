import MindFormal.Run.A907OutputSupport.Scope
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Cross-world support of stream cylinders. A finite letter word whose
cylinder has positive mass in one world is realized there with times that
leave room: shifted slightly later, its letters stay in their open cells, the
first lies after the start release and the gaps exceed the pause. The same
robust word then has positive mass in any world at the Scope with the same
mind whose start release is early enough with positive probability. Of two
worlds, one's start releases are early enough for the other's. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators

/-- Of two random times, the early ones of one have positive probability in
the other: the sets `{q | 0 < P{f < q}}` are nested. -/
theorem release_dichotomy {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁) (f₀ : Ω₀ → ℝ) (f₁ : Ω₁ → ℝ) :
    (∀ q, 0 < μ₀ {ω | f₀ ω < q} → 0 < μ₁ {ω | f₁ ω < q}) ∨
      (∀ q, 0 < μ₁ {ω | f₁ ω < q} → 0 < μ₀ {ω | f₀ ω < q}) := by
  by_contra h
  push Not at h
  obtain ⟨⟨q, hq0, hq1⟩, ⟨q', hq1', hq0'⟩⟩ := h
  rcases le_total q q' with hle | hle
  · have := hq0.trans_le ((measure_mono fun ω (hω : f₀ ω < q) ↦ hω.trans_le hle).trans hq0')
    exact lt_irrefl _ this
  · have := hq1'.trans_le ((measure_mono fun ω (hω : f₁ ω < q') ↦ hω.trans_le hle).trans hq1)
    exact lt_irrefl _ this

/-- Consecutive gaps of at least `p ≥ 0` give a gap of at least `p` between any two. -/
theorem chain_gap {m : ℕ} {T : Fin m → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hcons : ∀ k (hk : k + 1 < m), T ⟨k, by omega⟩ + p ≤ T ⟨k + 1, hk⟩) :
    ∀ k k' : Fin m, k < k' → T k + p ≤ T k' := by
  intro ⟨k, hk⟩ ⟨k', hk'⟩ hlt
  change k < k' at hlt
  induction k' with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · have h1 := ih (by omega) h
      have h2 := hcons d hk'
      linarith
    · subst h
      exact hcons k hk'

variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
  {ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
  {ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁)}
  {B₀ : J → ℝ≥0 → Ω₀ → ℝ} {B₁ : J → ℝ≥0 → Ω₁ → ℝ}
  {hB₀ : BrownianFiltration μ₀ ℱ₀ B₀} {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁}

/-- **Cross-world cylinder support.** A letter word with open cells whose
stream cylinder has positive mass in world 0 has positive mass in world 1,
when world 1 is at the Scope, has the same acting mind, and its start
release is early with positive probability whenever world 0's is. -/
theorem cylinder_transfer (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₁ : OutputScope E₁ a) (hmind : E₀.observed.member a = E₁.observed.member a)
    {X : Type*} (lab : X → Fin (N a)) (cell : X → Set ℝ) (hopen : ∀ x, IsOpen (cell x))
    (hrel : ∀ q : ℝ, 0 < μ₀ {ω | ((E₀.observed.release a ω false : ℝ≥0) : ℝ) < q} →
      0 < μ₁ {ω | ((E₁.observed.release a ω false : ℝ≥0) : ℝ) < q})
    (l : List X) (h0 : 0 < μ₀ {ω | StreamPrefix E₀.observed a lab cell ω l}) :
    0 < μ₁ {ω | StreamPrefix E₁.observed a lab cell ω l} := by
  classical
  rcases Nat.eq_zero_or_pos l.length with hm | hm
  · have he : {ω | StreamPrefix E₁.observed a lab cell ω l} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨0, fun k hk ↦ absurd hk (by omega)⟩
    rw [he, measure_univ]
    exact one_pos
  have hp : (E₀.observed.member a).pause false = (E₁.observed.member a).pause false := by
    rw [hmind]
  set pause := (E₀.observed.member a).pause false with hpause_def
  have hpause : 0 < pause := E₀.observed.pause_positive a false
  -- admissible first-letter times
  let Adm : ℝ → Prop := fun q ↦ ∃ s L U : Fin l.length → ℝ, (∀ k, L k < s k) ∧
    (∀ k, s k < U k) ∧ (∀ k : Fin l.length, Ioo (L k) (U k) ⊆ cell l[(k : ℕ)]) ∧
    (∀ k k', k < k' → s k + pause < s k') ∧ ∀ k : Fin l.length, (k : ℕ) = 0 → s k = q
  -- each realized word leaves room
  have hA : ∀ ω, StreamPrefix E₀.observed a lab cell ω l →
      ∃ q : ℚ, Adm q ∧ ((E₀.observed.release a ω false : ℝ≥0) : ℝ) < q := by
    rintro ω ⟨H, hH⟩
    choose t ht hslot using hH
    let T : Fin l.length → ℝ := fun k ↦ t k k.2
    have hgap : ∀ k k' : Fin l.length, k < k' → T k + pause ≤ T k' :=
      chain_gap hpause.le fun k hk ↦ slot_gap E₀.observed (hslot k (by omega)) (hslot (k + 1) hk)
    have hrel0 : ((E₀.observed.release a ω false : ℝ≥0) : ℝ) ≤ T ⟨0, hm⟩ :=
      slot_release E₀.observed (hslot 0 hm)
    have hball : ∀ k : Fin l.length, ∃ δ > 0, Metric.ball (T k) δ ⊆ cell l[(k : ℕ)] :=
      fun k ↦ Metric.isOpen_iff.mp (hopen _) _ (ht k k.2)
    choose δk hδk hδb using hball
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all δk hδk
    have hlen : (0 : ℝ) < (l.length : ℝ) + 1 := by positivity
    set ε := δ / (2 * ((l.length : ℝ) + 1)) with hε_def
    have hε : 0 < ε := by positivity
    have hεδ : ε * ((l.length : ℝ) + 1) = δ / 2 := by
      rw [hε_def]
      field_simp
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show T ⟨0, hm⟩ + ε < T ⟨0, hm⟩ + 2 * ε by linarith)
    set θ := (q : ℝ) - T ⟨0, hm⟩ - ε with hθ_def
    have hθ0 : 0 < θ := by linarith
    have hθε : θ < ε := by linarith
    refine ⟨q, ⟨fun k ↦ T k + ((k : ℝ) + 1) * ε + θ, fun k ↦ T k - δ / 2,
      fun k ↦ T k + δ / 2, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k k' hkk ↦ ?_, fun k hk ↦ ?_⟩,
      by linarith⟩
    · have : 0 ≤ ((k : ℝ) + 1) * ε := by positivity
      linarith
    · have hk : (k : ℝ) + 2 ≤ (l.length : ℝ) + 1 := by
        have := k.2
        have : (k : ℕ) + 1 ≤ l.length := this
        exact_mod_cast (by omega : (k : ℕ) + 2 ≤ l.length + 1)
      have : ((k : ℝ) + 2) * ε ≤ ((l.length : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right hk hε.le
      nlinarith
    · intro y hy
      apply hδb k
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hδle k]
    · have h1 := hgap k k' hkk
      have h2 : (1 : ℝ) ≤ (k' : ℝ) - k := by
        have : (k : ℕ) + 1 ≤ k' := hkk
        have : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h3 : ε ≤ ((k' : ℝ) - k) * ε := by nlinarith
      nlinarith
    · have hk0 : k = ⟨0, hm⟩ := Fin.ext hk
      subst hk0
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
  -- one admissible time of positive mass
  have hU : 0 < μ₀ (⋃ q : ℚ, {ω | Adm q ∧ ((E₀.observed.release a ω false : ℝ≥0) : ℝ) < q}) :=
    h0.trans_le (measure_mono fun ω hω ↦ by
      obtain ⟨q, hq, hr⟩ := hA ω hω
      exact mem_iUnion.mpr ⟨q, hq, hr⟩)
  obtain ⟨q, hq⟩ : ∃ q : ℚ,
      0 < μ₀ {ω | Adm q ∧ ((E₀.observed.release a ω false : ℝ≥0) : ℝ) < q} := by
    by_contra hcon
    push Not at hcon
    rw [measure_iUnion_null fun q ↦ le_antisymm (hcon q) bot_le] at hU
    exact lt_irrefl _ hU
  have hAdm : Adm q := by
    by_contra hn
    simp [hn] at hq
  have hq0 : 0 < μ₀ {ω | ((E₀.observed.release a ω false : ℝ≥0) : ℝ) < q} :=
    hq.trans_le (measure_mono fun ω hω ↦ hω.2)
  have hq1 := hrel q hq0
  obtain ⟨s, L, U, hLs, hsU, hcell, hsep, hs0⟩ := hAdm
  -- labels are output contents
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero (ne_of_gt h0)
  obtain ⟨H₀, hH₀⟩ := hω₀
  have hword : ∀ k : Fin l.length,
      (E₁.observed.member a).reads.outputs (lab l[(k : ℕ)]) = true := by
    intro k
    obtain ⟨t, -, he⟩ := hH₀ k k.2
    rw [← hmind]
    exact slot_output E₀.observed he
  -- a horizon after every window
  have hsum : 0 ≤ ∑ k, |s k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (s k)
  set H₁ : ℝ≥0 := (∑ k, |s k| + 1).toNNReal with hH₁
  have hsH : ∀ k, s k < H₁ := by
    intro k
    rw [hH₁, Real.coe_toNNReal _ (by linarith)]
    have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ k)
    linarith [le_abs_self (s k)]
  have hsep₁ : ∀ k k', k < k' → s k + (E₁.observed.member a).pause false < s k' := by
    rw [← hp]
    exact hsep
  have hpos := S₁.word_support H₁ l.length (fun k ↦ lab l[(k : ℕ)]) hword L U s hLs hsU hsH
    hsep₁ (fun k hk ↦ by rw [hs0 k hk]; exact hq1)
  refine hpos.trans_le (measure_mono fun ω hω ↦ ⟨H₁, fun k hk ↦ ?_⟩)
  obtain ⟨t, ht, he⟩ := hω.1 ⟨k, hk⟩
  exact ⟨t, hcell ⟨k, hk⟩ ht, he⟩

end
end MindFormal.A907OutputSupport
