import MindFormal.Run.A920UnfilteredScope.Support
import MindFormal.Run.A907OutputSupport.Consequences
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The two consequences, from native word support alone. A sequential decoder of
the action stream, read as labels or as labels in open time cells, cannot be
zero-error and almost surely halting in two answer worlds of one mind. And for any
event of the member's action record, eight corner worlds with every proper effect
zero have no unit third-order effect of either sign. -/

namespace MindFormal.A920UnfilteredScope
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open A907OutputSupport (StreamPrefix streamPrefix_coherent slot_gap slot_release slot_output
  chain_gap release_dichotomy exists_pos_le_all wordCell silence_measurable NativeWorld Halts
  no_exact_decoder cube_unit_excluded)
open scoped NNReal BigOperators

universe uΩ

section Silence
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}

/-- Silence to any horizon has positive probability. -/
theorem silence_of_support (S : WordSupport E a) (H : ℝ≥0) :
    0 < μ {ω | ∀ k, (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a))} := by
  have h := S H 0 Fin.elim0 (fun k ↦ k.elim0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
  refine h.trans_le (measure_mono fun ω hω k ↦ ?_)
  exact hω.2 k (Nat.zero_le k)

end Silence

section Transfer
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
when world 1 has native word support, has the same acting mind, and its start
release is early with positive probability whenever world 0's is. -/
theorem support_cylinder_transfer (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₁ : WordSupport E₁ a) (hmind : E₀.observed.member a = E₁.observed.member a)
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
  have hpos := S₁ H₁ l.length (fun k ↦ lab l[(k : ℕ)]) hword L U s hLs hsU hsH
    hsep₁ (fun k hk ↦ by rw [hs0 k hk]; exact hq1)
  refine hpos.trans_le (measure_mono fun ω hω ↦ ⟨H₁, fun k hk ↦ ?_⟩)
  obtain ⟨t, ht, he⟩ := hω.1 ⟨k, hk⟩
  exact ⟨t, hcell ⟨k, hk⟩ ht, he⟩


end Transfer

section Decoder
variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
  {ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
  {ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁)}
  {B₀ : J → ℝ≥0 → Ω₀ → ℝ} {B₁ : J → ℝ≥0 → Ω₁ → ℝ}
  {hB₀ : BrownianFiltration μ₀ ℱ₀ B₀} {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁}

/-- **No exact stream decoder.** Two answer worlds of one mind, both with
native word support; letters read a slot as its label with its time in an open cell,
and one slot reads as at most one letter. No decoder halts almost surely
with answer `b` in world 0 and with a different answer `b'` in world 1. -/
theorem no_exact_stream_decoder
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : WordSupport E₀ a) (S₁ : WordSupport E₁ a)
    (hmind : E₀.observed.member a = E₁.observed.member a)
    {X : Type*} [Countable X] (lab : X → Fin (N a)) (cell : X → Set ℝ)
    (hopen : ∀ x, IsOpen (cell x))
    (hread : ∀ x y t, lab x = lab y → t ∈ cell x → t ∈ cell y → x = y)
    (decode : List X → Option Bool) {b b' : Bool} (hb : b ≠ b') :
    ¬((∀ᵐ ω ∂μ₀, ∃ l, StreamPrefix E₀.observed a lab cell ω l ∧ Halts decode l b) ∧
      ∀ᵐ ω ∂μ₁, ∃ l, StreamPrefix E₁.observed a lab cell ω l ∧ Halts decode l b') := by
  rintro ⟨h₀, h₁⟩
  rcases release_dichotomy μ₀ μ₁ (fun ω ↦ ((E₀.observed.release a ω false : ℝ≥0) : ℝ))
    (fun ω ↦ ((E₁.observed.release a ω false : ℝ≥0) : ℝ)) with hr | hr
  · exact no_exact_decoder (μ₀ := μ₀) (μ₁ := μ₁) (StreamPrefix E₀.observed a lab cell)
      (StreamPrefix E₁.observed a lab cell)
      (fun ω l l' h h' ↦ streamPrefix_coherent E₁.observed a hread h h')
      (fun l h ↦ support_cylinder_transfer E₀ E₁ a S₁ hmind lab cell hopen hr l h) decode hb h₀ h₁
  · exact no_exact_decoder (μ₀ := μ₁) (μ₁ := μ₀) (StreamPrefix E₁.observed a lab cell)
      (StreamPrefix E₀.observed a lab cell)
      (fun ω l l' h h' ↦ streamPrefix_coherent E₀.observed a hread h h')
      (fun l h ↦ support_cylinder_transfer E₁ E₀ a S₀ hmind.symm lab cell hopen hr l h) decode
      (Ne.symm hb) h₁ h₀

/-- The label-word instrument: every letter is a label, read at any time. -/
theorem no_exact_label_decoder
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : WordSupport E₀ a) (S₁ : WordSupport E₁ a)
    (hmind : E₀.observed.member a = E₁.observed.member a)
    (decode : List (Fin (N a)) → Option Bool) {b b' : Bool} (hb : b ≠ b') :
    ¬((∀ᵐ ω ∂μ₀, ∃ l, StreamPrefix E₀.observed a id (fun _ ↦ univ) ω l ∧ Halts decode l b) ∧
      ∀ᵐ ω ∂μ₁, ∃ l, StreamPrefix E₁.observed a id (fun _ ↦ univ) ω l ∧ Halts decode l b') :=
  no_exact_stream_decoder E₀ E₁ a S₀ S₁ hmind id (fun _ ↦ univ) (fun _ ↦ isOpen_univ)
    (fun _ _ _ h _ _ ↦ h) decode hb

/-- The robust quantized-cell instrument: a letter is a label with the index of
the open, pairwise disjoint time cell holding its time. -/
theorem no_exact_cell_decoder
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : WordSupport E₀ a) (S₁ : WordSupport E₁ a)
    (hmind : E₀.observed.member a = E₁.observed.member a)
    {ι : Type*} [Countable ι] (Q : ι → Set ℝ) (hQ : ∀ i, IsOpen (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    (decode : List (Fin (N a) × ι) → Option Bool) {b b' : Bool} (hb : b ≠ b') :
    ¬((∀ᵐ ω ∂μ₀, ∃ l, StreamPrefix E₀.observed a Prod.fst (fun x ↦ Q x.2) ω l ∧
        Halts decode l b) ∧
      ∀ᵐ ω ∂μ₁, ∃ l, StreamPrefix E₁.observed a Prod.fst (fun x ↦ Q x.2) ω l ∧
        Halts decode l b') := by
  refine no_exact_stream_decoder E₀ E₁ a S₀ S₁ hmind Prod.fst (fun x ↦ Q x.2)
    (fun x ↦ hQ x.2) (fun x y t h hx hy ↦ ?_) decode hb
  refine Prod.ext h ?_
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hx hy

end Decoder

section Cube
variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- An event of the action record that holds on silence has positive probability. -/
theorem silence_event_pos (W : NativeWorld.{uΩ} A J N n V Λ) (a : A) (S : WordSupport W.E a)
    (H : ℝ≥0) (D : Set (FiniteActionHistory (Fin (N a)))) (h : FiniteActionHistory (Fin (N a)))
    (hDh : h ∈ D) (hh : ∀ k, h.val k = emptyActionSlot (Fin (N a))) :
    0 < (W.μ {ω | (W.E.observed.records H ω a false).val ∈ D}).toReal := by
  have hs := silence_of_support S H
  have hsub : {ω | ∀ k, (W.E.observed.records H ω a false).val.val k =
      emptyActionSlot (Fin (N a))} ⊆ {ω | (W.E.observed.records H ω a false).val ∈ D} :=
    fun ω hω ↦ by
      have he : (W.E.observed.records H ω a false).val = h :=
        Subtype.ext (funext fun k ↦ (hω k).trans (hh k).symm)
      rw [mem_ofPred_eq, he]
      exact hDh
  exact ENNReal.toReal_pos (ne_of_gt (hs.trans_le (measure_mono hsub))) (measure_ne_top _ _)

/-- An event of the action record that fails on silence has probability below one. -/
theorem silence_event_lt (W : NativeWorld.{uΩ} A J N n V Λ) (a : A) (S : WordSupport W.E a)
    (H : ℝ≥0) (D : Set (FiniteActionHistory (Fin (N a))))
    (hD : ∀ h ∈ D, ∃ k, h.val k ≠ emptyActionSlot (Fin (N a))) :
    (W.μ {ω | (W.E.observed.records H ω a false).val ∈ D}).toReal < 1 := by
  have hs := silence_of_support S H
  have hm := silence_measurable W.E a H
  have hsub : {ω | (W.E.observed.records H ω a false).val ∈ D} ⊆
      {ω | ∀ k, (W.E.observed.records H ω a false).val.val k =
        emptyActionSlot (Fin (N a))}ᶜ := fun ω hω hsil ↦ by
    obtain ⟨k, hk⟩ := hD _ hω
    exact hk (hsil k)
  have hlt : W.μ {ω | (W.E.observed.records H ω a false).val ∈ D} < 1 :=
    calc _ ≤ _ := measure_mono hsub
      _ = 1 - _ := prob_compl_eq_one_sub hm
      _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hs)
  have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  simpa using this

/-- **No unit three-source effect.** Eight corner worlds; any event of member
`a`'s action record at horizon `H`; every proper effect zero. With the base and
top corners at the Scope, the third-order effect is neither `1` nor `-1`. -/
theorem unit_cube_excluded (W : Fin 8 → NativeWorld.{uΩ} A J N n V Λ) (a : A)
    (S₀ : WordSupport (W 0).E a) (S₇ : WordSupport (W 7).E a) (H : ℝ≥0)
    (D : Set (FiniteActionHistory (Fin (N a)))) :
    let p : Fin 8 → ℝ := fun j ↦
      ((W j).μ {ω | ((W j).E.observed.records H ω a false).val ∈ D}).toReal
    p 1 - p 0 = 0 → p 2 - p 0 = 0 → p 4 - p 0 = 0 →
      p 3 - p 1 - p 2 + p 0 = 0 → p 5 - p 1 - p 4 + p 0 = 0 → p 6 - p 2 - p 4 + p 0 = 0 →
        p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ 1 ∧
          p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ -1 := by
  intro p h1 h2 h4 h3 h5 h6
  have hrange : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩
  refine cube_unit_excluded p hrange ?_ h1 h2 h4 h3 h5 h6
  by_cases hD : ∃ h ∈ D, ∀ k, h.val k = emptyActionSlot (Fin (N a))
  · obtain ⟨h, hDh, hh⟩ := hD
    exact Or.inl ⟨silence_event_pos (W 0) a S₀ H D h hDh hh,
      silence_event_pos (W 7) a S₇ H D h hDh hh⟩
  · push Not at hD
    exact Or.inr ⟨silence_event_lt (W 0) a S₀ H D hD, silence_event_lt (W 7) a S₇ H D hD⟩

end Cube

end
end MindFormal.A920UnfilteredScope
