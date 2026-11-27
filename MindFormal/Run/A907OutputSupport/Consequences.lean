import MindFormal.Run.A907OutputSupport.Cylinders
import MindFormal.Tools.A907OutputSupport.Decoder
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The two consequences of native output support. A sequential decoder of
the action stream, read as labels or as labels in open time cells, cannot be
zero-error and almost surely halting in two answer worlds of one mind. And
for any event of the member's action record, eight corner worlds with every
proper effect zero have no unit third-order effect of either sign: silence
has positive probability in the base and top corners. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators

universe uZ uΩ

section Decoder
variable {A J : Type*} [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
  {ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
  {ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁)}
  {B₀ : J → ℝ≥0 → Ω₀ → ℝ} {B₁ : J → ℝ≥0 → Ω₁ → ℝ}
  {hB₀ : BrownianFiltration μ₀ ℱ₀ B₀} {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁}

/-- **No exact stream decoder.** Two answer worlds of one mind, both at
the Scope; letters read a slot as its label with its time in an open cell,
and one slot reads as at most one letter. No decoder halts almost surely
with answer `b` in world 0 and with a different answer `b'` in world 1. -/
theorem no_exact_stream_decoder
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : OutputScope E₀ a) (S₁ : OutputScope E₁ a)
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
      (fun l h ↦ cylinder_transfer E₀ E₁ a S₁ hmind lab cell hopen hr l h) decode hb h₀ h₁
  · exact no_exact_decoder (μ₀ := μ₁) (μ₁ := μ₀) (StreamPrefix E₁.observed a lab cell)
      (StreamPrefix E₀.observed a lab cell)
      (fun ω l l' h h' ↦ streamPrefix_coherent E₀.observed a hread h h')
      (fun l h ↦ cylinder_transfer E₁ E₀ a S₀ hmind.symm lab cell hopen hr l h) decode
      (Ne.symm hb) h₁ h₀

/-- The label-word instrument: every letter is a label, read at any time. -/
theorem no_exact_label_decoder
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : OutputScope E₀ a) (S₁ : OutputScope E₁ a)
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
    (S₀ : OutputScope E₀ a) (S₁ : OutputScope E₁ a)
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
theorem silence_event_pos (W : NativeWorld.{uΩ} A J N n V Λ) (a : A) (S : OutputScope W.E a)
    (H : ℝ≥0) (D : Set (FiniteActionHistory (Fin (N a)))) (h : FiniteActionHistory (Fin (N a)))
    (hDh : h ∈ D) (hh : ∀ k, h.val k = emptyActionSlot (Fin (N a))) :
    0 < (W.μ {ω | (W.E.observed.records H ω a false).val ∈ D}).toReal := by
  have hs := S.silence H
  have hsub : {ω | ∀ k, (W.E.observed.records H ω a false).val.val k =
      emptyActionSlot (Fin (N a))} ⊆ {ω | (W.E.observed.records H ω a false).val ∈ D} :=
    fun ω hω ↦ by
      have he : (W.E.observed.records H ω a false).val = h :=
        Subtype.ext (funext fun k ↦ (hω k).trans (hh k).symm)
      rw [mem_ofPred_eq, he]
      exact hDh
  exact ENNReal.toReal_pos (ne_of_gt (hs.trans_le (measure_mono hsub))) (measure_ne_top _ _)

/-- An event of the action record that fails on silence has probability below one. -/
theorem silence_event_lt (W : NativeWorld.{uΩ} A J N n V Λ) (a : A) (S : OutputScope W.E a)
    (H : ℝ≥0) (D : Set (FiniteActionHistory (Fin (N a))))
    (hD : ∀ h ∈ D, ∃ k, h.val k ≠ emptyActionSlot (Fin (N a))) :
    (W.μ {ω | (W.E.observed.records H ω a false).val ∈ D}).toReal < 1 := by
  have hs := S.silence H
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
    (S₀ : OutputScope (W 0).E a) (S₇ : OutputScope (W 7).E a) (H : ℝ≥0)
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
end MindFormal.A907OutputSupport
