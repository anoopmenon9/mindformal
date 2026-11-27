import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! A sequential decoder reads a stream of letters and halts at the first
prefix it decodes. If every halting prefix of positive mass in one answer
world keeps positive mass in the other, the decoder cannot be zero-error and
almost surely halting in both. Separately, the probability-cube algebra: with
every proper effect zero the third-order effect is the top corner minus the
base corner. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory

/-- The decoder halts on the word `l` with answer `b`: `l` is the first
prefix it decodes. -/
def Halts {X : Type*} (decode : List X → Option Bool) (l : List X) (b : Bool) : Prop :=
  decode l = some b ∧ ∀ l', l' <+: l → l' ≠ l → decode l' = none

theorem halts_coherent {X : Type*} {decode : List X → Option Bool} {l l' : List X} {b b' : Bool}
    (h : Halts decode l b) (h' : Halts decode l' b') (hc : l <+: l' ∨ l' <+: l) : b = b' := by
  by_cases he : l = l'
  · subst he
    have := h.1.symm.trans h'.1
    simpa using this
  · rcases hc with hp | hp
    · have := h'.2 l hp he
      rw [h.1] at this
      simp at this
    · have := h.2 l' hp (Ne.symm he)
      rw [h'.1] at this
      simp at this

/-- **No exact decoder.** A countable letter stream; the halting prefixes
of positive mass in world 0 keep positive mass in world 1; the prefixes
of one outcome of world 1 are nested. Then no decoder answers `b` almost
surely in world 0 and a different `b'` almost surely in world 1. -/
theorem no_exact_decoder {Ω₀ Ω₁ X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [Countable X] {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀]
    (P₀ : Ω₀ → List X → Prop) (P₁ : Ω₁ → List X → Prop)
    (hcoh : ∀ ω l l', P₁ ω l → P₁ ω l' → l <+: l' ∨ l' <+: l)
    (htr : ∀ l, 0 < μ₀ {ω | P₀ ω l} → 0 < μ₁ {ω | P₁ ω l})
    (decode : List X → Option Bool) {b b' : Bool} (hb : b ≠ b')
    (h₀ : ∀ᵐ ω ∂μ₀, ∃ l, P₀ ω l ∧ Halts decode l b)
    (h₁ : ∀ᵐ ω ∂μ₁, ∃ l, P₁ ω l ∧ Halts decode l b') : False := by
  obtain ⟨l, hl, hpos⟩ : ∃ l, Halts decode l b ∧ 0 < μ₀ {ω | P₀ ω l} := by
    by_contra hcon
    push Not at hcon
    have hnull : μ₀ (⋃ l : List X, {ω | Halts decode l b ∧ P₀ ω l}) = 0 :=
      measure_iUnion_null fun l ↦ by
        by_cases hl : Halts decode l b
        · exact measure_mono_null (fun ω hω ↦ hω.2) (le_antisymm (hcon l hl) bot_le)
        · simp [hl]
    have hrest : μ₀ {ω | ¬∃ l, P₀ ω l ∧ Halts decode l b} = 0 := ae_iff.mp h₀
    have huniv : μ₀ univ = 0 := by
      refine measure_mono_null (fun ω _ ↦ ?_) (measure_union_null hnull hrest)
      by_cases hω : ∃ l, P₀ ω l ∧ Halts decode l b
      · obtain ⟨l, hP, hH⟩ := hω
        exact Or.inl (mem_iUnion.mpr ⟨l, hH, hP⟩)
      · exact Or.inr hω
    simp at huniv
  have hpos1 := htr l hpos
  have hnull1 : μ₁ {ω | ¬∃ l', P₁ ω l' ∧ Halts decode l' b'} = 0 := ae_iff.mp h₁
  have hsub : {ω | P₁ ω l} ⊆ {ω | ¬∃ l', P₁ ω l' ∧ Halts decode l' b'} := by
    rintro ω hω ⟨l', hP', hH'⟩
    exact hb (halts_coherent hl hH' (hcoh ω l l' hω hP'))
  exact (ne_of_gt hpos1) (measure_mono_null hsub hnull1)

/-- **The cube algebra.** Eight probabilities with every proper effect zero;
the base and top corners both positive or both below one. The third-order
effect is then neither `1` nor `-1`. -/
theorem cube_unit_excluded (p : Fin 8 → ℝ) (hrange : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hside : (0 < p 0 ∧ 0 < p 7) ∨ (p 0 < 1 ∧ p 7 < 1))
    (h1 : p 1 - p 0 = 0) (h2 : p 2 - p 0 = 0) (h4 : p 4 - p 0 = 0)
    (h3 : p 3 - p 1 - p 2 + p 0 = 0) (h5 : p 5 - p 1 - p 4 + p 0 = 0)
    (h6 : p 6 - p 2 - p 4 + p 0 = 0) :
    p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ 1 ∧
      p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ -1 := by
  have r0 := hrange 0
  have r7 := hrange 7
  constructor <;> intro h <;> rcases hside with ⟨h0, h7⟩ | ⟨h0, h7⟩ <;> linarith

end
end MindFormal.A907OutputSupport
