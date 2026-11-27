import MindFormal.Example.ResponsiveSearch.Continuation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Continuing native IV and V on the source certificate. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- All later output releases fire, and every later focus release selects
the actual eligible maximum. The two writers and both value rates remain in
the original experiment whose state is used in these guards. -/
theorem native_continuation (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ (1/4)) G) (ω : Ω)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
        (((experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c,
      |((experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω).driver t.toNNReal c| ≤ 1/1000)
    (hu : ∀ t ∈ Icc (0:ℝ) 1,
      ((experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω).input t ∈ inputRange) :
    let E := experiment χ hχ (1/4) (4/5) G hG W
    let R := E.supportHistory ω
    (∀ k r, (R.native 1 false).release k = r → r ∈ Icc (0:ℝ) 1 →
      E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
    (∀ k r, (R.native 1 true).release k = r → r ∈ Icc (0:ℝ) 1 →
      ∃ w, ((R.native 1 true).search k).event = some (r,w) ∧
        0 ≤ R.reads.guards true (R.realPath r) w ∧
        ∀ j, 0 ≤ R.reads.guards true (R.realPath r) j →
          R.reads.scores true (R.realPath r) j ≤ R.reads.scores true (R.realPath r) w) := by
  dsimp only
  let R := (experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω
  have hp := output_persists χ hχ G hG W ω hb hn hu
  refine ⟨acts_at_releases χ hχ G hG W ω (fun t ht ↦ (hp t ht).2 false),?_⟩
  intro k r hr hrt
  apply focus_at_releases R _ k r hr hrt
  intro t ht
  change 0 ≤ min (mindActivity (R.state t) 1-((1/5:ℚ):ℝ))
    (R.reads.scores true (R.realPath t) 1-((1/4:ℚ):ℝ))
  rw [le_min_iff]
  have hh := hp t ht
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  constructor <;> linarith [hh.1,hh.2 true]

end
end MindFormal.ResponsiveSearch
