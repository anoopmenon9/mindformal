import MindFormal.Example.ResponsiveSearch.Native
import MindFormal.Example.ResponsiveSearch.Paths

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Native IV/V continue throughout the returned-stream certificate. The
focus winner may change; the run always uses its current eligible maximum. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The output remains strictly eligible after the first act, under every reply. -/
theorem output_persists (χ : ℝ) (hχ : 0 < χ)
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
    ∀ t ∈ Icc (0:ℝ) 1,
      29/100 < mindActivity ((E.supportHistory ω).state t) 1 ∧
      ∀ c, 27/100 < (E.supportHistory ω).reads.scores c ((E.supportHistory ω).realPath t) 1 := by
  dsimp only
  let E := experiment χ hχ (1/4) (4/5) G hG W
  let R := E.supportHistory ω
  have hs : R.state 0 = (start (4/5)).val := actual_start χ hχ _ _ G hG _ ω
  have hd : R.data = (mind χ).drift := rfl
  intro t ht
  have hx := activity_lower R χ (1/4) (4/5) hd hs hn t ht 1
  have hx0 : mindActivity (start (4/5)).val 1 = (4/5:ℝ) := by
    norm_num [start,mindActivity]
  rw [hx0] at hx
  have he : Real.exp (-1:ℝ) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have hx' : 29/100 < mindActivity (R.state t) 1 := by linarith [exp_neg_one_gt]
  refine ⟨hx',?_⟩
  intro c
  rw [actual_score]
  have hv0 := abs_le.mp (values_refined R χ (1/4) (4/5) hd hs hb hn hu t ht 1 0)
  have hv1 := abs_le.mp (values_refined R χ (1/4) (4/5) hd hs hb hn hu t ht 1 1)
  linarith

/-- The initial output event is followed by native output firing at every release. -/
theorem acts_at_releases (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ (1/4)) G) (ω : Ω)
    (hscore : ∀ t ∈ Icc (0:ℝ) 1,
      27/100 < ((experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω).reads.scores false
        (((experiment χ hχ (1/4) (4/5) G hG W).supportHistory ω).realPath t) 1) :
    let E := experiment χ hχ (1/4) (4/5) G hG W
    ∀ k r, ((E.supportHistory ω).native 1 false).release k = r → r ∈ Icc (0:ℝ) 1 →
      E.supportRecord 1 false k ω = (r,Sum.inl 1) := by
  dsimp only
  let E := experiment χ hχ (1/4) (4/5) G hG W
  intro k r hr hrt
  apply TaskPreparations.act_at_release E ω 1 k r 1 hr hrt.2
  · norm_num [E,experiment,mind,RationalMind.toInstance,data]
  · have hh := hscore r hrt
    have ha : E.mind.reads.actionBar = (1/4:ℝ) := by
      norm_num [E,experiment,mind,RationalMind.toInstance,data]
    rw [ha]
    linarith
  · intro j hj ho
    have he : j = 1 := by simpa [E,experiment,mind,RationalMind.toInstance,data] using ho
    exact False.elim (hj he)

/-- A persistent eligible j makes IV fire at every release, at the actual
maximum over every currently eligible content, with the original tie priority. -/
theorem focus_at_releases (R : PhysicalGlobalData 3 2 Unit Unit)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ R.reads.guards true (R.realPath t) 1)
    (k : ℕ) (r : ℝ) (hr : (R.native 1 true).release k = r) (hrt : r ∈ Icc (0:ℝ) 1) :
    ∃ w, ((R.native 1 true).search k).event = some (r,w) ∧
      0 ≤ R.reads.guards true (R.realPath r) w ∧
      ∀ j, 0 ≤ R.reads.guards true (R.realPath r) j →
        R.reads.scores true (R.realPath r) j ≤ R.reads.scores true (R.realPath r) w := by
  obtain ⟨t,w,he,ht⟩ := native_qualified_by ((R.native 1 true).search k)
    ⟨hr.le,hrt.2⟩ 1 (hq r hrt)
  have ha := ((R.native 1 true).search k).attained t w he
  have ht' : t = r := le_antisymm ht (hr ▸ ha.1)
  subst t
  exact ⟨w,he,ha.2.2,((R.native 1 true).search k).maximal r w he⟩

end
end MindFormal.ResponsiveSearch
