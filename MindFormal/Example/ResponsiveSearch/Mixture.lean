import MindFormal.Example.ResponsiveSearch.Complete

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Full active returned-stream mixture, keeping its declared nontrivial law. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- SR15--SR16, including the complete native event, probability error and
nontrivial limiting law for every fixed declared response mass. No path,
winner, closure, coefficient margin or outcome probability is supplied. -/
theorem active_mixture (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw)
    (hπ : G.μ.real {ω | draw ω = true} ∈ Ioo (0:ℝ) 1) :
    G.μ.real {ω | draw ω = true} ≠ 0 ∧ G.μ.real {ω | draw ω = true} ≠ 1 ∧
    Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit
      (experiment χ χ.property (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (G.μ.real {ω | draw ω = true})) ∧
    (∀ χ (hχ : 0 < χ),
      |G.μ.real (hit (experiment χ hχ (1/4) (4/5) G hG
        (delayedWorld χ G delay false draw hd)))-G.μ.real {ω | draw ω = true}| ≤ error χ) ∧
    ∀ χ (hχ : 0 < χ),
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
        E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (E.supportHistory ω).input t =
            presentation (if delay ≤ t then if draw ω then 1 else 2 else 0)) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (1/5 < (E.supportHistory ω).target 0 t ↔ draw ω = true ∧ delay ≤ t)) ∧
        (draw ω = false → ∀ t ∈ Icc (0:ℝ) 1,
          mindActivity ((E.supportHistory ω).state t) 0 ≤ 24/1000) ∧
        (draw ω = true → 22/100 < mindActivity ((E.supportHistory ω).state 1) 0) ∧
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation 0) ((E.supportHistory ω).state delay) t b|) <
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation (if draw ω then 1 else 2)) ((E.supportHistory ω).state delay) t b|) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
            ((E.supportHistory ω).state t)) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) ∧
        (delay = 1/4 → draw ω = true →
          30/100 < mindActivity ((E.supportHistory ω).state 1) 0) := by
  refine ⟨ne_of_gt hπ.1,ne_of_lt hπ.2,probability_limit G hG delay hdly draw hd,
    fun χ hχ ↦ probability_comparison χ hχ G hG delay hdly draw hd,?_⟩
  exact fun χ hχ ↦ complete_delayed χ hχ G hG delay hdly draw hd

end
end MindFormal.ResponsiveSearch
