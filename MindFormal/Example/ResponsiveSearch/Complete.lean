import MindFormal.Example.ResponsiveSearch.Loss
import MindFormal.Example.ResponsiveSearch.Identification
import MindFormal.Example.ResponsiveSearch.Mechanisms
import MindFormal.Example.ResponsiveSearch.QuarterMargin

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Source outcome certificates including continuing native IV and V. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The full common event pays for every original state coordinate and
retains all continuing native races, with no supplied path or winner. -/
theorem complete_delayed (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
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
  obtain ⟨good,hm,hp,hg⟩ := delayed_outcomes χ hχ G hG delay hdly draw hd
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨hgood,hact,hfocus,hi,hreach,hmiss,hhit,hgain,hb,hn⟩ := hg ω hω
  refine ⟨hgood,hact,hfocus,hi,hreach,hmiss,hhit,hgain,hb,hn,?_⟩
  obtain ⟨hV,hIV⟩ := native_continuation χ hχ G hG _ ω hb hn (fun t ht ↦ by
    rw [hi t ht]
    exact presentation_mem _)
  refine ⟨hV,hIV,?_⟩
  intro hdelay hdraw
  apply quarter_hit_of_input _ χ (1/4) rfl hn (4/5) hb
    (fun t ht ↦ by rw [hi t ht]; exact presentation_mem _)
  intro t ht
  rw [hi t ⟨by linarith [ht.1],ht.2⟩]
  have hdt : delay ≤ t := by rw [hdelay]; exact ht.1
  simp only [ite_eq_left hdt,hdraw,ite_true]
  norm_num [presentation]

/-- The full common event pays for every original state coordinate and
retains all continuing native races, with no supplied path or winner. -/
theorem complete_loss (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment χ hχ (1/4) (4/5) G hG
      (delayedWorld χ G (1/4) true (fun _ ↦ false) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧ ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧
      E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
      E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (E.supportHistory ω).input t = presentation (if t < 1/4 then 1 else 2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (1/5 < (E.supportHistory ω).target 0 t ↔ t < 1/4)) ∧
      ω ∉ hit E ∧
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 2) ((E.supportHistory ω).state (1/4)) t b|) <
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 1) ((E.supportHistory ω).state (1/4)) t b|) ∧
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
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) := by
  obtain ⟨good,hm,hp,hg⟩ := loss_outcomes χ hχ G hG
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨hgood,hact,hfocus,hi,hreach,hmiss,hgain,hb,hn⟩ := hg ω hω
  refine ⟨hgood,hact,hfocus,hi,hreach,hmiss,hgain,hb,hn,?_⟩
  exact native_continuation χ hχ G hG _ ω hb hn (fun t ht ↦ by
    rw [hi t ht]
    exact presentation_mem _)

end
end MindFormal.ResponsiveSearch
