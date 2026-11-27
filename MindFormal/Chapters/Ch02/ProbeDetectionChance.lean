import MindFormal.Chapters.Ch02.ProbeTraceBounds
import MindFormal.Run.TraceWindowBounds
import MindFormal.Tools.Moments
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- Conditioning on a correct first name charges the same common good
event. Neither a new trial nor independence of its two reports is used. -/
theorem probe_conditional_detection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good correct hit : Set Ω)
    (hg : MeasurableSet good) (hc : MeasurableSet correct) (hh : MeasurableSet hit)
    {ε : ℝ} (hε : ε < 1) (hm : 1-ε ≤ μ.real good) (hcorrect : good ⊆ correct)
    (later : Bool) (hanswer : ∀ ω ∈ good, (ω ∈ hit ↔ later=true)) :
    1-ε ≤ μ.real correct ∧ 0 < μ.real correct ∧
    (cond μ correct).real goodᶜ ≤ ε/(1-ε) ∧
    (later=true → 1-ε/(1-ε) ≤ (cond μ correct).real hit) ∧
    (later=false → (cond μ correct).real hit ≤ ε/(1-ε)) := by
  have hmass := hm.trans (measureReal_mono hcorrect)
  have hp : 0 < μ.real correct := by linarith
  have hne : μ correct ≠ 0 := by
    intro hz
    have hh0 : μ.real correct=0 := by simp [Measure.real,hz]
    linarith
  have := cond_isProbabilityMeasure (μ := μ) hne
  have hε0 : 0 ≤ ε := by
    have hu : μ.real good ≤ 1 := by simp
    linarith
  have hb : μ.real goodᶜ ≤ ε := by
    have ht := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hbC := live_cond_failure_of_good_subset μ correct good hc hg hp hcorrect hb
  have heq : ε ≤ ε/(1-ε) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  refine ⟨hmass,hp,hbC.trans heq,?_,?_⟩
  · intro hl
    have hs : hitᶜ ⊆ goodᶜ := by
      intro ω hω hgω
      exact hω ((hanswer ω hgω).mpr hl)
    have hc' := probReal_add_probReal_compl (μ := cond μ correct) hh
    have hb' := (measureReal_mono hs).trans (hbC.trans heq)
    linarith
  · intro hl
    apply (measureReal_mono (show hit ⊆ goodᶜ from ?_)).trans (hbC.trans heq)
    intro ω hω hgω
    have h := (hanswer ω hgω).mp hω
    simp [hl] at h

theorem probe_conditional_gap {εL εH qL qH : ℝ}
    (_hL0 : 0 ≤ εL) (_hH0 : 0 ≤ εH) (hL : εL < 1/3) (hH : εH < 1/3)
    (hlo : qL ≤ εL/(1-εL)) (hhi : 1-εH/(1-εH) ≤ qH) : qL < qH := by
  have heL : εL/(1-εL) < 1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have heH : εH/(1-εH) < 1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

end
end MindFormal
