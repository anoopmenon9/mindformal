import MindFormal.Example.ResponsiveSearch.Native
import MindFormal.Example.ResponsiveSearch.Gain

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The source's native finite returned-stream outcomes, with one common
measurable event paying for every writer, time, mode and response choice. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source error bill, kept separate from the world draw's unshrinking law. -/
def error (χ : ℝ) : ℝ := min 1 (36*Real.exp (-(1/1000000/(2*χ^2))))

/-- SR15--SR16: the original moving mind realizes both possible reach verdicts,
every specified return delay, and strict additive gain increase. -/
theorem delayed_outcomes (χ : ℝ) (hχ : 0 < χ)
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
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) := by
  let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
  obtain ⟨good,hm,hp,hg⟩ := finite_event χ hχ (1/4) (4/5) le_rfl G hG
    (fun b ↦ delayedSelect delay false b) (fun b ↦ delayedSelect_measurable delay false b)
    draw hd
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨hgood,hcert⟩ := hg ω hω
  let R := E.supportHistory ω
  have hs : R.state 0 = (start (4/5)).val := actual_start χ hχ _ _ G hG _ ω
  have hdata : R.data = (mind χ).drift := rfl
  have hb : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5) (R.state t) :=
    fun t ht ↦ (hcert t ht).1
  have hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000 :=
    fun t ht c ↦ ((hcert t ht).2 c).le
  have hi (t : ℝ) (ht : 0 ≤ t) : R.input t =
      presentation (if delay ≤ t then if draw ω then 1 else 2 else 0) :=
    delayed_input χ hχ G hG delay (by linarith [hdly.1]) false draw hd ω hgood t ht
  have hu : ∀ t ∈ Icc (0:ℝ) 1, R.input t ∈ inputRange := by
    intro t ht; rw [hi t ht.1]; exact presentation_mem _
  have hzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hz : R.input t 0 = 0) :
      R.target 0 t ≤ 1/100 := by
    obtain ⟨hx,hr,hW,_⟩ := box_coefficients (4/5) _ (hb t ht)
    have hh := zero_target χ (1/4) _ hx hr hW (R.input t) (R.pulse t) (hu t ht)
      (R.pulse_mem t) 0 hz
    simpa only [PhysicalGlobalData.target,hdata,mind,EquationInstance.drift,
      RationalMind.toInstance,data,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hh
  have huseful (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hz : R.input t 0 = 4) :
      457/785 ≤ R.target 0 t := by
    obtain ⟨hx,hr,hW,_⟩ := box_coefficients (4/5) _ (hb t ht)
    have hh := useful_target χ (1/4) _ hx hr hW (R.input t) (R.pulse t) (hu t ht)
      (R.pulse_mem t) 0 hz
    simpa only [PhysicalGlobalData.target,hdata,mind,EquationInstance.drift,
      RationalMind.toInstance,data,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hh
  refine ⟨hgood,first_act χ hχ G hG _ ω 1,first_focus χ hχ G hG _ ω 1,
    fun t ht ↦ hi t ht.1,?_,?_,?_,?_⟩
  · intro t ht
    by_cases hret : draw ω = true ∧ delay ≤ t
    · have hu4 : R.input t 0 = 4 := by rw [hi t ht.1]; simp [hret.1,hret.2,presentation]
      have hh := huseful t ht hu4
      exact ⟨fun _ ↦ hret,fun _ ↦ by linarith⟩
    · have hu0 : R.input t 0 = 0 := by
        rw [hi t ht.1]
        by_cases htime : delay ≤ t <;> simp_all [presentation]
      have hh := hzero t ht hu0
      exact ⟨fun hh' ↦ False.elim (by linarith),fun hh' ↦ False.elim (hret hh')⟩
  · intro hdraw t ht
    apply no_hit_prefix R (4/5) hs hn t ht
    intro s hst
    apply hzero s ⟨hst.1,hst.2.trans ht.2⟩
    rw [hi s hst.1]
    by_cases htime : delay ≤ s <;> simp [hdraw,htime,presentation]
  · intro hdraw
    apply useful_hit R χ (1/4) hdata hn
    intro s hs'
    have hret : delay ≤ s := hdly.2.trans hs'.1
    have hh := huseful s ⟨by linarith [hs'.1],hs'.2⟩ (by
      rw [hi s (by linarith [hs'.1])]; simp [hdraw,hret,presentation])
    linarith
  · refine ⟨?_,hb,hn⟩
    have htime : delay ∈ Icc (0:ℝ) 1 := ⟨by linarith [hdly.1],by linarith [hdly.2]⟩
    obtain ⟨hx,hr,_,_⟩ := box_coefficients (4/5) _ (hb delay htime)
    exact additive_gain χ (1/4) (R.state delay) hx hr
      (values_refined R χ (1/4) (4/5) hdata hs hb hn hu delay htime) (draw ω)

end
end MindFormal.ResponsiveSearch
