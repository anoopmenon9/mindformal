import MindFormal.Example.A595Carried.CycleNoise
import MindFormal.Example.A595Carried.CycleEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def cycleL : ℝ := fullBoxLipschitz reference.data reference.regular 101 6

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (H : ℝ≥0) (b : ℝ)

/-- A conclusion on the solved full native path, not a hypothesis on a
favorable event. Every nontrace original innovation is charged. -/
structure CertifiedPath (z : Ω) : Prop where
  drivers : ∀ s∈Icc (0:ℝ) H,∀ c : Coord,
    |((experiment B hB ε hε H).supportHistory z).driver s.toNNReal c|≤ b
  original : ∀ t : ℝ≥0,t≤ H → ∀ c : Coord,
    ((experiment B hB ε hε H).supportHistory z).driver t c=
      ∑ j,PageFamily.matrix ε c j*B.brownian j t z
  clocks : ∀ c k,
    (((((experiment B hB ε hε H).supportHistory z).native H c).search k).event)=
      if (k:ℝ)≤ H then some ((k:ℝ),0) else none
  input : ∀ t∈Icc (0:ℝ) H,
    ((experiment B hB ε hε H).supportHistory z).input t=reference.input t
  pulse : ∀ t∈Icc (0:ℝ) H,
    ((experiment B hB ε hε H).supportHistory z).pulse t=heldMode (some 0)
  state : ∀ t∈Icc (0:ℝ) H,
    ‖((experiment B hB ε hε H).supportHistory z).state t-reference.state t‖≤
      2*b*Real.exp (2*cycleL*t)
  values : ∀ t∈Icc (0:ℝ) H,∀ i b',
    |mindValue (((experiment B hB ε hε H).supportHistory z).state t) i b' ()-w b' t|≤ 3*b

theorem cycle_certificate (hH : 0<H) (hb : 0<b) (hbsmall : b≤ 1/1000) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-20*Real.exp (-(b^2/(2*ε^2*(H:ℝ))))≤ B.μ.real good ∧
      ∀ z∈good,CertifiedPath B hB hε H b z := by
  let := B.probability
  have hp : ∀ᵐ z ∂B.μ,z∉bad B hB hε H b → z∈(univ:Set Ω) →
      CertifiedPath B hB hε H b z := by
    filter_upwards [noise_window B hB hε H b hb.le,
      physicalBrownian_good_ae (experiment B hB ε hε H).own.data.toPhysicalNoiseData,
      (experiment B hB ε hε H).ownPath_constant (constantNoise ε)] with z hn hz hraw hnobad _
    let G := (experiment B hB ε hε H).supportHistory z
    have noise := hn hnobad
    have hd : G.data=reference.data := actual_data B hB hε H z
    have hr : G.reads=reference.reads := actual_reads B hB hε H z
    have hi : G.state 0=initial.val := actual_initial B hB hε H z
    have hu := actual_input_bounds B hB hε H z hz
    have hinput := fun t ht ↦ actual_input_eq B hB hε H z hz (t:=t) ht
    have hsecond (s : ℝ) (hs : s∈Icc (0:ℝ) H) : G.input s 1=100 := by
      rw [hinput s hs,reference_input_second]
    have hfocus (k : ℕ) (hk : (k:ℝ)≤ H) :
        ((G.native H true).search k).event=some ((k:ℝ),0) :=
      noisy_focuses G hd hr hi (actual_pause B hB hε H z true) hu hb.le hbsmall noise hsecond k hk
    refine ⟨noise,?_,?_,hinput,?_,?_,?_⟩
    · intro t ht c
      rw [(experiment B hB ε hε H).own_driver_eq hz,hraw t (by
        simpa [experiment,episodeExperiment,EpisodeCalendar.boundary] using ht)]
      rfl
    · intro c k
      by_cases hk : (k:ℝ)≤ H
      · rw [ite_eq_left hk]
        cases c
        · exact actual_actions B hB hε H z H k hk
        · exact hfocus k hk
      · rw [ite_eq_right hk]
        cases he : ((G.native H c).search k).event with
        | none => rfl
        | some p =>
          have hl := native_event_time_lower (G.native H c) k p.1 p.2 he
          have ht := ((G.native H c).search k).attained p.1 p.2 he
          have hpause : G.pause c=1 := actual_pause B hB hε H z c
          rw [hpause,mul_one] at hl
          exact False.elim (hk (hl.trans ht.2.1))
    · exact fun t ht ↦ noisy_pulse G hd hr hi (actual_pause B hB hε H z true) hu
        hb.le hbsmall noise hsecond ht
    · intro t ht
      have he := noisy_full_error G hd hr hi (actual_pause B hB hε H z true) hu
        hb.le hbsmall noise hinput ht
      simpa only [hd,cycleL] using he
    · exact fun t ht i b' ↦ noisy_value_error G hd hi hu hb.le hbsmall noise hinput ht i b'
  have h := Page.certified_event B.μ (bad B hB hε H b) univ
    (CertifiedPath B hB hε H b) (noise_price B hB hε H b hH hb)
    (ε:=0) (by simp) hp
  simpa only [sub_zero] using h

end
end MindFormal.A595Carried.Cycle
