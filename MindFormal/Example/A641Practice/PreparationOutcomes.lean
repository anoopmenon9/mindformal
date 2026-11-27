import MindFormal.Example.A641Practice.PreparationRace
import MindFormal.Run.ReadinessAnswer
import MindFormal.Tools.A640Settings.NoiseChoice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

def instrument : Readiness.Instrument 6 := {(2,3,3)}

theorem noise_choice {b p upper : ℝ} (hb : 0 < b) (hp : 0 < p) (hu : 0 < upper) :
    ∃ noise,0 < noise ∧ noise < upper ∧ 108*Real.exp (-(b^2/(3*noise^2))) < p := by
  obtain ⟨d,hd,hprice⟩ := A640Settings.positive_noise_choice hb
    (by norm_num : (0:ℝ) < 3/2) (mul_pos hp (by norm_num : (0:ℝ)<2/3))
  rw [show 2*d^2*(3/2)=3*d^2 by ring] at hprice
  let noise := min d upper/2
  have hn : 0 < noise := half_pos (lt_min hd hu)
  have hnd : noise ≤ d := by dsimp only [noise];linarith [min_le_left d upper]
  have hnu : noise < upper := by dsimp only [noise];linarith [min_le_right d upper]
  have hq : b^2/(3*d^2) ≤ b^2/(3*noise^2) :=
    div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) (by nlinarith)
  have he := Real.exp_le_exp.mpr (neg_le_neg hq)
  refine ⟨noise,hn,hnu,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤108)]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
  (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool)

theorem answer_on_corridor {z : Ω}
    (C : Corridor ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z)
      ε noise prep probe changed) (hchanged : changed=true) (hsame : prep=probe) :
    z ∈ Readiness.answeredFrom (experiment B hB ε noise he hn cost hc prep probe changed)
      instrument (1/5) (1/100) (fun _ ↦ 1) horizon := by
  obtain ⟨t,ht,htact,hcue,himp⟩ := C.answered hchanged hsame
  change Readiness.answerRead _ _ _ _ _ _ _
  refine ⟨t,⟨ht.1,by norm_num [horizon];linarith [ht.2]⟩,(2,3,3),by simp [instrument],
    ?_,?_,1,?_⟩
  · simpa only [PhysicalGlobalData.x,show (1/5:ℝ)+1/100=21/100 by norm_num] using hcue
  · simpa only [PhysicalGlobalData.x,show (1/5:ℝ)+1/100=21/100 by norm_num] using himp
  · apply (Readiness.slot_iff_event _ horizon 1 z t 3).mpr
    rw [← physicalGlobal_native_event]
    exact htact

theorem no_meaning_on_corridor {z : Ω}
    (C : Corridor ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z)
      ε noise prep probe changed) (hmissing : changed=false ∨ prep≠probe) :
    z ∉ Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe changed)
      instrument (1/5) (1/100) (fun _ ↦ 1) horizon := by
  rintro ⟨t,ht,q,hq,_,himp⟩
  simp only [instrument,Finset.mem_singleton] at hq
  subst q
  have hx := C.no_interpretation hmissing t ⟨by linarith [ht.1],by simpa [horizon] using ht.2⟩
  change (1/5:ℝ)+1/100 ≤ mindActivity _ 3 at himp
  linarith

/-- All native races and both event implications are outputs of a single
complete 54-source enclosure. This statement supplies no answer event. -/
theorem event_bounds (he₁ : ε ≤ 1/1000000) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (108*Real.exp (-(ε^2/(3*noise^2)))) ≤ B.μ.real good ∧
      ∀ z∈good,
        (changed=true → prep=probe →
          z∈Readiness.answeredFrom (experiment B hB ε noise he hn cost hc prep probe changed)
            instrument (1/5) (1/100) (fun _ ↦ 1) horizon) ∧
        (changed=false ∨ prep≠probe →
          z∉Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe changed)
            instrument (1/5) (1/100) (fun _ ↦ 1) horizon) := by
  obtain ⟨good,hgm,hgp,hg⟩ := driver_event B hB ε noise he hn cost hc prep probe changed he
  refine ⟨good,hgm,hgp,?_⟩
  intro z hz
  have C := actual_corridor B hB ε noise he hn he₁ cost hc prep probe changed
    (hg z hz).1 (fun t ht c ↦ ((hg z hz).2 t ht c).le)
  exact ⟨answer_on_corridor B hB ε noise he hn cost hc prep probe changed C,
    no_meaning_on_corridor B hB ε noise he hn cost hc prep probe changed C⟩

theorem response_probability (he₁ : ε ≤ 1/1000000) (hchanged : changed=true) (hsame : prep=probe) :
    1-min 1 (108*Real.exp (-(ε^2/(3*noise^2)))) ≤
      B.μ.real (Readiness.answeredFrom (experiment B hB ε noise he hn cost hc prep probe changed)
        instrument (1/5) (1/100) (fun _ ↦ 1) horizon) := by
  let := B.probability
  obtain ⟨good,_,hgp,hg⟩ := event_bounds B hB ε noise he hn cost hc prep probe changed he₁
  exact hgp.trans (measureReal_mono (fun z hz ↦ (hg z hz).1 hchanged hsame))

theorem false_probability (he₁ : ε ≤ 1/1000000) (hmissing : changed=false ∨ prep≠probe) :
    B.μ.real (Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe changed)
      instrument (1/5) (1/100) (fun _ ↦ 1) horizon) ≤
        min 1 (108*Real.exp (-(ε^2/(3*noise^2)))) := by
  let := B.probability
  obtain ⟨good,hgm,hgp,hg⟩ := event_bounds B hB ε noise he hn cost hc prep probe changed he₁
  have hsub : Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe changed)
      instrument (1/5) (1/100) (fun _ ↦ 1) horizon ⊆ goodᶜ := by
    intro z hz hzg
    exact (hg z hzg).2 hmissing hz
  have hh := measureReal_mono (μ:=B.μ) hsub
  rw [measureReal_compl hgm] at hh
  have hu : B.μ.real univ=1 := by simp
  rw [hu] at hh
  linarith

end
end MindFormal.A641Practice.Preparation
