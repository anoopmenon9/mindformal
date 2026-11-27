import MindFormal.Example.A595Carried.ExactRecallNoise
import MindFormal.Example.A595Carried.ExactRecallBounds
import MindFormal.Example.A595Carried.ExactRecallFace
import MindFormal.Tools.ContinuousLevelHit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (high : Bool)

def recallEvent : Set Ω := {z | ∃ t : ℝ≥0,t≤ horizon ∧
  awareness≤ mindActivity (((experiment B hB high).supportHistory z).state t) 1}

theorem recall_measurable : MeasurableSet (recallEvent B hB high) := by
  let E := experiment B hB high
  let x := fun t z ↦ mindActivity ((E.supportHistory z).path t).val 1
  have ha : StronglyAdapted B.filtration x := by
    intro t
    exact ((measurable_pi_apply (.inr (.inl 1))).comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t).subtype_val).stronglyMeasurable
  have hc (z) : Continuous fun t ↦ x t z :=
    (continuous_apply _).comp (E.supportHistory z).path.continuous.subtype_val
  have hm := (isStoppingTime_levelHit ha hc awareness).measurable'
  have he : recallEvent B hB high={z | levelHit x awareness z≤ horizon} := by
    ext z
    simp only [recallEvent,Set.mem_ofPred_eq,levelHit_le_iff (hc z)]
    simp [x,PhysicalGlobalData.state,PhysicalGlobalData.realPath,E]
  rw [he]
  exact measurableSet_le hm measurable_const

theorem event_complete (G : PhysicalGlobalData 3 2 Unit Unit)
    (hi : G.state 0=(initial high).val) (hr : G.reads=(mind 1).reads)
    (hp : ∀ c,G.pause c=1) (c : Bool) (k : ℕ) :
    ((G.native horizon c).search k).event=if k=0 then some (0,2) else none := by
  by_cases hk : k=0
  · subst k
    rw [ite_eq_left rfl]
    exact initial_events G high hi hr horizon c
  · rw [ite_eq_right hk]
    cases he : ((G.native horizon c).search k).event with
    | none => rfl
    | some p =>
      have hl := native_event_time_lower (G.native horizon c) k p.1 p.2 he
      rw [hp,mul_one] at hl
      have hn : (1:ℝ)≤ k := by exact_mod_cast (show 1≤ k by omega)
      have ht := ((G.native horizon c).search k).attained p.1 p.2 he
      have hH : (horizon:ℝ)<1 := by norm_num [horizon]
      exact False.elim (not_lt_of_ge (hn.trans (hl.trans ht.2.1)) hH)

theorem read_window : ∀ᵐ z ∂B.μ,z∉bad B hB high →
    (high=true → z∈recallEvent B hB high) ∧
    (high=false → z∉recallEvent B hB high) := by
  filter_upwards [noise_window B hB high,
    physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with z hn hg hb
  have hc := actual_corridor B hB high z hg (hn hb)
  have hcoord (t : ℝ) (ht : t∈Icc 0 (horizon:ℝ)) :
      |mindActivity (((experiment B hB high).supportHistory z).state t) 1-
        mindActivity (referencePath high t) 1|≤ stateError allowance := by
    have h := (norm_le_pi_norm
      (((experiment B hB high).supportHistory z).state t-(reference high).path ⟨t,ht⟩)
      (.inr (.inl 1))).trans (hc ⟨t,ht⟩)
    have he : referencePath high t=(reference high).path ⟨t,ht⟩ :=
      Set.IccExtend_val horizon.coe_nonneg (reference high).path ⟨t,ht⟩
    rw [he]
    exact h
  constructor
  · intro hh
    subst high
    refine ⟨horizon,le_rfl,?_⟩
    have h := (abs_le.mp (hcoord horizon ⟨horizon.coe_nonneg,le_rfl⟩)).1
    have hs := strong_activity
    have he := error_numeric
    change awareness≤ mindActivity (((experiment B hB true).supportHistory z).state horizon) 1
    norm_num [awareness,horizon] at h hs ⊢
    linarith
  · intro hh
    subst high
    rintro ⟨t,ht,hit⟩
    have htH : (t:ℝ)≤ horizon := by exact_mod_cast ht
    have h := (abs_le.mp (hcoord t ⟨t.coe_nonneg,htH⟩)).2
    rw [weak_activity_zero ⟨t.coe_nonneg,htH⟩] at h
    have he := error_numeric
    change awareness≤ mindActivity (((experiment B hB false).supportHistory z).state t) 1 at hit
    norm_num [awareness,horizon] at hit
    linarith

theorem recall_probabilities :
    1-(7.5e-8:ℝ)≤ B.μ.real (recallEvent B hB true) ∧
      B.μ.real (recallEvent B hB false)≤(7.5e-8:ℝ) := by
  let := B.probability
  have one (high : Bool) : ∃ good : Set Ω,MeasurableSet good ∧
      1-failure≤ B.μ.real good ∧
      ∀ z∈good,(high=true → z∈recallEvent B hB high) ∧
        (high=false → z∉recallEvent B hB high) := by
    obtain ⟨good,hm,hp,hg⟩ := Page.certified_event B.μ (bad B hB high) univ
      (fun z ↦ (high=true → z∈recallEvent B hB high) ∧
        (high=false → z∉recallEvent B hB high)) (ε:=0) (noise_price B hB high)
      (by simp) (by filter_upwards [read_window B hB high] with z hz hb _; exact hz hb)
    exact ⟨good,hm,by simpa using hp,hg⟩
  obtain ⟨good,_,hp,hg⟩ := one true
  have hh := measureReal_mono (μ:=B.μ) (s₁:=good) (s₂:=recallEvent B hB true)
    (fun z hz ↦ (hg z hz).1 rfl)
  obtain ⟨quiet,_,hq,hquiet⟩ := one false
  have hlow := measureReal_mono (μ:=B.μ) (s₁:=quiet) (s₂:=(recallEvent B hB false)ᶜ)
    (fun z hz ↦ (hquiet z hz).2 rfl)
  have hs := probReal_add_probReal_compl (μ:=B.μ) (recall_measurable B hB false)
  have hf := failure_numeric
  constructor <;> linarith

end
end MindFormal.A595Carried.ExactRecall
