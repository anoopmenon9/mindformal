import MindFormal.Example.A641Practice.SymmetricOutcomes
import MindFormal.Example.A641Practice.SymmetricEncoding

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem coded_instrument (first : Bool) : codedProbe first=instrument first := by
  cases first
  · exact physical_probe_fixed.2
  · exact physical_probe_fixed.1

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (changed : Bool)

theorem actual_primary {z : Ω}
    (hz : (experiment B hB noise hn changed Preparation.horizon).own.data.toPhysicalNoiseData.Good z) :
    let G := (experiment B hB noise hn changed Preparation.horizon).supportHistory z
    G.input (duration/8)=received changed (Sum.inr ()) ∧
      G.input (duration/3)=received changed (Sum.inl 3) := by
  dsimp only
  let G := (experiment B hB noise hn changed Preparation.horizon).supportHistory z
  have he := initial_events G (noise:=noise)
    (actual_initial B hB noise hn changed Preparation.horizon z) rfl Preparation.horizon false
  constructor
  · rw [actual_return B hB noise hn changed Preparation.horizon hz (by norm_num [duration,Preparation.horizon])]
    rw [A595Carried.past_firstRecord _ 3 he (by norm_num [duration]) (by
      change duration/8 ≤ (mind noise).pause false
      norm_num [mind,A595Carried.Source.withGain,withDrive,data,Preparation.data,RationalMind.toInstance,duration])]
    simp only [returned,pulseLabel,TaskPreparations.lastSlot,Preparation.first_count]
    norm_num [A595Carried.firstRecord,duration]
  · rw [actual_return B hB noise hn changed Preparation.horizon hz (by norm_num [duration,Preparation.horizon])]
    rw [A595Carried.past_firstRecord _ 3 he (by norm_num [duration]) (by
      change duration/3 ≤ (mind noise).pause false
      norm_num [mind,A595Carried.Source.withGain,withDrive,data,Preparation.data,RationalMind.toInstance,duration])]
    simp only [returned,pulseLabel,TaskPreparations.lastSlot,Preparation.first_count]
    norm_num [A595Carried.firstRecord,duration]

def RunCertificate (G : PhysicalGlobalData 6 2 Unit Unit) (noise : ℝ) (changed : Bool) : Prop :=
  Corridor G noise changed ∧
  ((G.native horizon false).search 0).event=some (0,3) ∧
  ((G.native horizon true).search 0).event=some (0,3) ∧
  ((G.native horizon false).search 1).event=some (duration,3) ∧
  (∀ m : ℕ,m ≤ 3 → ((G.native horizon true).search m).event=some ((m:ℝ)*(duration/3),3)) ∧
  (changed=true → ∃ t∈Ioo (0:ℝ) (3*duration/4),
    (1/10+duration/100:ℝ) < mindActivity (G.state t) 0) ∧
  G.input (duration/8)=received changed (Sum.inr ()) ∧
  G.input (duration/3)=received changed (Sum.inl 3)

/-- One fixed physical semantic triple, two initialized calibrated
preparations, exact baseline equality, and a separately paid native read.
All calendars and original innovations are genuine episode constructions. -/
def Claim (upper p : ℝ) : Prop :=
  ∃ noise,∃ hn : 0 < noise,noise < upper ∧
    (∀ (H : ℝ≥0) (z : Ω),
      let G := (experiment B hB noise hn false H).supportHistory z
      baselineRecord G H true=baselineRecord G H false) ∧
    1-p ≤ B.μ.real (Readiness.answeredFrom (experiment B hB noise hn true Preparation.horizon)
      (codedProbe true) (1/10) (duration/100) (fun _ ↦ 0) horizon) ∧
    B.μ.real (Readiness.understoodFrom (experiment B hB noise hn true Preparation.horizon)
      (codedProbe false) (1/10) (duration/100) (fun _ ↦ 0) horizon) ≤ p ∧
    (∀ first : Bool,B.μ.real (Readiness.understoodFrom (experiment B hB noise hn false Preparation.horizon)
      (codedProbe first) (1/10) (duration/100) (fun _ ↦ 0) horizon) ≤ p) ∧
    ∀ changed : Bool,∃ good : Set Ω,MeasurableSet good ∧ 1-p ≤ B.μ.real good ∧
      ∀ z∈good,RunCertificate ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed

theorem finite_pair {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) : Claim B hB upper p := by
  obtain ⟨noise,hn,hupper,hprice⟩ := Preparation.noise_choice
    (by norm_num [allowance] : 0 < allowance) hp hu
  have hm : min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) < p := (min_le_right _ _).trans_lt hprice
  refine ⟨noise,hn,hupper,?_,?_,?_,?_,?_⟩
  · intro H z
    exact exact_baseline_record _ (noise:=noise) rfl H
  · rw [coded_instrument]
    have hh := response_probability B hB noise hn
    linarith
  · rw [coded_instrument]
    exact (false_probability B hB noise hn true false (Or.inr rfl)).trans hm.le
  · intro first
    rw [coded_instrument]
    exact (false_probability B hB noise hn false first (Or.inl rfl)).trans hm.le
  · intro changed
    obtain ⟨good,hgm,hgp,hg⟩ := driver_event B hB noise hn changed
    refine ⟨good,hgm,by linarith,?_⟩
    intro z hz
    have C := actual_corridor_on_event B hB noise hn changed (hg z hz).1 (hg z hz).2
    refine ⟨C,initial_events _ C.initial C.reads horizon false,
      initial_events _ C.initial C.reads horizon true,C.action_at_deadline,C.focus_pulses,
      C.cue_crosses_before,?_⟩
    exact actual_primary B hB noise hn changed (hg z hz).1

/-- Equality of the complete measured baseline law does not identify
the later response probability for the same physical semantic triple. -/
theorem separated_pair {upper : ℝ} (hu : 0 < upper) :
    ∃ noise,∃ hn : 0 < noise,noise < upper ∧
      (∀ H : ℝ≥0,baselineLaw B hB noise hn H true=baselineLaw B hB noise hn H false) ∧
      B.μ.real (Readiness.answeredFrom (experiment B hB noise hn true Preparation.horizon)
        (codedProbe false) (1/10) (duration/100) (fun _ ↦ 0) horizon) <
      B.μ.real (Readiness.answeredFrom (experiment B hB noise hn true Preparation.horizon)
        (codedProbe true) (1/10) (duration/100) (fun _ ↦ 0) horizon) := by
  let := B.probability
  obtain ⟨noise,hn,hupper,_,hhi,hlo,_,_⟩ := finite_pair B hB hu (by norm_num : (0:ℝ) < 1/4)
  refine ⟨noise,hn,hupper,fun H ↦ exact_baseline_law B hB noise hn H,?_⟩
  have hs := measureReal_mono (μ:=B.μ) (Readiness.response_nesting
    (experiment B hB noise hn true Preparation.horizon) (codedProbe false) (1/10) (duration/100) horizon).1
  change B.μ.real (Readiness.answeredFrom _ _ _ _ (fun _ ↦ 0) _) ≤
    B.μ.real (Readiness.understoodFrom _ _ _ _ (fun _ ↦ 0) _) at hs
  linarith

end
end MindFormal.A641Practice.Symmetric
