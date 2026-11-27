import MindFormal.Example.A641Practice.PreparationGain

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The finite certificate includes native IV/V, retained causal primary
delivery, actual gain variation, and the complete learned motion. -/
def RunCertificate (G : PhysicalGlobalData 6 2 Unit Unit) (ε noise cost : ℝ) (prep : Bool) : Prop :=
  ((G.native horizon false).search 0).event=some (0,favored prep) ∧
  ((G.native horizon true).search 0).event=some (0,favored prep) ∧
  G.input (1/5)=primary cost (Sum.inl (favored prep)) ∧
  G.data.gain (fun a b ↦ |assembledResidual G.data 0 (G.state (1/5)) a b|) <
    G.data.gain (fun a b ↦ |assembledResidual G.data (G.input (1/5)) (G.state (1/5)) a b|) ∧
  (∀ t∈Icc (0:ℝ) (3/2),‖relationBank (G.state t)‖ < 100*ε ∧
    ∀ i b,|mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| < 3*ε) ∧
  G.data=(mind ε noise).drift

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

theorem run_certificate {ε noise : ℝ} (he : 0 < ε) (hn : 0 < noise) (he₁ : ε ≤ 1/1000000)
    (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool) {z : Ω}
    (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,
      |((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).driver t.toNNReal c| ≤ ε) :
    RunCertificate ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z)
      ε noise cost prep := by
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  have henc := actual_enclosure B hB ε noise he hn cost hc prep probe changed he₁ hz
    (fun t ht c ↦ le_min (hnoise t ht c) ((hnoise t ht c).trans (by linarith)))
  have hp := actual_pulse B hB ε noise he hn cost hc prep probe changed hz
  have hd : G.data=(mind ε noise).drift := rfl
  refine ⟨initial_events G prep (actual_initial B hB ε noise he hn cost hc prep probe changed z)
      rfl horizon false,
    initial_events G prep (actual_initial B hB ε noise he hn cost hc prep probe changed z)
      rfl horizon true,hp,?_,?_,hd⟩
  · rw [hd,hp]
    exact pulse_gain he.le he₁ noise (G.state (1/5)) (henc (1/5) (by norm_num)).1
      (henc (1/5) (by norm_num)).2.1 (henc (1/5) (by norm_num)).2.2.2.1.le cost hc prep
  · intro t ht
    exact ⟨((henc t ht).2.2.1).trans (by linarith), (henc t ht).2.2.2.2⟩

/-- RD7.7 with the stated acquired entering values. The same positive
amplitude works for every checking cost and both probes and preparations.
All success and control probabilities refer to canonical native reads. -/
def Counterexample (motion upper p : ℝ) : Prop :=
  ∃ ε,∃ he : 0 < ε,∃ noise,∃ hn : 0 < noise,
    ε ≤ 1/1000000 ∧ 100*ε < motion ∧ noise < upper ∧
    ∀ cost (hc : cost∈Icc (0:ℝ) 1) (prep probe : Bool),
      (prep=probe → 1-p ≤ B.μ.real
        (Readiness.answeredFrom (experiment B hB ε noise he hn cost hc prep probe true)
          instrument (1/5) (1/100) (fun _ ↦ 1) horizon)) ∧
      (prep≠probe → B.μ.real
        (Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe true)
          instrument (1/5) (1/100) (fun _ ↦ 1) horizon) ≤ p) ∧
      B.μ.real
        (Readiness.understoodFrom (experiment B hB ε noise he hn cost hc prep probe false)
          instrument (1/5) (1/100) (fun _ ↦ 1) horizon) ≤ p ∧
      ∀ changed : Bool,∃ good : Set Ω,MeasurableSet good ∧ 1-p ≤ B.μ.real good ∧
        ∀ z∈good,RunCertificate
          ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z) ε noise cost prep

theorem finite_counterexample {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) : Counterexample B hB motion upper p := by
  let ε := min (1/1000000:ℝ) (motion/100)/2
  have he : 0 < ε := half_pos (lt_min (by norm_num) (by positivity))
  have he₁ : ε ≤ 1/1000000 := by dsimp only [ε];linarith [min_le_left (1/1000000:ℝ) (motion/100)]
  have hmotion : 100*ε < motion := by dsimp only [ε];linarith [min_le_right (1/1000000:ℝ) (motion/100)]
  obtain ⟨noise,hn,hupper,hprice⟩ := noise_choice he hp hu
  have hpmin : min 1 (108*Real.exp (-(ε^2/(3*noise^2)))) < p := (min_le_right _ _).trans_lt hprice
  refine ⟨ε,he,noise,hn,he₁,hmotion,hupper,?_⟩
  intro cost hc prep probe
  refine ⟨?_,?_,?_,?_⟩
  · intro hsame
    have hh := response_probability B hB ε noise he hn cost hc prep probe true he₁ rfl hsame
    linarith
  · intro hdiff
    exact (false_probability B hB ε noise he hn cost hc prep probe true he₁ (Or.inr hdiff)).trans hpmin.le
  · exact (false_probability B hB ε noise he hn cost hc prep probe false he₁ (Or.inl rfl)).trans hpmin.le
  · intro changed
    obtain ⟨good,hgm,hgp,hg⟩ := driver_event B hB ε noise he hn cost hc prep probe changed he
    refine ⟨good,hgm,by linarith,fun z hz ↦ ?_⟩
    exact run_certificate B hB he hn he₁ cost hc prep probe changed (hg z hz).1
      (fun t ht c ↦ ((hg z hz).2 t ht c).le)

end
end MindFormal.A641Practice.Preparation
