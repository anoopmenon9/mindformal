import MindTag
import MindFormal.Chapters.Ch17.A652Semantic.Budget
import MindFormal.Example.A652Semantic.Mechanisms

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

def awareEvent (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (w : Word) (p : Port) : Set Ω :=
  {ω | logicBar A ≤ mindActivity
    (((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).state (trialHorizon A.C)) (portCode p)}

/-- UO1.11, ORDER L645. P: a finite original independent Brownian ground
and its finite Poisson training clock. The four physical descriptions and
85 length-at-most-three word programs are fixed before measurement; the
two groups denote disjoint exhaustive events, with one probability atom
per group. H: only the ground's usual completed admission and the clock
realization. Supplied proof steps: none. C: an internally constructed
cold-start admitted two-value experiment for every word, one measurable
whole-history event with the summed finite failure bill, exact semantic
majority for the entire battery, and a strict probability normalization
deficit at the fixed instrument chi=1. The affine acquisition, finite
occupation/discrepancy, continued writing, full-pool read and first-exit
transfer are proved in the imported construction. All nontrace original
noise amplitudes are positive; gain is nonconstant, value rates are 1 and
2, and both native modes and strict-past actual-act primary returns are
certified inside training. Every state starts at zero. The budget uses
all four contents over training and read, the actual zero regulator and
the stronger reflected activity estimate. It charges no second copy of
the same raw event, assumes no acquisition or winner, and performs no
endpoint rescaling. No other joint pass/fail pattern is asserted. -/
@[clause "19.22" 36]
theorem result_19_22_36_L645 :
    ∃ A : BankChoice,∃ ε : ℝ,∃ hε : 0 < ε,∃ hε1 : ε < 1,
      InstanceAdmission (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)) ∧
      (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)).gain (fun _ _ ↦ 0) <
        (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)).gain (fun _ _ ↦ 1) ∧
      (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)).η 0=1 ∧
      (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)).η 1=2 ∧
      (∀ c : LiveCoord,activeCoordinate c=true → ∀ z,
        0 < (liveMind A.C.P ε (logicBar A) hε (logicBar_pos A)).amplitude z c (liveSource c)) ∧
      (∀ w ω,((wordExperiment B hB clock A ε (logicBar A) hε hε1
        (logicBar_pos A) w).supportHistory ω).state 0=0) ∧
      4*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) < A.C.P.activity.g/2 ∧
      (∃ S : Set Ω,MeasurableSet S ∧ 1-85*A.C.price 1000001 ≤ B.μ.real S ∧
        (1/2:ℝ) < B.μ.real S ∧
        ∀ ω ∈ S,∀ w : Word,TrialCertificate B hB clock A ε hε hε1 w ω ∧
          (let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
            (logicBar_pos A) w).supportHistory ω
          ∃ t : ℝ,0 ≤ t ∧ t < (A.C.T:ℝ) ∧ ∀ b,0 < delivery (G.input t) b) ∧
          let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
            (logicBar_pos A) w).supportHistory ω
          (∑ i ∈ probabilityAtoms,G.x (trialHorizon A.C) i)/instrument ≤
            (1-A.C.P.activity.g)*(1-Real.exp (-A.C.P.activity.ν*trialHorizon A.C))+
              4*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) ∧
          (1-A.C.P.activity.g)*(1-Real.exp (-A.C.P.activity.ν*trialHorizon A.C))+
              4*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) < 1-A.C.P.activity.g/2) ∧
      (∀ w p,(1/2:ℝ) < B.μ.real (awareEvent B hB clock A ε hε hε1 w p) ↔
        entails {q | q ∈ w.list} p) ∧
      ∀ w,B.μ.real {ω | (∑ i ∈ probabilityAtoms,
        ((wordExperiment B hB clock A ε (logicBar A) hε hε1
          (logicBar_pos A) w).supportHistory ω).x (trialHorizon A.C) i)/instrument=1} ≤
            85*A.C.price 1000001 := by
  let := B.probability
  obtain ⟨A⟩ := finite_bank_choice
  obtain ⟨ε,hε,hε1,he2,he1,hebar⟩ := choose_live_parameter A
  obtain ⟨S,hm,hp,hhalf,ht⟩ := battery_event B hB clock A ε hε hε1 he2 he1 hebar
  refine ⟨A,ε,hε,hε1,live_admission A.C.P ε (logicBar A) hε hε1 (logicBar_pos A),
    gain_not_constant A.C.P ε (logicBar A) hε (logicBar_pos A),
    (unequal_value_rates A.C.P ε (logicBar A) hε (logicBar_pos A)).1,
    (unequal_value_rates A.C.P ε (logicBar A) hε (logicBar_pos A)).2,?_,?_,?_,?_,?_,?_⟩
  · exact fun c hc z ↦ original_loading_positive A.C.P ε (logicBar A) hε (logicBar_pos A) c hc z
  · intro w ω
    exact live_start A.C.P ε (logicBar A) hε hε1 (logicBar_pos A) B hB
      (trialHorizon A.C) (neutralWorld B clock A w) ω
  · have hb := A.raw_budget
    rw [← A.offset] at hb
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hb]
  · exact ⟨S,hm,hp,hhalf,fun ω hω w ↦
      ⟨ht ω hω w,TrialCertificate.primary B hB clock (ht ω hω w),
        trial_budget B hB clock A ε hε hε1 w ω (ht ω hω w) probabilityAtoms⟩⟩
  · intro w p
    constructor
    · intro hmajor
      by_contra hn
      have hsub : awareEvent B hB clock A ε hε hε1 w p ⊆ Sᶜ := by
        intro ω hω hs
        exact hn ((ht ω hs w).logical p |>.mp hω)
      have hc := probReal_add_probReal_compl (μ:=B.μ) hm
      have hle := measureReal_mono (μ:=B.μ) hsub
      linarith
    · intro he
      exact hhalf.trans_le (measureReal_mono (μ:=B.μ)
        (fun ω hω ↦ (ht ω hω w).logical p |>.mpr he))
  · intro w
    have hsub : {ω | (∑ i ∈ probabilityAtoms,
        ((wordExperiment B hB clock A ε (logicBar A) hε hε1
          (logicBar_pos A) w).supportHistory ω).x (trialHorizon A.C) i)/instrument=1} ⊆ Sᶜ := by
      intro ω he hs
      have hb := trial_budget B hB clock A ε hε hε1 w ω (ht ω hs w) probabilityAtoms
      change _=1 at he
      have hg := A.C.P.activity.g_pos
      linarith [hb.1,hb.2]
    have hc := probReal_add_probReal_compl (μ:=B.μ) hm
    exact (measureReal_mono (μ:=B.μ) hsub).trans (by linarith)

end
end MindFormal.A652Semantic
