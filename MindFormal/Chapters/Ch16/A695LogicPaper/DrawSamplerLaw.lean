import MindFormal.Chapters.Ch16.A695LogicPaper.DrawSelected
import MindFormal.Tools.A695LogicPaper.FiniteBits
import MindFormal.Tools.A695LogicPaper.BitCounts

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]

def paperTrials (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (time : ℕ → ℕ) (digits attempts : ℕ) (ω : Ω) : Fin attempts → Fin (2^digits) :=
  SecurityProgram.blocksEquiv digits attempts
    (finiteWord (fun k ↦ idealBit P σs E (time k)) (attempts*digits) ω)

/-- The complete native private comparison word has the uniform product law
conditional on the permitted information, including intervening scan times. -/
theorem paper_trial_atom (P : EnvelopeParameters (viewCount Γ)) {σs : ℝ}
    (hs : P.parameters.σ≤σs)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (time : ℕ → ℕ) (hnext : ∀ k,time k+1≤time (k+1))
    (information : {m : MeasurableSpace Ω // m ≤ (letI := mΩ; E.ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) (digits attempts : ℕ)
    (word : Fin attempts → Fin (2^digits)) :
    E.ground.μ.real (B ∩ {ω | paperTrials P σs E time digits attempts ω=word})=
      (1/2 : ℝ)^(attempts*digits)*E.ground.μ.real B := by
  let input := (SecurityProgram.blocksEquiv digits attempts).symm word
  have he : {ω | paperTrials P σs E time digits attempts ω=word}=
      bitWordEvent (fun k ↦ idealBit P σs E (time k)) (extendWord input) (attempts*digits) := by
    rw [← finiteWord_atom]
    ext ω
    exact (Equiv.eq_symm_apply _).symm
  rw [he]
  exact paper_selected_bits P hs E time hnext information hB (extendWord input) (attempts*digits)

/-- Exact rejection and every accepted-value probability are derived from
original private activity innovations. No independently supplied coin law
appears among this theorem's hypotheses. -/
theorem paper_sampler_probabilities (P : EnvelopeParameters (viewCount Γ)) {σs : ℝ}
    (hs : P.parameters.σ≤σs)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (time : ℕ → ℕ) (hnext : ∀ k,time k+1≤time (k+1))
    (information : {m : MeasurableSpace Ω // m ≤ (letI := mΩ; E.ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) (Q attempts : ℕ) (hQ : 1<Q) :
    E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q
      (paperTrials P σs E time (SecurityProgram.bitCount Q) attempts ω)=none})=
        SecurityProgram.rejectionPrice Q attempts*E.ground.μ.real B ∧
    ∀ x,x<Q → E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q
      (paperTrials P σs E time (SecurityProgram.bitCount Q) attempts ω)=some x})=
        ((1-SecurityProgram.rejectionPrice Q attempts)/(Q : ℝ))*E.ground.μ.real B := by
  let := E.ground.probability
  let digits := SecurityProgram.bitCount Q
  let X := paperTrials P σs E time digits attempts
  have hm : ∀ word,MeasurableSet {ω | X ω=word} := by
    intro word
    have hf := finiteWord_measurable (fun k ↦ idealBit P σs E (time k)) (attempts*digits)
      (fun k ↦ (ideal_bit_known P σs E (time k)).mono (E.ground.filtration.le _) le_rfl)
    have he : {ω | X ω=word}=
        {ω | finiteWord (fun k ↦ idealBit P σs E (time k)) (attempts*digits) ω=
          (SecurityProgram.blocksEquiv digits attempts).symm word} := by
      ext ω
      exact (Equiv.eq_symm_apply _).symm
    rw [he]
    exact (measurableSet_singleton _).preimage hf
  have hatom : ∀ word,E.ground.μ.real (B ∩ {ω | X ω=word})=
      (1/2 : ℝ)^(attempts*digits)*E.ground.μ.real B :=
    paper_trial_atom P hs E time hnext information hB digits attempts
  have hB' : MeasurableSet B := (E.ground.filtration.le 0) _ (information.property _ hB)
  have hscale : (1/2 : ℝ)^(attempts*digits)=1/((2 : ℝ)^digits)^attempts := by
    rw [one_div_pow,← pow_mul,Nat.mul_comm]
  constructor
  · have h := uniform_fiber_probability E.ground.μ X hm B hB'
      ((1/2 : ℝ)^(attempts*digits)) hatom
      (fun word ↦ SecurityProgram.firstAccepted Q word=none)
    change E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q (X ω)=none})=_
    have hc : E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q (X ω)=none})=
        SecurityProgram.rejectionCount Q (2^digits) attempts*
          (1/2 : ℝ)^(attempts*digits)*E.ground.μ.real B := by
      have he : (∑ word : Fin attempts → Fin (2^digits),
          @ite ℝ (SecurityProgram.firstAccepted Q word=none)
            (Classical.propDecidable _) 1 0)=
            SecurityProgram.rejectionCount Q (2^digits) attempts := by
        unfold SecurityProgram.rejectionCount
        apply Finset.sum_congr rfl
        intro word _
        split_ifs <;> rfl
      rw [← he]
      exact h
    rw [hc]
    rw [hscale]
    have hp := SecurityProgram.rejectionPrice_eq Q attempts hQ
    dsimp only [digits] at *
    rw [← hp]
    push_cast
    ring
  · intro x hx
    have h := uniform_fiber_probability E.ground.μ X hm B hB'
      ((1/2 : ℝ)^(attempts*digits)) hatom
      (fun word ↦ SecurityProgram.firstAccepted Q word=some x)
    change E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q (X ω)=some x})=_
    have hc : E.ground.μ.real (B ∩ {ω | SecurityProgram.firstAccepted Q (X ω)=some x})=
        SecurityProgram.acceptedCount Q (2^digits) attempts x*
          (1/2 : ℝ)^(attempts*digits)*E.ground.μ.real B := by
      have he : (∑ word : Fin attempts → Fin (2^digits),
          @ite ℝ (SecurityProgram.firstAccepted Q word=some x)
            (Classical.propDecidable _) 1 0)=
            SecurityProgram.acceptedCount Q (2^digits) attempts x := by
        unfold SecurityProgram.acceptedCount
        apply Finset.sum_congr rfl
        intro word _
        split_ifs <;> rfl
      rw [← he]
      exact h
    rw [hc]
    rw [hscale]
    have hp := SecurityProgram.accepted_probability Q (2^digits) attempts (by omega)
      (SecurityProgram.bitCount_bounds Q hQ).2.1 (by positivity) x hx
    have he : (1-(Q : ℝ)/(2^digits : ℕ))^attempts=
        SecurityProgram.rejectionPrice Q attempts := by
      simp only [SecurityProgram.rejectionPrice,digits,Nat.cast_pow,Nat.cast_ofNat]
    rw [he] at hp
    rw [← hp]
    push_cast
    ring

end
end MindFormal.A695LogicPaper.PrivatePaper
