import MindFormal.Tools.A695LogicPaper.StrategyPhysical
import MindFormal.Tools.A695LogicPaper.SamplerSelectionLaw
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawFixedBattery
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawSamplerLaw

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.PrivateSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance securityImplementationLocal1 : DecidableEq Symbol := Classical.decEq Symbol

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q digits attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values)

def experiment := drawExperiment P σs hs ground complete (deadline estimate Q digits attempts) v
  (initialTape estimate Q digits attempts) drawView bitGlyph
    (.write 1 ((initialTape estimate Q digits attempts).view 1)) RandomInput.table

local notation "E" => experiment estimate Q digits attempts P σs hs ground complete v
local notation "s" => initialTape estimate Q digits attempts
local notation "H" => deadline estimate Q digits attempts
local notation "start" => Command.write 1 (Tape.view (initialTape estimate Q digits attempts) 1)

def plannedAcceptance (ω : Ω) : Option ℕ := SecurityProgram.firstAccepted Q
  (SecurityProgram.blocksEquiv digits attempts
    (scanBits estimate Q digits attempts (fun k ↦ idealBit P σs (E) k ω)))

def nativeWord (ω : Ω) (i : Fin 3) : ℕ :=
  readWords (width estimate Q digits attempts) (compiled estimate Q digits attempts).placement.words
    (GenericPaper.readMemory (physicalProgram estimate Q digits attempts).description
      (receivedPaper (E) s (drawDecode bitGlyph start RandomInput.table) ω H))
    ((assembly m n Q attempts).result i)

def outputAgrees (ω : Ω) : Prop :=
  let accepted := plannedAcceptance estimate Q digits attempts P σs hs ground complete v ω
  ∀ i,nativeWord estimate Q digits attempts P σs hs ground complete v ω i=
    ![sampleState accepted 0,sampleState accepted 1,
      (SecurityProgram.selectCount (SecurityProgram.optimize estimate Q) (accepted.getD 0)).val] i

/-- The physical result word is read only from literal cells reached by
actual native V labels. Successful prefixes are proved by the joint coupling,
not supplied as an algorithmic answer or a terminal decoder premise. -/
theorem output_of_ready (hQ : 0<Q) (ω : Ω)
    (hr : programReady P σs hs ground complete H v s drawView bitGlyph
      start RandomInput.table H ω) :
    outputAgrees estimate Q digits attempts P σs hs ground complete v ω := by
  dsimp only [outputAgrees]
  intro i
  unfold nativeWord
  have he : receivedPaper (E) s (drawDecode bitGlyph start RandomInput.table) ω H=
      idealTape s drawView bitGlyph start RandomInput.table (fun k ↦ idealBit P σs (E) k ω) H :=
    hr.2.2
  rw [he,← execute_ideal]
  exact physical_output estimate Q digits attempts hQ (fun k ↦ idealBit P σs (E) k ω) i

/-- The ordinary count includes input/address scans, the full arithmetic
list, output, completion and padding. Every Draw also pays its joint bit/exit
price. The original own-noise native event, including IV/V, is derived. -/
theorem native_output_error (hQ : 0<Q) {B : Set Ω}
    (hB : MeasurableSet[ground.filtration 0] B) :
    ground.μ.real (B ∩ {ω | ¬outputAgrees estimate Q digits attempts
      P σs hs ground complete v ω})≤
      min 1 ((H : ℝ)*ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        (attempts*digits : ℕ)*couplingPrice (viewCount Symbol) P σs)*ground.μ.real B := by
  let := ground.probability
  have hd := physical_draw_cap estimate Q digits attempts hQ
  have hn := program_native_coupling P σs hs ground complete H v s drawView bitGlyph
    start RandomInput.table H H (attempts*digits) le_rfl
      (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
      (by
        intro u
        convert hd u using 1
        congr 1
        ext k
        simp only [Finset.mem_filter]) hB
  apply le_trans (measureReal_mono (μ := ground.μ) ?_) hn
  rintro ω ⟨hω,hbad⟩
  refine ⟨hω,?_⟩
  by_contra hn
  have hr : programReady P σs hs ground complete H v s drawView bitGlyph
      start RandomInput.table H ω := by
    by_contra hr
    exact hn (Or.inl ⟨H,le_rfl,hr⟩)
  exact hbad (output_of_ready estimate Q digits attempts P σs hs ground complete v hQ ω hr)

def inputTime (k : ℕ) : ℕ := InputBank.drawTime (width estimate Q digits attempts)
  digits attempts (countRegs m n attempts) (physicalProgram estimate Q digits attempts).description
    (value estimate Q attempts) k

theorem inputTime_next (k : ℕ) : inputTime estimate Q digits attempts k+1≤
    inputTime estimate Q digits attempts (k+1) := InputBank.drawTime_next _ _ _ _ _ _ k

theorem plannedAcceptance_trials (ω : Ω) :
    plannedAcceptance estimate Q digits attempts P σs hs ground complete v ω=
      SecurityProgram.firstAccepted Q (paperTrials P σs (E)
        (inputTime estimate Q digits attempts) digits attempts ω) := rfl

/-- Original private activity innovations give the exact attempted-word
law at the actual input scan times. No fair coin or random integer is a premise. -/
theorem native_sampler_law (hQ : 1<Q)
    (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) :
    ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
      P σs hs ground complete v ω=none})=
        SecurityProgram.rejectionPrice Q attempts*ground.μ.real B ∧
    ∀ x,x<Q → ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q
      (SecurityProgram.bitCount Q) attempts P σs hs ground complete v ω=some x})=
        ((1-SecurityProgram.rejectionPrice Q attempts)/(Q : ℝ))*ground.μ.real B := by
  have h := paper_sampler_probabilities P hs
    (experiment estimate Q (SecurityProgram.bitCount Q) attempts P σs hs ground complete v)
    (inputTime estimate Q (SecurityProgram.bitCount Q) attempts)
    (inputTime_next estimate Q (SecurityProgram.bitCount Q) attempts) information hB Q attempts hQ
  simpa only [plannedAcceptance_trials,experiment,drawExperiment] using h

end
end MindFormal.A695LogicPaper.PrivateSecurity
