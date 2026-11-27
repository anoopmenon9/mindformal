import MindFormal.Chapters.Ch16.A695LogicPaper.GeneralSecurityImplementation
import MindFormal.Chapters.Ch16.A695LogicPaper.SecurityOutcomes
import MindFormal.Run.A695LogicPaper.PaperMeasurable
import MindFormal.Tools.A695LogicPaper.SelectedPayment

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.GeneralSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance generalSecurityOutcomesLocal1 : MeasurableSpace (Option ℕ) := ⊤
local instance generalSecurityOutcomesLocal2 : MeasurableSingletonClass (Option ℕ) :=
  ⟨fun _ ↦ trivial⟩
local instance generalSecurityOutcomesLocal3 (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance generalSecurityOutcomesLocal4 (k : ℕ) :
    MeasurableSingletonClass (Option (Fin (k+1))) :=
  ⟨fun _ ↦ trivial⟩

open PrivateSecurity (decodeAction decodeAction_some decodeAction_none)

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q digits attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit (PageFamily.Coord (viewCount Symbol+4)))

def nativeAction (ω : Ω) : Option (Fin (m+1)) := decodeAction m
  (nativeWord estimate Q digits attempts E ω 0)
  (nativeWord estimate Q digits attempts E ω 2)

def idealAction (ω : Ω) : Option (Fin (m+1)) :=
  (plannedAcceptance estimate Q digits attempts P σs E ω).map
    (SecurityProgram.selectCount (SecurityProgram.optimize estimate Q))

theorem planned_measurable :
    Measurable (plannedAcceptance estimate Q digits attempts P σs E) := by
  have hb (k : ℕ) : Measurable (fun ω ↦ idealBit P σs (E)
      (PrivateSecurity.inputTime estimate Q digits attempts k) ω) :=
    (ideal_bit_known P σs (E) _).mono ((E).ground.filtration.le _) le_rfl
  let F := fun word : Fin (attempts*digits) → Bool ↦ SecurityProgram.firstAccepted Q
    (SecurityProgram.blocksEquiv digits attempts word)
  exact (measurable_of_finite F).comp (finiteWord_measurable _ _ hb)

theorem idealAction_measurable :
    Measurable (idealAction estimate Q digits attempts P σs E) :=
  (measurable_of_countable (fun z : Option ℕ ↦ z.map
    (SecurityProgram.selectCount (SecurityProgram.optimize estimate Q)))).comp
      (planned_measurable estimate Q digits attempts P σs E)

theorem nativeAction_measurable :
    Measurable (nativeAction estimate Q digits attempts E) := by
  let initial := initialTape estimate Q digits attempts
  let decode := drawDecode bitGlyph (.write 1 (initial.view 1)) RandomInput.table
  let read := fun tape ↦ decodeAction m
    (readWords (width estimate Q digits attempts)
      (compiled estimate Q digits attempts).placement.words
      (GenericPaper.readMemory (physicalProgram estimate Q digits attempts).description tape)
      ((assembly m n Q attempts).result 0))
    (readWords (width estimate Q digits attempts)
      (compiled estimate Q digits attempts).placement.words
      (GenericPaper.readMemory (physicalProgram estimate Q digits attempts).description tape)
      ((assembly m n Q attempts).result 2))
  exact received_read_measurable (E) initial decode read (deadline estimate Q digits attempts)

theorem action_of_agreement (ω : Ω)
    (h : outputAgrees estimate Q digits attempts P σs E ω) :
    nativeAction estimate Q digits attempts E ω=
      idealAction estimate Q digits attempts P σs E ω := by
  have h₀ := h (0 : Fin 3)
  have h₂ := h (2 : Fin 3)
  dsimp only [nativeAction,idealAction]
  rw [h₀,h₂]
  cases he : plannedAcceptance estimate Q digits attempts P σs E ω with
  | none => simp [sampleState,decodeAction]
  | some x => simp [sampleState,decodeAction_some]

include hs in
theorem action_error
    (C : ProgramCoefficients P σs E (initialTape estimate Q digits attempts) drawView bitGlyph
      (.write 1 ((initialTape estimate Q digits attempts).view 1)) RandomInput.table)
    (hzero : ∀ᵐ ω ∂E.ground.μ,generalProgramReady P σs E (initialTape estimate Q digits attempts)
      drawView bitGlyph (.write 1 ((initialTape estimate Q digits attempts).view 1))
        RandomInput.table 0 ω)
    (hH : (deadline estimate Q digits attempts : ℝ≥0)≤E.horizon) (hQ : 0<Q) {B : Set Ω}
    (hB : MeasurableSet[E.ground.filtration 0] B) :
    E.ground.μ.real (B ∩ {ω | nativeAction estimate Q digits attempts E ω≠
      idealAction estimate Q digits attempts P σs E ω})≤
      min 1 ((deadline estimate Q digits attempts : ℝ)*
        ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        (attempts*digits : ℕ)*couplingPrice (viewCount Symbol) P σs)*E.ground.μ.real B := by
  let := E.ground.probability
  apply le_trans (measureReal_mono (μ := E.ground.μ) ?_)
    (native_output_error estimate Q digits attempts P σs hs E C hzero hH hQ hB)
  rintro ω ⟨hb,ha⟩
  exact ⟨hb,fun h ↦ ha (action_of_agreement estimate Q digits attempts
    P σs E ω h)⟩

end
end MindFormal.A695LogicPaper.GeneralSecurity
