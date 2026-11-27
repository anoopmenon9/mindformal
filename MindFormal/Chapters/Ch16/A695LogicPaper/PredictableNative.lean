import MindFormal.Chapters.Ch16.A695LogicPaper.SecurityDesign
import MindFormal.Tools.A695LogicPaper.MatchingPennies
import MindFormal.Chapters.Ch16.A695LogicPaper.SecuritySampler
import MindFormal.Chapters.Ch16.A695LogicPaper.GeneralSecurityOutcomes

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.PublicDraw
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper PrivateSecurity RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
local instance predictableNativeLocal1 : MeasurableSpace (Option ℕ) := ⊤
local instance predictableNativeLocal2 : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ trivial⟩
local instance predictableNativeLocal3 : MeasurableSpace (Option (Fin 2)) := ⊤
local instance predictableNativeLocal4 : MeasurableSingletonClass (Option (Fin 2)) :=
  ⟨fun _ ↦ trivial⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values)

local notation "A" => nativeAction table 2 (SecurityProgram.bitCount 2) 1
  P σs hs ground complete v
local notation "I" => idealAction table 2 (SecurityProgram.bitCount 2) 1
  P σs hs ground complete v
local notation "X" => plannedAcceptance table 2 (SecurityProgram.bitCount 2) 1
  P σs hs ground complete v

/-- Each player runs a copy of the full physical program on the same
original Brownian ground. Its view of the paper and its input bank are
part of the experiment, rather than an externally supplied integer. -/
def playerExperiment (_who : Fin 2) :=
  PrivateSecurity.experiment table 2 (SecurityProgram.bitCount 2) 1
    P σs hs ground complete v

def playerAction (who : Fin 2) : Ω → Option (Fin 2) :=
  GeneralSecurity.nativeAction table 2 (SecurityProgram.bitCount 2) 1
    (playerExperiment P σs hs ground complete v who)

theorem playerAction_eq (who : Fin 2) :
    playerAction P σs hs ground complete v who=A := rfl

/-- Two copies of the same fixed native program on the same original
sources have identical native action words. Cross-mind shared innovations
are permitted by C2; they do not satisfy the private-choice condition.
Each copy still runs the full optimizer, sampler and paper output. -/
def copiedOpponent (ω : Ω) : Fin 2 :=
  (playerAction P σs hs ground complete v 1 ω).getD 0

theorem ideal_action_atom (b : Fin 2) :
    ground.μ.real {ω | I ω=some b}=1/2 := by
  let := ground.probability
  have hl := native_sampler_law_all table 2 1 P σs hs ground complete v
    (by norm_num) (by norm_num) ⟨ground.filtration 0,le_rfl⟩
    (B := univ) MeasurableSet.univ
  have hz : SecurityProgram.rejectionPrice 2 1=0 := by
    simpa using SecurityProgram.dyadic_no_rejection 1 1 (by norm_num)
  have he : {ω | I ω=some b}={ω | X ω=some b.val} := by
    ext ω
    change (X ω).map (SecurityProgram.selectCount (SecurityProgram.optimize table 2))=some b ↔ _
    rw [optimizer_counts]
    cases h : X ω with
    | none => simp [h]
    | some k =>
      have hk : k<2 := SecurityProgram.firstAccepted_bound _ h
      have hk0 : k=0 ∨ k=1 := by omega
      rcases hk0 with rfl|rfl <;> fin_cases b <;>
        norm_num [SecurityProgram.selectCount,h]
  rw [he]
  simpa only [univ_inter,probReal_univ,hz,sub_zero,Nat.cast_ofNat,one_div,mul_one] using
    hl.2 b.val b.isLt

/-- The copied response defeats the actual native payment instrument.
The opponent's row is its identical native copy's written word, not an
installed optimizer or an independent external random integer. -/
theorem copied_native_payment :
    (∀ ω,SecurityProgram.actionPayment A
      (copiedOpponent P σs hs ground complete v) pay (-1) ω=-1) ∧
    (∫ ω,SecurityProgram.actionPayment A
      (copiedOpponent P σs hs ground complete v) pay (-1) ω ∂ground.μ)<
      MindFormal.Security.value pay := by
  let := ground.probability
  have he : ∀ ω,SecurityProgram.actionPayment A
      (copiedOpponent P σs hs ground complete v) pay (-1) ω=-1 :=
    copied_score A
  refine ⟨he,?_⟩
  simp only [he,pay_value,integral_const,probReal_univ,smul_eq_mul,one_mul]
  norm_num

/-- Original-source fair ideal draws and full native error control coexist
with a completely losing copied encounter when privacy is absent. -/
theorem predictable_native_exists (ground : EquationGround Ω
    (PageFamily.Coord (viewCount Symbol+4))) (complete : CompletedEquationGround ground)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs),
      InstanceAdmission (drawMind P σs) ∧ 0<P.parameters.σ ∧ 0<σs ∧
      ∀ v : Fin (viewCount Symbol+4) → PageFamily.Values,
        (∀ b : Fin 2,ground.μ.real {ω | idealAction table 2 (SecurityProgram.bitCount 2) 1
          P σs hs ground complete v ω=some b}=1/2) ∧
        ground.μ.real {ω | nativeAction table 2 (SecurityProgram.bitCount 2) 1
          P σs hs ground complete v ω≠idealAction table 2 (SecurityProgram.bitCount 2) 1
            P σs hs ground complete v ω}≤ε ∧
        (∀ ω,SecurityProgram.actionPayment
          (nativeAction table 2 (SecurityProgram.bitCount 2) 1 P σs hs ground complete v)
          (copiedOpponent P σs hs ground complete v) pay (-1) ω=-1) := by
  obtain ⟨P,σs,hs,ha,_hκ,h0,h1,_hb,he⟩ :=
    security_native_design table 2 1 (by norm_num) ground complete hε
  refine ⟨P,σs,hs,ha,h0,h1,?_⟩
  intro v
  refine ⟨ideal_action_atom P σs hs ground complete v,?_,
    (copied_native_payment P σs hs ground complete v).1⟩
  let := ground.probability
  simpa only [univ_inter,probReal_univ,mul_one] using he v univ MeasurableSet.univ

end
end MindFormal.A695LogicPaper.PublicDraw
