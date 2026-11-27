import MindFormal.Example.A695LogicPaper.TC7CueInstruction
import MindFormal.Example.A695LogicPaper.TC7InstructionCosts
import MindFormal.Tools.A695LogicPaper.TC7FiniteRates

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

def readStep : ℝ := cueGain 1/100000000

def phaseTolerance (ε : ℝ) : ℝ := ε*cueGain 0/1000

def quietFactor : ℝ := (writeGain : ℝ)*((focusDrive : ℝ)+86)

def quietClock : ℝ := 2*(quietFactor+3*(writeGain : ℝ)/2)

def quietNoise : ℝ := (22/5)*(quietFactor+3*(writeGain : ℝ)/2)+4

def auxiliaryFactor (ε : ℝ) : ℝ := (writeGain : ℝ)*
  (instructionLoad ε+(focusDrive : ℝ)+12*instructionRowCap ε+2)

def auxiliaryNoise (ε : ℝ) : ℝ := (22/5)*auxiliaryFactor ε+4

def cueWriteCoefficient (ε : ℝ) : ℝ := (writeGain : ℝ)*
  (cueLoad ε (phaseTolerance ε)+(focusDrive : ℝ)+2+13*(instructionRowCap ε+readStep))

def readWriteCoefficient (ε : ℝ) : ℝ := (writeGain : ℝ)*
  (cueLoad ε (phaseTolerance ε)+9/ε+24+(focusDrive : ℝ)+2+
    13*(instructionRowCap ε+1+readStep))

theorem read_step_bounds : readStep∈Ioc (0 : ℝ) (1/1000) ∧
    4*readStep ≤ cueGain 0/1000000 := by
  have h1 := cue_gain_margins.1
  have h01 := cue_gain_margins.2.1
  have hbound : cueGain 1 ≤ 4 := (le_abs_self _).trans (cue_gain_bound 1)
  unfold readStep
  exact ⟨⟨by positivity,by linarith⟩,by linarith⟩

theorem phase_tolerance_bounds {ε : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) :
    phaseTolerance ε∈Ioc (0 : ℝ) (1/1000) ∧ ε*cueGain 0∈Ioc (0 : ℝ) (1/100) := by
  have h0 : 0<cueGain 0 := by nlinarith [cue_gain_margins.1,cue_gain_margins.2.1]
  have hbound : cueGain 0 ≤ 4 := (le_abs_self _).trans (cue_gain_bound 0)
  have hmul := mul_le_mul_of_nonneg_left hbound hε.1.le
  have hD : 0<ε*cueGain 0 := mul_pos hε.1 h0
  unfold phaseTolerance
  exact ⟨⟨by positivity,by nlinarith [hε.2]⟩,⟨hD,by nlinarith [hε.2]⟩⟩

theorem plan_coefficients_nonneg {ε : ℝ} (hε : 0<ε) :
    0<quietClock ∧ 0<quietNoise ∧ 0<auxiliaryFactor ε ∧ 0<auxiliaryNoise ε ∧
      0 ≤ cueWriteCoefficient ε ∧ 0 ≤ readWriteCoefficient ε := by
  have h0 : 0<cueGain 0 := by nlinarith [cue_gain_margins.1,cue_gain_margins.2.1]
  have htol : 0<phaseTolerance ε := by unfold phaseTolerance; positivity
  have hQ := (cue_load_budget hε htol).1
  have h4 := instruction_load_nonneg ε
  have hMc : 0 ≤ instructionRowCap ε := quenchMatrixCap_nonneg
    (by norm_num [writeGain]) (by norm_num) (by norm_num)
    (add_nonneg h4 (by norm_num [focusDrive]))
  have hs := read_step_bounds.1.1
  have hm : 0<(writeGain : ℝ) := by norm_num [writeGain]
  have hd : 0 ≤ (focusDrive : ℝ) := by norm_num [focusDrive]
  refine ⟨by norm_num [quietClock,quietFactor,writeGain,focusDrive],
    by norm_num [quietNoise,quietFactor,writeGain,focusDrive],?_,?_,?_,?_⟩
  · unfold auxiliaryFactor
    positivity
  · unfold auxiliaryNoise auxiliaryFactor
    positivity
  · unfold cueWriteCoefficient
    positivity
  · unfold readWriteCoefficient
    positivity

/-- A plan contains only finite primitive parameters and numerical cost
inequalities. Native events, retained links, focus and answer labels are
proved later from these inequalities on the original run. -/
structure FiniteReadPlan (ε : ℝ) where
  ν : ℚ
  lam : ℚ
  hν : 0<ν
  hlam : 0<lam
  τ : ℝ
  L : ℝ
  b : ℝ
  τ_bounds : τ∈Ioc (0 : ℝ) (1/10)
  L_bounds : L∈Ioc (0 : ℝ) (1/10)
  b_pos : 0<b
  b_small : b ≤ min (1/1000) (min (ε*cueGain 0/100000000) (readStep/100))
  quiet_paid : quietClock*(1/(ν : ℝ)+1/(lam : ℝ))+quietNoise*b ≤ readStep
  auxiliary_paid : 2*auxiliaryFactor ε*(1/(ν : ℝ)+1/(lam : ℝ))+
    (33/10)*(writeGain : ℝ)+auxiliaryNoise ε*b ≤ 1/1000
  cue_write_paid : cueWriteCoefficient ε*τ+2*b<readStep
  read_write_paid : readWriteCoefficient ε*L+2*b<readStep
  fast_activity : Real.exp (-(ν : ℝ)*(τ/2)) ≤ phaseTolerance ε
  fast_trace : Real.exp (-(lam : ℝ)*(τ/2)) ≤ phaseTolerance ε
  short_read : (lam : ℝ)*L ≤ 1/1000
  arrival : Real.exp (-(ν : ℝ)*L) ≤ ε*cueGain 0/1000000

end
end MindFormal.A695LogicPaper.TC7
