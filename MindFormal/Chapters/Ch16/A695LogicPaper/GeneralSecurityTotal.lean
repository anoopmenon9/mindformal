import MindFormal.Chapters.Ch16.A695LogicPaper.GeneralSecurityPayment
import MindFormal.Tools.A695LogicPaper.ConditionalTransfer

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.GeneralSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal BigOperators
local instance generalSecurityTotalLocal1 : MeasurableSpace (Option ℕ) := ⊤
local instance generalSecurityTotalLocal2 : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ trivial⟩
local instance generalSecurityTotalLocal3 (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance generalSecurityTotalLocal4 (k : ℕ) : MeasurableSingletonClass (Option (Fin (k+1))) :=
  ⟨fun _ ↦ trivial⟩

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit (PageFamily.Coord (viewCount Symbol+4)))

local notation "X" => plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
  P σs E
local notation "A" => nativeAction estimate Q (SecurityProgram.bitCount Q) attempts E
local notation "I" => idealAction estimate Q (SecurityProgram.bitCount Q) attempts
  P σs E

open PrivateSecurity (executionPrice)

include hs in
/-- CRS.7 at the actual scoring instrument. Initialization and paper-mark
calibrations, all native operations and draws, rejection and the actual
conditional processing loss are separately charged. Failure outcomes remain
inside the same bounded payment interval. -/
theorem native_total_security
    (C : ProgramCoefficients P σs E
      (initialTape estimate Q (SecurityProgram.bitCount Q) attempts) drawView bitGlyph
      (.write 1 ((initialTape estimate Q (SecurityProgram.bitCount Q) attempts).view 1))
      RandomInput.table)
    (hzero : ∀ᵐ ω ∂E.ground.μ,generalProgramReady P σs E
      (initialTape estimate Q (SecurityProgram.bitCount Q) attempts) drawView bitGlyph
      (.write 1 ((initialTape estimate Q (SecurityProgram.bitCount Q) attempts).view 1))
      RandomInput.table 0 ω)
    (hH : (deadline estimate Q (SecurityProgram.bitCount Q) attempts : ℝ≥0)≤E.horizon)
    (hQ : 1≤Q) (hr : 0<attempts)
    (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; E.ground.filtration 0)})
    (opponent : Ω → Fin (n+1)) (hopp : Measurable opponent)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U εpay : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U)
    (hestimate : ∀ i b,L≤(estimate i b : ℝ) ∧ (estimate i b : ℝ)≤U)
    (hcal : ∀ i b,|(estimate i b : ℝ)-pay i b|≤εpay)
    (hprivate : ∀ k,k<Q → ∀ b,
      E.ground.μ[({ω | X ω=some k} ∩ {ω | opponent ω=b}).indicator
        (fun _ ↦ (1 : ℝ))|information.val]=ᵐ[E.ground.μ]
      (fun ω ↦ E.ground.μ[({ω | X ω=some k}).indicator
        (fun _ ↦ (1 : ℝ))|information.val] ω*
        E.ground.μ[({ω | opponent ω=b}).indicator
          (fun _ ↦ (1 : ℝ))|information.val] ω))
    (actual loss : Ω → ℝ) (ha : Integrable actual E.ground.μ) (hl : Integrable loss E.ground.μ)
    (hactual : ∀ ω,L≤actual ω ∧ actual ω≤U)
    (initBad paperBad : Set Ω) (hinitm : MeasurableSet initBad) (hpaperm : MeasurableSet paperBad)
    (εinit εpaper Cproc : ℝ)
    (hinit : ∀ B : Set Ω,MeasurableSet[information.val] B →
      E.ground.μ.real (B ∩ initBad)≤εinit*E.ground.μ.real B)
    (hpaper : ∀ B : Set Ω,MeasurableSet[information.val] B →
      E.ground.μ.real (B ∩ paperBad)≤εpaper*E.ground.μ.real B)
    (hread : ∀ ω,ω∉initBad ∪ paperBad →
      actual ω=SecurityProgram.actionPayment A opponent pay L ω)
    (hcost : E.ground.μ[loss|information.val]≤ᵐ[E.ground.μ] (fun _ ↦ Cproc)) :
    (fun _ ↦ MindFormal.Security.value pay-2*εpay-(U-L)*
      ((m : ℝ)/(Q : ℝ)+εinit+executionPrice estimate Q attempts P σs+εpaper+
        SecurityProgram.rejectionPrice Q attempts)-Cproc)≤ᵐ[E.ground.μ]
      E.ground.μ[(fun ω ↦ actual ω-loss ω)|information.val] := by
  let := E.ground.probability
  have hinfo : information.val≤(mΩ) := information.property.trans (E.ground.filtration.le 0)
  have hR : 0≤U-L := sub_nonneg.mpr ((hp 0 0).1.trans (hp 0 0).2)
  let threshold := MindFormal.Security.value pay-2*εpay-(U-L)*
    ((m : ℝ)/(Q : ℝ)+executionPrice estimate Q attempts P σs+
      SecurityProgram.rejectionPrice Q attempts)
  have hgross := native_gross_security estimate Q attempts P σs hs E C hzero hH
    hQ hr information opponent hopp pay L U εpay hp hestimate hcal hprivate
  have hmA := nativeAction_measurable estimate Q (SecurityProgram.bitCount Q) attempts
    E
  have hi := SecurityProgram.actionPayment_integrable E.ground.μ A opponent hmA hopp pay L U hp
  have hn := SecurityProgram.conditional_calibrated_payment E.ground.μ information.val hinfo
    actual (SecurityProgram.actionPayment A opponent pay L) ha hi
    (initBad ∪ paperBad) (hinitm.union hpaperm) (U-L) (εinit+εpaper) threshold hR
    (by
      intro ω
      have hb := SecurityProgram.actionPayment_bounds A opponent pay L U hp ω
      have hc := hactual ω
      linarith) hread
    (by
      intro B hB
      rw [inter_union_distrib_left]
      exact (measureReal_union_le _ _).trans
        (((add_le_add (hinit B hB) (hpaper B hB))).trans_eq (by ring))) hgross
  have hnet := SecurityProgram.conditional_net_payment E.ground.μ information.val actual loss
    ha hl (threshold-(U-L)*(εinit+εpaper)) Cproc hn hcost
  have he : MindFormal.Security.value pay-2*εpay-(U-L)*
      ((m : ℝ)/(Q : ℝ)+εinit+executionPrice estimate Q attempts P σs+εpaper+
        SecurityProgram.rejectionPrice Q attempts)-Cproc=
      (threshold-(U-L)*(εinit+εpaper))-Cproc := by
    dsimp only [threshold]
    ring
  rw [he]
  exact hnet

end
end MindFormal.A695LogicPaper.GeneralSecurity
