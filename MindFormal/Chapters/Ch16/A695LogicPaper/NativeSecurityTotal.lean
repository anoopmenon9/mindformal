import MindFormal.Chapters.Ch16.A695LogicPaper.NativeSecurityPayment
import MindFormal.Tools.A695LogicPaper.ConditionalTransfer

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.PrivateSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal BigOperators
local instance nativeSecurityTotalLocal1 : MeasurableSpace (Option ℕ) := ⊤
local instance nativeSecurityTotalLocal2 : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ trivial⟩
local instance nativeSecurityTotalLocal3 (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance nativeSecurityTotalLocal4 (k : ℕ) : MeasurableSingletonClass (Option (Fin (k+1))) :=
  ⟨fun _ ↦ trivial⟩

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values)

local notation "X" => plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
  P σs hs ground complete v
local notation "A" => nativeAction estimate Q (SecurityProgram.bitCount Q) attempts
  P σs hs ground complete v
local notation "I" => idealAction estimate Q (SecurityProgram.bitCount Q) attempts
  P σs hs ground complete v

/-- CRS.7 at the actual scoring instrument. Initialization and paper-mark
calibrations, all native operations and draws, rejection and the actual
conditional processing loss are separately charged. Failure outcomes remain
inside the same bounded payment interval. -/
theorem native_total_security (hQ : 1≤Q) (hr : 0<attempts)
    (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; ground.filtration 0)})
    (opponent : Ω → Fin (n+1)) (hopp : Measurable opponent)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U εpay : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U)
    (hestimate : ∀ i b,L≤(estimate i b : ℝ) ∧ (estimate i b : ℝ)≤U)
    (hcal : ∀ i b,|(estimate i b : ℝ)-pay i b|≤εpay)
    (hprivate : ∀ k,k<Q → ∀ b,
      ground.μ[({ω | X ω=some k} ∩ {ω | opponent ω=b}).indicator
        (fun _ ↦ (1 : ℝ))|information.val]=ᵐ[ground.μ]
      (fun ω ↦ ground.μ[({ω | X ω=some k}).indicator
        (fun _ ↦ (1 : ℝ))|information.val] ω*
        ground.μ[({ω | opponent ω=b}).indicator
          (fun _ ↦ (1 : ℝ))|information.val] ω))
    (actual loss : Ω → ℝ) (ha : Integrable actual ground.μ) (hl : Integrable loss ground.μ)
    (hactual : ∀ ω,L≤actual ω ∧ actual ω≤U)
    (initBad paperBad : Set Ω) (hinitm : MeasurableSet initBad) (hpaperm : MeasurableSet paperBad)
    (εinit εpaper Cproc : ℝ)
    (hinit : ∀ B : Set Ω,MeasurableSet[information.val] B →
      ground.μ.real (B ∩ initBad)≤εinit*ground.μ.real B)
    (hpaper : ∀ B : Set Ω,MeasurableSet[information.val] B →
      ground.μ.real (B ∩ paperBad)≤εpaper*ground.μ.real B)
    (hread : ∀ ω,ω∉initBad ∪ paperBad →
      actual ω=SecurityProgram.actionPayment A opponent pay L ω)
    (hcost : ground.μ[loss|information.val]≤ᵐ[ground.μ] (fun _ ↦ Cproc)) :
    (fun _ ↦ MindFormal.Security.value pay-2*εpay-(U-L)*
      ((m : ℝ)/(Q : ℝ)+εinit+executionPrice estimate Q attempts P σs+εpaper+
        SecurityProgram.rejectionPrice Q attempts)-Cproc)≤ᵐ[ground.μ]
      ground.μ[(fun ω ↦ actual ω-loss ω)|information.val] := by
  let := ground.probability
  have hinfo : information.val≤(mΩ) := information.property.trans (ground.filtration.le 0)
  have hR : 0≤U-L := sub_nonneg.mpr ((hp 0 0).1.trans (hp 0 0).2)
  let threshold := MindFormal.Security.value pay-2*εpay-(U-L)*
    ((m : ℝ)/(Q : ℝ)+executionPrice estimate Q attempts P σs+
      SecurityProgram.rejectionPrice Q attempts)
  have hgross := native_gross_security estimate Q attempts P σs hs ground complete v
    hQ hr information opponent hopp pay L U εpay hp hestimate hcal hprivate
  have hmA := nativeAction_measurable estimate Q (SecurityProgram.bitCount Q) attempts
    P σs hs ground complete v
  have hi := SecurityProgram.actionPayment_integrable ground.μ A opponent hmA hopp pay L U hp
  have hn := SecurityProgram.conditional_calibrated_payment ground.μ information.val hinfo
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
  have hnet := SecurityProgram.conditional_net_payment ground.μ information.val actual loss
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
end MindFormal.A695LogicPaper.PrivateSecurity
