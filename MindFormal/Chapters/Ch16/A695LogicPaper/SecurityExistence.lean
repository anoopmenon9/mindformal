import MindFormal.Chapters.Ch16.A695LogicPaper.SecurityDesign
import MindFormal.Tools.A695LogicPaper.SecurityTolerance

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.PrivateSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic Logic.L82.Paper
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
local instance securityExistenceLocal1 (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤

/-- For a given calibrated finite table and positive gross tolerance,
choose a finite dyadic grid, then one strictly positive admitted native mind.
All optimizing, candidate assembly, cumulative selection and final words are
that mind's own paper work on its original private activity innovations. -/
theorem native_approximate_security {m n : ℕ}
    (estimate : Fin (m+1) → Fin (n+1) → ℚ)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U εpay : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U)
    (hestimate : ∀ i b,L≤(estimate i b : ℝ) ∧ (estimate i b : ℝ)≤U)
    (hcal : ∀ i b,|(estimate i b : ℝ)-pay i b|≤εpay)
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
    (complete : CompletedEquationGround ground) {ε : ℝ} (hε : 0<ε) :
    ∃ (digits : ℕ) (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ)
      (hs : P.parameters.σ≤σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=paperDelivery (viewCount Symbol) ∧
      0<P.parameters.σ ∧ 0<σs ∧
      ∀ (v : Fin (viewCount Symbol+4) → PageFamily.Values)
        (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; ground.filtration 0)})
        (opponent : Ω → Fin (n+1)),Measurable opponent →
        let X := plannedAcceptance estimate (2^digits) (SecurityProgram.bitCount (2^digits)) 1
          P σs hs ground complete v
        (∀ k,k<2^digits → ∀ b,
          ground.μ[({ω | X ω=some k} ∩ {ω | opponent ω=b}).indicator
            (fun _ ↦ (1 : ℝ))|information.val]=ᵐ[ground.μ]
          (fun ω ↦ ground.μ[({ω | X ω=some k}).indicator
            (fun _ ↦ (1 : ℝ))|information.val] ω*
            ground.μ[({ω | opponent ω=b}).indicator
              (fun _ ↦ (1 : ℝ))|information.val] ω)) →
        (fun _ ↦ MindFormal.Security.value pay-2*εpay-ε)≤ᵐ[ground.μ]
          ground.μ[SecurityProgram.actionPayment
            (nativeAction estimate (2^digits) (SecurityProgram.bitCount (2^digits)) 1
              P σs hs ground complete v) opponent pay L|information.val] := by
  have hR : 0≤U-L := sub_nonneg.mpr ((hp 0 0).1.trans (hp 0 0).2)
  obtain ⟨digits,hQ,hgrid,hreject⟩ := SecurityProgram.finite_grid_tolerance m (U-L) hR
    (half_pos hε)
  let δ := ε/(2*((U-L)+1))
  have hd : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨P,σs,hs,had,hκ,hσ,hσs,hprice,_⟩ :=
    security_native_design estimate (2^digits) 1 hQ ground complete hd
  refine ⟨digits,P,σs,hs,had,hκ,hσ,hσs,?_⟩
  intro v information opponent hopp
  dsimp only
  intro hprivate
  have hn := native_gross_security estimate (2^digits) 1 P σs hs ground complete v hQ
    (by omega) information opponent hopp pay L U εpay hp hestimate hcal hprivate
  have heq : (2*((U-L)+1))*δ=ε := by dsimp only [δ]; field_simp
  have hmul := mul_le_mul_of_nonneg_left hprice.le hR
  have hsmall : (U-L)*executionPrice estimate (2^digits) 1 P σs<ε/2 := by nlinarith
  filter_upwards [hn] with ω hω
  rw [hreject] at hω
  nlinarith

end
end MindFormal.A695LogicPaper.PrivateSecurity
