import MindFormal.Chapters.Ch16.A695LogicPaper.GeneralSecurityOutcomes
import MindFormal.Chapters.Ch16.A695LogicPaper.GeneralSecuritySampler
import MindFormal.Tools.A695LogicPaper.ConditionalSelection
import MindFormal.Tools.A695LogicPaper.ActionPayment
import MindFormal.Tools.A695LogicPaper.CalibratedGrid
import MindFormal.Chapters.Ch16.A695LogicPaper.NativeSecurityPayment

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.GeneralSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal BigOperators
local instance generalSecurityPaymentLocal1 : MeasurableSpace (Option ℕ) := ⊤
local instance generalSecurityPaymentLocal2 : MeasurableSingletonClass (Option ℕ) :=
  ⟨fun _ ↦ trivial⟩
local instance generalSecurityPaymentLocal3 (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance generalSecurityPaymentLocal4 (k : ℕ) :
    MeasurableSingletonClass (Option (Fin (k+1))) :=
  ⟨fun _ ↦ trivial⟩

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit (PageFamily.Coord (viewCount Symbol+4)))

open PrivateSecurity (executionPrice)

local notation "X" => plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
  P σs E
local notation "A" => nativeAction estimate Q (SecurityProgram.bitCount Q) attempts E
local notation "I" => idealAction estimate Q (SecurityProgram.bitCount Q) attempts
  P σs E

include hs in
/-- The integer, grid and action are outputs of the full native program.
The only residual opponent assumption is the printed conditional privacy
identity. Every ordinary scan, completion and Draw exit is in executionPrice. -/
theorem native_gross_security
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
          (fun _ ↦ (1 : ℝ))|information.val] ω)) :
    (fun _ ↦ MindFormal.Security.value pay-2*εpay-(U-L)*
      ((m : ℝ)/(Q : ℝ)+executionPrice estimate Q attempts P σs+
        SecurityProgram.rejectionPrice Q attempts))≤ᵐ[E.ground.μ]
      E.ground.μ[SecurityProgram.actionPayment A opponent pay L|information.val] := by
  let := E.ground.probability
  have hinfo : information.val≤(mΩ) := information.property.trans (E.ground.filtration.le 0)
  have hR : 0≤U-L := sub_nonneg.mpr ((hp 0 0).1.trans (hp 0 0).2)
  let threshold := MindFormal.Security.value pay-2*εpay-(U-L)*((m : ℝ)/(Q : ℝ))
  have hsec : ∀ b,threshold≤∑ i,
      MindFormal.Security.gridMixture (SecurityProgram.computedGrid estimate Q) i*pay i b := by
    intro b
    exact (SecurityProgram.calibrated_computed_security pay estimate hQ εpay (U-L) hR hcal
      (SecurityProgram.interval_oscillation (fun i b ↦ (estimate i b : ℝ)) L U hestimate)).trans
        (MindFormal.Security.worst_le pay _ b)
  have hreject : 0≤SecurityProgram.rejectionPrice Q attempts ∧
      SecurityProgram.rejectionPrice Q attempts≤1 := by
    rcases eq_or_lt_of_le hQ with he|he
    · subst Q
      rw [(SecurityProgram.pure_grid_no_draws attempts hr).2.2]
      norm_num
    · exact ⟨(SecurityProgram.rejectionPrice_le Q attempts he).1,
        (SecurityProgram.rejectionPrice_le Q attempts he).2.trans
          (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hmX := planned_measurable estimate Q (SecurityProgram.bitCount Q) attempts
    P σs E
  have hmA := nativeAction_measurable estimate Q (SecurityProgram.bitCount Q) attempts
    E
  have hmI := idealAction_measurable estimate Q (SecurityProgram.bitCount Q) attempts
    P σs E
  have hi := SecurityProgram.actionPayment_integrable E.ground.μ I opponent hmI hopp pay L U hp
  have ha := SecurityProgram.actionPayment_integrable E.ground.μ A opponent hmA hopp pay L U hp
  have hideal := SecurityProgram.conditional_selected_payment E.ground.μ information.val hinfo
    (SecurityProgram.computedGrid estimate Q) hQ X opponent hmX hopp
    (fun _ _ h ↦ SecurityProgram.firstAccepted_bound _ h) pay L U
    (SecurityProgram.rejectionPrice Q attempts) threshold hp hreject hsec
    (fun _ hB ↦ native_sampler_law_all estimate Q attempts P σs hs E
      hQ hr information hB) hprivate
  have hice : (fun _ ↦ threshold-(U-L)*SecurityProgram.rejectionPrice Q attempts)≤ᵐ[E.ground.μ]
      E.ground.μ[SecurityProgram.actionPayment I opponent pay L|information.val] := hideal
  have hm : MeasurableSet {ω | A ω≠I ω} := (measurableSet_eq_fun hmA hmI).compl
  have hn := SecurityProgram.conditional_priced_payment E.ground.μ information.val hinfo
    (SecurityProgram.actionPayment A opponent pay L)
    (SecurityProgram.actionPayment I opponent pay L) ha hi {ω | A ω≠I ω} hm (U-L)
    (executionPrice estimate Q attempts P σs)
    (threshold-(U-L)*SecurityProgram.rejectionPrice Q attempts) hR
    (by
      intro ω
      have h₁ := SecurityProgram.actionPayment_bounds I opponent pay L U hp ω
      have h₂ := SecurityProgram.actionPayment_bounds A opponent pay L U hp ω
      linarith)
    (by
      intro ω hω
      have he : A ω=I ω := not_ne_iff.mp hω
      simp only [SecurityProgram.actionPayment,he])
    (by
      intro B hB
      have h := action_error estimate Q (SecurityProgram.bitCount Q) attempts
        P σs hs E C hzero hH (by omega) (information.property _ hB)
      exact h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg))
    (by
      intro B hB
      have h := integral_mono_ae (μ := E.ground.μ.restrict B) (integrable_const
        (threshold-(U-L)*SecurityProgram.rejectionPrice Q attempts)).integrableOn
        integrable_condExp.integrableOn (ae_restrict_of_ae hice)
      rw [setIntegral_const,smul_eq_mul,setIntegral_condExp hinfo hi hB] at h
      simpa only [mul_comm] using h)
  have he : MindFormal.Security.value pay-2*εpay-(U-L)*
      ((m : ℝ)/(Q : ℝ)+executionPrice estimate Q attempts P σs+
        SecurityProgram.rejectionPrice Q attempts)=
      (threshold-(U-L)*SecurityProgram.rejectionPrice Q attempts)-
        (U-L)*executionPrice estimate Q attempts P σs := by
    dsimp only [threshold]
    ring
  rw [he]
  exact hn

end
end MindFormal.A695LogicPaper.GeneralSecurity
