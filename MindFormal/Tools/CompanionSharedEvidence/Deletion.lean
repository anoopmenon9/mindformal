import MindFormal.Tools.CompanionSocial.FairBit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set
open scoped ENNReal

theorem deletion_information {I X : Type*} (information : I → Set X) (removed : I) :
    (⋂ i, information i) ⊆ ⋂ i, ⋂ (_ : i ≠ removed), information i := by
  intro x hx
  exact mem_iInter₂.mpr (fun i _ ↦ mem_iInter.mp hx i)

def xorSquareRisk {R : Type*} [MeasurableSpace R] (B : CompanionSocial.BitRecord R)
    (kept : R → Bool) (estimate : R → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((estimate z.1-
    if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0)^2) ∂B.jointLaw

/-- The missing bit remains fair given the ENTIRE retained record, including
the retained bit and all allowed subsequent probe histories. Flipping that
fair bit by a measurable retained bit leaves XOR fair. -/
theorem surviving_xor_lower {R : Type*} [MeasurableSpace R]
    (B : CompanionSocial.BitRecord R) (fair : ∀ᵐ r ∂B.recordLaw, B.posterior r = 1/2)
    (kept : R → Bool) (hk : Measurable kept) (estimate : R → ℝ) (he : Measurable estimate) :
    (1/4 : ℝ≥0∞) ≤ xorSquareRisk B kept estimate := by
  have htarget : Measurable (fun z : R × Bool ↦
      if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun b : Bool × Bool ↦
      if Bool.xor b.1 b.2 then (1 : ℝ) else 0)).comp
      ((hk.comp measurable_fst).prodMk measurable_snd)
  have eq : xorSquareRisk B kept estimate = CompanionSocial.squareRisk B estimate := by
    rw [xorSquareRisk,CompanionSocial.squareRisk]
    rw [CompanionSocial.bitRecord_lintegral B
      (fun z : R × Bool ↦ ENNReal.ofReal ((estimate z.1-
        if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0)^2))
      (((he.comp measurable_fst).sub htarget).pow_const 2).ennreal_ofReal]
    rw [CompanionSocial.bitRecord_lintegral]
    · apply lintegral_congr_ae
      filter_upwards [fair] with r hr
      rw [hr]
      cases kept r
      · norm_num
      · norm_num
        ac_rfl
    · have hbit : Measurable (fun z : R × Bool ↦ if z.2 then (1 : ℝ) else 0) :=
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp measurable_snd
      exact (((he.comp measurable_fst).sub hbit).pow_const 2).ennreal_ofReal
  rw [eq]
  have lower := CompanionSocial.square_lower B univ MeasurableSet.univ
    (fair.mono fun _ h _ ↦ h) estimate he
  simpa using lower

def pairedSquareRisk (Q : Measure (Bool × Bool)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (((if z.1 then (1 : ℝ) else 0)-
    (if z.2 then (1 : ℝ) else 0))^2) ∂Q

theorem paired_square_eq_error (Q : Measure (Bool × Bool)) :
    pairedSquareRisk Q = Q {z | z.1 ≠ z.2} := by
  have eq : (fun z : Bool × Bool ↦ ENNReal.ofReal
      (((if z.1 then (1 : ℝ) else 0)-(if z.2 then (1 : ℝ) else 0))^2)) =
      {z : Bool × Bool | z.1 ≠ z.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext ⟨a,b⟩; cases a <;> cases b <;> norm_num
  rw [pairedSquareRisk,eq,lintegral_indicator_const (Set.to_countable _).measurableSet]
  simp

end
end MindFormal.CompanionSharedEvidence
