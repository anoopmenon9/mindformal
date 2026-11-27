import MindFormal.Example.A699Shared.UniformSeedTargets
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ}

/-- Exact native reference activity bounds from complete target
envelopes, with the nonzero seeded entrance retained. -/
theorem seed_reference_envelope (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a r : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (H : ℝ≥0) (i : Fin N)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (horder : lo ≤ hi)
    (henv : ∀ t ∈ Icc (0 : ℝ) H,
      let C := Calendar.constant U hU
      let z : PhysicalState N 1 Unit Unit := ⟨seedState W a r,seedState_physical W a r ha hr⟩
      (C.reference P z).target i t ∈ Icc lo hi) :
    ∀ t ∈ Icc (0 : ℝ) H,
      referenceActivity P.ν lo (a i) t ≤ idealActivity P W U hU a ha t i ∧
      idealActivity P W U hU a ha t i ≤ referenceActivity P.ν hi (a i) t := by
  let C := Calendar.constant U hU
  let z : PhysicalState N 1 Unit Unit := ⟨seedState W a r,seedState_physical W a r ha hr⟩
  let R := C.reference P z
  intro t ht
  have h := R.activity_from_bounds i (a := 0) le_rfl ht.1 hlo hhi horder
    (le_rfl : (0 : ℝ) ≤ 0) (fun s hs ↦ henv s ⟨hs.1.le,hs.2.trans ht.2⟩)
    (by intro s _; change |(0 : ℝ)-0| ≤ 0; norm_num)
  have h0 : mindActivity (R.state 0) i = a i := by rw [physicalGlobal_state_zero]; rfl
  have hν : R.data.activity.ν = (P.ν : ℝ) := coefficients_nu N P 1
  have he : mindActivity (R.state t) i = idealActivity P W U hU a ha t i := by
    rw [reference_activity_trace_global P W U hU a ha r hr ht.1]
    rfl
  simpa only [h0,hν,sub_zero,mul_zero,add_zero,he] using h

theorem referenceActivity_ceiling {ν t x u b : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hx : x ≤ b) (hu : u ≤ b) : referenceActivity ν u x t ≤ b := by
  have h0 := (Real.exp_pos (-ν*t)).le
  have h1 : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hxu := mul_le_mul_of_nonneg_right hx h0
  have huu := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h1)
  dsimp [referenceActivity]
  nlinarith

theorem referenceActivity_floor {ν t x u b : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hx : b ≤ x) (hu : b ≤ u) : b ≤ referenceActivity ν u x t := by
  have h0 := (Real.exp_pos (-ν*t)).le
  have h1 : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hxu := mul_le_mul_of_nonneg_right hx h0
  have huu := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h1)
  dsimp [referenceActivity]
  nlinarith

theorem referenceActivity_crossing {ν H α u D : ℝ} (hν : 0 ≤ ν) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hgap : 4 * D ≤ (u - α) * (1 - Real.exp (-ν * H))) :
    α+3*D ≤ referenceActivity ν u (α-D) H := by
  have h1 : Real.exp (-ν*H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := mul_le_mul_of_nonneg_left h1 hD
  dsimp [referenceActivity]
  nlinarith

end
end MindFormal.A699Shared
