import MindFormal.Chapters.Ch07.PairingHistory
import MindFormal.Tools.A699Shared.CalibratedCurves
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- RC7.6 on the actual complete entering target of RC7.1--4's pairing
comparison. The carried links, trace, competitors and matched cue are
evaluated by the installed native history proof; the calibrated physical
first-hit event is constructed here. The reference holds the resulting
complete number, not a claim that the evolving native pool stays fixed. -/
theorem pairing_calibrated_probability {N n : ℕ} {V Λ J : Type*}
    [Fintype V] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n V Λ J} (A : InstanceAdmission I)
    {c0 i0 : Fin N} (hci : c0 ≠ i0) {P : PairingSchedule} (C : PairingComparison I c0 i0 P)
    {M γR : ℝ} {l0 : Λ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) (hc : ∀ r, I.presence r = r l0)
    (hres : ∀ r, I.residue r = γR * r l0) (hγR : 0 ≤ γR) (hψ : ∀ z, I.transform.ψ z = max z 0)
    {xh : ℝ} (hz1 : 1 / 2 ≤ xh + I.activity.g) (hz2 : xh + I.activity.g < 1 - I.activity.g)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {χ α : ℝ} (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let WN := pairCompose (fun h ↦ pairG lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L
        (pairRin P.x γp γg h)) (fun h ↦ pairJ lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
        (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L (pairRin P.x γp γg h)) P.count
    let S := xh * WN + γR * (pairRtest P.x γp γg P.count * Real.exp (-lam * P.delay))
    let Γ := 2 * M * (1 - I.β) * P.x * pairJr P.x γp γg lam P.L P.count
    let Lc := xh * ((∑ j ∈ (Finset.univ.erase c0).erase i0, mindRelation (C.path 0) j c0) / 2 *
      (1 + Real.exp (-Γ)))
    let zc := xh + I.activity.g
    let e := zc / (1 - zc) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun i ↦ if i = c0 then e else 0
    let Tactual := normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u 0 (C.probeEntry xh)) i0
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α Tactual 0 H t ω} =
      calibratedRecall I.activity.ν χ α
        (max ((1 - zc) * S / (I.activity.σ + S + Lc) - I.activity.g) 0) H := by
  intro lam γp γg WN S Γ Lc zc e u Tactual
  have ht : Tactual = max ((1 - zc) * S / (I.activity.σ + S + Lc) - I.activity.g) 0 :=
    (C.probe_target A hci gain_held value_held hc hres hγR hψ hz1 hz2).2.2.2
  rw [ht]
  rw [calibrated_reference_probability hB H I.activity.ν_pos hα hχ
    (le_max_right _ 0) (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα⟩)]
  have hH : (H : ℝ) ≤ 0 ↔ H = 0 := by
    constructor
    · intro h
      exact Subtype.ext (le_antisymm h H.coe_nonneg)
    · rintro rfl
      exact le_rfl
  unfold calibratedRecall
  simp only [hH]
  by_cases ha : α ≤ 0 <;> by_cases hz : H = 0 <;>
    simp only [ha, hz, ite_true, ite_false]

end
end MindFormal.A699Shared
