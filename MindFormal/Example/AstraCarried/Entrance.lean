import MindFormal.Example.AstraCarried.Pricing
import MindFormal.Run.AstraCarried.Entrance

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory CoholdingCertificate
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- The priced preparation supplies a positive event known at the cut
for the same experiment that will receive the later probe. The event only
restricts its carried physical state; no future success is conditioned on. -/
theorem priced_entrance (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (c H : ℝ≥0) (hc : 0 < c) (hcH : c ≤ H)
    (D : Preparation (C.setting hn P e he G hG c)) :
    ∃ b : ℝ, 0 < b ∧ 0 < D.price _ (fun _ ↦ e) b ∧
      D.price _ (fun _ ↦ e) b ≤ G.μ.real
        (entrance (C.experiment hn P e he G hG H) c
          (D.path ⟨c, c.coe_nonneg, le_rfl⟩) D.clearance) := by
  let E := C.experiment hn P e he G hG H
  let S := C.setting hn P e he G hG c
  obtain ⟨b, hb, hpos, hprice⟩ := D.positive_price _ hc (fun _ ↦ e)
    (fun _ ↦ he) (scalarLoading_apply N n he)
  refine ⟨b, hb, hpos, hprice.trans ?_⟩
  let := G.probability
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [setting_prefix_same_run C hn P e he G hG c H hcH]
    with ω heq hω
  change (E.supportHistory ω).toFinite c = (S.actual ω).toFinite c at heq
  have hstate : (E.supportHistory ω).state c = (S.actual ω).state c := by
    rw [physicalGlobal_state_eq (E.supportHistory ω) c c ⟨c.coe_nonneg, le_rfl⟩,
      physicalGlobal_state_eq (S.actual ω) c c ⟨c.coe_nonneg, le_rfl⟩]
    rw [heq]
  change ‖(E.supportHistory ω).state c - D.path ⟨c, c.coe_nonneg, le_rfl⟩‖ < D.clearance
  rw [hstate]
  exact hω.2 c ⟨c.coe_nonneg, le_rfl⟩

/-- A derived deterministic bank error may be added to the paid tube
radius. The resulting state event is still known at the acquisition cut. -/
theorem priced_nearby_entrance (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (c H : ℝ≥0) (hc : 0 < c) (hcH : c ≤ H)
    (D : Preparation (C.setting hn P e he G hG c))
    (z : MindState (Fin N) n Unit Unit) {δ : ℝ}
    (hz : D.clearance + ‖D.path ⟨c, c.coe_nonneg, le_rfl⟩ - z‖ ≤ δ) :
    0 < G.μ.real (entrance (C.experiment hn P e he G hG H) c z δ) := by
  let := G.probability
  obtain ⟨b, _, hp, hb⟩ := priced_entrance C hn P he G hG c H hc hcH D
  apply hp.trans_le (hb.trans _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have ht := dist_triangle
    (((C.experiment hn P e he G hG H).supportHistory ω).state c)
    (D.path ⟨c, c.coe_nonneg, le_rfl⟩) z
  simp only [dist_eq_norm] at ht
  change ‖((C.experiment hn P e he G hG H).supportHistory ω).state c -
    D.path ⟨c, c.coe_nonneg, le_rfl⟩‖ < D.clearance at hω
  change ‖((C.experiment hn P e he G hG H).supportHistory ω).state c - z‖ < δ
  linarith

end
end MindFormal.AstraCarried
