import MindFormal.Example.LeadConfidence.Coordinates
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A sharper nonanswer cap uses the complete target bound on the closed
box. It is derived from reflection and the actual auxiliary innovation;
in particular zero reference support need not be bounded by 1-g. -/
theorem nonanswer_activity_cap (G : PhysicalGlobalData N n T Λ)
    (U : ℝ≥0) (i : Fin N) {M b : ℝ}
    (target : ∀ t ≤ U, G.target i t ≤ M)
    (noise : ∀ t ≤ U, |G.driver t (.inr (.inl i))| ≤ b) :
    ∀ t ≤ U, mindActivity (G.state t) i ≤ max (mindActivity (G.state 0) i) M+2*b := by
  intro t ht
  have hx := G.activity_near_targetConv i (t1 := t)
    (fun s hs ↦ noise s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht))
    t ⟨t.coe_nonneg,le_rfl⟩
  have hh := expConv_bounds G.data.activity.ν_pos t.coe_nonneg ((G.realPath 0).property.1 i)
    (G.target_integrable i t.coe_nonneg) (fun s _ ↦ (G.target_bounds i s).1)
    (fun s hs ↦ by
      have hh := target s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
      simpa only [Real.coe_toNNReal _ hs.1] using hh)
  have hd := (abs_le.mp hx).2
  have hh' : G.targetConv i t ≤ max (mindActivity (G.state 0) i) M := hh.2
  linarith

end
end MindFormal.LeadConfidence
