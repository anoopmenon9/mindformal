import MindFormal.Run.OwnCorridor
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The coordinatewise closure used in OC1.13. Each value kind and horizon
keeps its own coefficient bound, start and residual allowance; taking unrelated
coordinate maxima is unnecessary. The drift bound is required only on the box. -/
theorem absolute_writer_closure (G : PhysicalGlobalData N n T Λ) {D : Type*} [Finite D]
    (coord : D → CoordinateIndex (Fin N) n T Λ) (hfloor : ∀ c, mindFloor (coord c)=false)
    {H U : ℝ≥0} (hUH : U ≤ H) (F b cap : D → ℝ)
    (hF : ∀ c, 0 ≤ F c) (hb : ∀ c, 0 ≤ b c)
    (coeff : ∀ t ≤ U, (∀ c, |G.state t (coord c)| ≤ cap c) →
      ∀ c, |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (coord c)| ≤ F c)
    (noise : ∀ t ≤ U, ∀ c, |G.driver t (coord c)| ≤ b c)
    (close : ∀ c, |G.state 0 (coord c)|+F c*H+b c < cap c) :
    ∀ t ≤ U, ∀ c, |G.state t (coord c)| < cap c ∧
      |G.state t (coord c)-G.state 0 (coord c)| ≤ F c*t+b c := by
  let f := fun (t : ℝ≥0) c ↦ |G.state t (coord c)|
  have initial (c : D) : f 0 c ≤ cap c := by
    dsimp [f]
    have hh := close c
    linarith [mul_nonneg (hF c) H.coe_nonneg,hb c]
  have increment (t : ℝ≥0) (ht : t ≤ U)
      (hp : ∀ s ≤ t, ∀ c, f s c ≤ cap c) (c : D) :
      |G.state t (coord c)-G.state 0 (coord c)| ≤ F c*t+b c := by
    have hi := G.coord_bound (coord c) (hfloor c) t.coe_nonneg (K := F c) (fun s hs ↦ by
      let r : ℝ≥0 := ⟨s,hs.1.le⟩
      exact coeff r (hs.2.le.trans ht) (hp r hs.2.le) c)
    simp only [Real.toNNReal_coe] at hi
    exact hi.trans (add_le_add le_rfl (noise t ht c))
  have strict := continuous_prefix_barrier (T := U) f cap
    (fun c ↦ (((continuous_apply (coord c)).comp G.state.continuous).comp continuous_subtype_val).abs)
    initial (fun t ht hp s hs c ↦ by
      have hi := increment s (hs.trans ht) (fun r hr ↦ hp r (hr.trans hs)) c
      have ha : |G.state s (coord c)| ≤
          |G.state s (coord c)-G.state 0 (coord c)|+|G.state 0 (coord c)| := by
        simpa only [sub_add_cancel] using abs_add_le (G.state s (coord c)-G.state 0 (coord c)) (G.state 0 (coord c))
      have hst : F c*(s:ℝ) ≤ F c*H := mul_le_mul_of_nonneg_left ((hs.trans ht).trans hUH) (hF c)
      have hc := close c
      dsimp only [f]
      linarith)
  intro t ht c
  exact ⟨strict t ht c,increment t ht (fun s hs c ↦ (strict s (hs.trans ht) c).le) c⟩

end
end MindFormal.LeadConfidence
