import MindFormal.Example.A699Shared.NativeHorizon
import MindFormal.Example.A699Shared.QuietClocks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal

theorem compactFirstHit_prefix (H K : ℝ≥0) (hHK : H ≤ K) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) (y : C(HorizonTime (K : ℝ), ℝ))
    (heq : ∀ t, x t = y ⟨t, t.2.1, t.2.2.trans hHK⟩) :
    compactFirstHit K.coe_nonneg α y ≤ H ↔ compactFirstHit H.coe_nonneg α x ≤ H := by
  rw [compactFirstHit_le,compactFirstHit_le]
  have hsame (s : ℝ≥0) (hs : s ≤ H) :
      x.IccExtend H.coe_nonneg s = y.IccExtend K.coe_nonneg s := by
    let t : HorizonTime (H : ℝ) := ⟨s,s.coe_nonneg,hs⟩
    change x.IccExtend H.coe_nonneg (t : ℝ) = y.IccExtend K.coe_nonneg (t : ℝ)
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_val]
    exact (heq t).trans (Set.IccExtend_val K.coe_nonneg y
      ⟨t,t.2.1,t.2.2.trans hHK⟩).symm
  constructor <;> rintro ⟨s,hs,hα⟩ <;> refine ⟨s,hs,?_⟩
  · rwa [hsame s hs]
  · rwa [← hsame s hs]

variable {Ω I : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The native clock before an earlier deadline is unchanged by
extending observation. This uses full path uniqueness on the original
sources, with both writers and all activities still evolving. -/
theorem native_prefix_clocks (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (c H K : ℝ≥0) (hHK : H ≤ K) (α : ℝ) (concept : I → Fin N) :
    let E := C.experiment (by omega) P e he G hG (c+H)
    let F := C.experiment (by omega) P e he G hG (c+K)
    ∀ᵐ ω ∂G.μ, ∀ i,
      selectedClocks concept K α (stateWindow F c K ω) i ≤ H ↔
      selectedClocks concept H α (stateWindow E c H ω) i ≤ H := by
  intro E F
  filter_upwards [native_horizon_state C (by omega) P he G hG (c+H) (c+K)
    (add_le_add le_rfl hHK)] with ω hω i
  apply compactFirstHit_prefix H K hHK α
  intro t
  change mindActivity ((E.supportHistory ω).state (c+t)) (concept i) =
    mindActivity ((F.supportHistory ω).state (c+t)) (concept i)
  rw [hω (c+t) ⟨add_nonneg c.coe_nonneg t.2.1,add_le_add le_rfl t.2.2⟩]

theorem native_horizon_entrance (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (c H K : ℝ≥0) (hHK : H ≤ K) (z : CoholdingExample.State N) (δ : ℝ) :
    entrance (C.experiment (by omega) P e he G hG (c+H)) c z δ =ᵐ[G.μ]
      entrance (C.experiment (by omega) P e he G hG (c+K)) c z δ := by
  filter_upwards [native_horizon_state C (by omega) P he G hG (c+H) (c+K)
    (add_le_add le_rfl hHK)] with ω hω
  simp only [entrance,mem_ofPred_eq,hω c ⟨c.coe_nonneg,by simp⟩]

end
end MindFormal.A699Shared
