import MindFormal.Equations.NativeReads
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {T : Type*} [Fintype T]

/-- 02.20 RP8: C1 regularity of the actual physical IV/V scores on their
activity/value domain. The existence theorem only needs continuity, which
alone cannot yield a quantitative Lipschitz score corridor. -/
structure PhysicalScoreRegularity (R : PhysicalNativeReads N n T) : Prop where
  attention : LocallyLipschitz R.attention
  output : LocallyLipschitz R.output

/-- 02.20 RP8: each physical score locally Lipschitz on its actual domain
has a finite common activity/value Lipschitz constant on any bounded box.
Finite value coordinates, a continuous physical score with C1 local Lipschitz
regularity, and a real box radius suffice. Constants are derived by compactness;
the bound uses the entire signed value array and allows activity zero.
The result applies to the constant-amplitude constructed run within that box. -/
theorem physicalScore_box_sensitivity (f : C(NativeReadState n T, ℝ))
    (hf : LocallyLipschitz f) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x y : NativeReadState n T,
      ‖x.val‖ ≤ R → ‖y.val‖ ≤ R →
      |f x-f y| ≤ K * |x.val.1-y.val.1| + K * ‖x.val.2-y.val.2‖ := by
  let S : Set (NativeReadState n T) := {z | ‖z.val‖ ≤ R}
  have hc : IsCompact S := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' S =
        Metric.closedBall (0 : ℝ × (Fin n → T → ℝ)) R ∩ {z | 0 ≤ z.1} := by
      ext z
      simp only [S, mem_image, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hz, hp⟩
        exact ⟨⟨z, hp⟩, hz, rfl⟩
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hf.locallyLipschitzOn
  refine ⟨K, ?_⟩
  intro x y hx hy
  have hd := hK.dist_le_mul x hx y hy
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hd
  have hm : max |x.val.1-y.val.1| ‖x.val.2-y.val.2‖ ≤
      |x.val.1-y.val.1| + ‖x.val.2-y.val.2‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hn := hd.trans (mul_le_mul_of_nonneg_left hm K.coe_nonneg)
  simpa only [Real.dist_eq, mul_add] using hn

end
end MindFormal
