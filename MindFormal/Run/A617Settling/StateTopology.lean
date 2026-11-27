import MindFormal.Run.ResidualNative
import MindFormal.Tools.A617Settling.TightProduct
set_option linter.style.header false

/-! The physical orthant is closed; its signed coordinates remain unrestricted. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem physical_state_closed (N n : ℕ) (T Λ : Type*) :
    IsClosed {s : MindState (Fin N) n T Λ | PhysicalMindState s} := by
  change IsClosed ({s : MindState (Fin N) n T Λ | ∀ i, 0 ≤ mindActivity s i} ∩
    {s : MindState (Fin N) n T Λ | ∀ i l, 0 ≤ mindTrace s i l})
  have ha (i : Fin N) : IsClosed {s : MindState (Fin N) n T Λ | 0 ≤ mindActivity s i} :=
    isClosed_le continuous_const (by unfold mindActivity; fun_prop)
  have hr (i : Fin N) (l : Λ) :
      IsClosed {s : MindState (Fin N) n T Λ | 0 ≤ mindTrace s i l} :=
    isClosed_le continuous_const (by unfold mindTrace; fun_prop)
  simpa only [Set.ofPred_forall] using
    (isClosed_iInter ha).inter (isClosed_iInter fun i ↦ isClosed_iInter (hr i))

theorem physical_state_closed_embedding (N n : ℕ) (T Λ : Type*) :
    Topology.IsClosedEmbedding (Subtype.val : PhysicalState N n T Λ → MindState (Fin N) n T Λ) :=
  (physical_state_closed N n T Λ).isClosedEmbedding_subtypeVal

theorem tight_physical_coordinates (N n : ℕ) (T Λ : Type*)
    [Finite T] [Finite Λ] (S : Set (Measure (PhysicalState N n T Λ)))
    (h : ∀ j, IsTightMeasureSet (Measure.map (fun z : PhysicalState N n T Λ ↦ z.val j) '' S)) :
    IsTightMeasureSet S := by
  apply tight_of_closed_embedding (physical_state_closed_embedding N n T Λ) measurable_subtype_coe
  apply tight_of_finite_coordinates
  intro j
  have he : Measure.map (fun z : MindState (Fin N) n T Λ ↦ z j) ''
      (Measure.map (Subtype.val : PhysicalState N n T Λ → _) '' S) =
      Measure.map (fun z : PhysicalState N n T Λ ↦ z.val j) '' S := by
    rw [← Set.image_comp]
    congr 1
    funext μ
    exact Measure.map_map (measurable_pi_apply j) measurable_subtype_coe
  rw [he]
  exact h j

end
end MindFormal.A617Settling
