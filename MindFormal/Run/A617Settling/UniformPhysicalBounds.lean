import MindFormal.Run.PhysicalNonexplosion
import MindFormal.Tools.A617Settling.UniformBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The installed staged coefficient bounds control all prescribed native
record responses uniformly when the preparations and drivers are bounded.
The signed learning coordinates and every original writer are retained. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem physical_fixed_uniform_bound {C T Λ P : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    {H U S W : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (u q : P → ℝ → C → ℝ) (s : P → MindState C n T Λ)
    (w x : P → C(HorizonTime H, MindState C n T Λ))
    (hx : ∀ a, PhysicalFixedSolution hH d (u a) (q a) (s a) (w a) (x a))
    (hu : ∀ a (t : HorizonTime H), ‖u a t‖ ≤ U)
    (hun : ∀ a (t : HorizonTime H), 0 ≤ u a t)
    (hq : ∀ a (t : HorizonTime H) i, q a t i ∈ ({0,1} : Set ℝ))
    (hs : ∀ a, ‖s a‖ ≤ S) (hw : ∀ a, ‖w a‖ ≤ W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a (t : HorizonTime H), ‖x a t‖ ≤ B := by
  let f := fun a t ↦ assembledDrift d (u a t) (q a t) ((x a).IccExtend hH t)
  have hf a : IntervalIntegrable (f a) volume 0 H := (hx a).2.2.choose
  have hfx a : reflectedForcing hH mindFloor (f a) (hf a) (s a) (w a) = x a :=
    (hx a).2.2.choose_spec
  have hfe a (t : HorizonTime H) : f a t = assembledDrift d (u a t) (q a t) (x a t) := by
    dsimp only [f]
    change assembledDrift d (u a t) (q a t) (Set.IccExtend hH (x a) t) = _
    rw [Set.IccExtend_val hH (x a) t]
  apply reflectedForcing_uniform_staged hH mindBaseCoordinate mindFloor f hf s w x hfx
    hS hW (show 0 ≤ d.activity.ν+2*‖d.rate‖ by have := d.activity.ν_pos; positivity)
    hs hw
  · intro a t
    simp_rw [hfe]
    exact assembledBase_growth d (u a t) (q a t) (x a t)
  · intro A hA
    obtain ⟨L,hL,hgrowth⟩ := assembled_bounded_base_growth (extendMindData d)
      (extendMindData_regular d hd) hU hA
    refine ⟨L,hL,fun a t ht ↦ ?_⟩
    rw [hfe]
    have hqn : ‖q a t‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rcases hq a t i with hi | hi
      · rw [hi]; norm_num
      · simp only [mem_singleton_iff] at hi
        rw [hi]; norm_num
    have he := extendMindData_drift_eq d (u a t) (q a t) (x a t)
      (hun a t) (hq a t) ((hx a).2.1 t).2
    rw [← he]
    exact hgrowth _ _ _ (hu a t) hqn ht

end
end MindFormal.A617Settling
