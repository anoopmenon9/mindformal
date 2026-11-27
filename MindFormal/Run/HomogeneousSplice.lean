import MindFormal.Run.ActMemorySegment
import MindFormal.Run.ExogenousContinuation
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

/-- A closed prefix is wholly in the strict past at every positive elapsed
time. The future is restricted before the join, including empty slots. -/
theorem actionPast_join_positive {C : Type*} (c t : ℝ) (ht : 0 < t)
    (past future : FiniteActionHistory C)
    (hp : ∀ k i, (past.val k).2 = .inl i → (past.val k).1 ≤ c) :
    actionPast (c + t) (joinHistory c past future) =
      joinHistory c past (actionPast t future) := by
  classical
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex past
  · obtain ⟨i, hi⟩ : ∃ i, (past.val k).2 = .inl i := by
      cases he : (past.val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (nextIndex_minimal past hk he)
    have hlt : (past.val k).1 < c + t := by linarith [hp k i hi]
    simp [actionPast, joinHistory, hk, hlt]
  · cases he : (future.val (k - nextIndex past)).2 with
    | inr u =>
      by_cases hf : (future.val (k - nextIndex past)).1 < t <;>
        simp [actionPast, joinHistory, hk, shiftActionSlot, he, hf, emptyActionSlot]
    | inl i =>
      by_cases hf : (future.val (k - nextIndex past)).1 < t
      · have hlt : c + (future.val (k - nextIndex past)).1 < c + t := by linarith
        simp [actionPast, joinHistory, hk, shiftActionSlot, he, hf, hlt]
      · have hlt : ¬c + (future.val (k - nextIndex past)).1 < c + t := by linarith
        simp [actionPast, joinHistory, hk, shiftActionSlot, he, hf, hlt, emptyActionSlot]

/-- Altering inputs and pulses only at the endpoints preserves a physical
solution. Drift integration ignores those two null singletons; no endpoint
input equality is assumed, and the ordinary reflection is retained. -/
theorem physicalSolution_data_open_transfer {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u q u' q' : ℝ → C → ℝ)
    (hu : EqOn u u' (Ioo 0 H)) (hq : EqOn q q' (Ioo 0 H))
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hH d u' q' start w x := by
  obtain ⟨hx0, hphys, hi, hfix⟩ := hx
  have hf : EqOn (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t))
      (fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)) (Ioo 0 H) := by
    intro t ht
    dsimp only
    rw [hu ht, hq ht]
  have hae : (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) =ᵐ[
      volume.restrict (uIoc 0 H)]
      (fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)) := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [volume.ae_ne H] with t ht hmem
    rw [uIoc_of_le hH] at hmem
    exact hf ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hi' := hi.congr_ae hae
  refine ⟨hx0, hphys, hi', ?_⟩
  have he : reflectedForcing hH mindFloor _ hi start w =
      reflectedForcing hH mindFloor _ hi' start w := by
    apply congrArg (productReflection mindFloor)
    apply ContinuousMap.ext
    intro t
    change start + (∫ s in (0 : ℝ)..(t : ℝ), _) + w t =
      start + (∫ s in (0 : ℝ)..(t : ℝ), _) + w t
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := volume) t.property.1
      (fun s hs ↦ hf ⟨hs.1, hs.2.trans_le t.property.2⟩)]
  exact he.symm.trans hfix

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld

omit [Fintype A] [Nonempty A] in
/-- The class's source-prefix and read laws identify its actual existing
input program with the primitive memory rule, at every nonnegative time. -/
theorem program_read (W : HomogeneousGroupWorld I G) (m : W.world.Memory)
    (w : J ⊕ W.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0) (h) :
    W.world.program m w t h = W.read (W.advance m w t h) := by
  unfold GroupEquationWorld.program
  rw [Real.toNNReal_coe, W.emit_read, W.source_prefix]

omit [Fintype A] [Nonempty A] in
/-- The input after a positive elapsed time reads only current memory,
fresh increments and the strict future record. Cut-time acts are included
in current memory. No equality of physical solutions is a premise. -/
theorem program_strict_join (W : HomogeneousGroupWorld I G) (m : W.world.Memory)
    (w : J ⊕ W.world.Private → C(ℝ≥0, ℝ)) (c t : ℝ≥0) (ht : 0 < t)
    (past future : (a : A) → FiniteActionHistory (Fin (N a)))
    (hp : ∀ a, CutValid c (past a) (future a)) :
    W.world.program m w (c + t)
        (fun a ↦ actionPast (c + t) (joinHistory c (past a) (future a))) =
      W.world.program (W.advance m w c past)
        (fun j ↦ SourceReplay.shifted c (w j)) t (fun a ↦ actionPast t (future a)) := by
  have he : (fun a ↦ actionPast (c + t) (joinHistory c (past a) (future a))) =
      (fun a ↦ joinHistory c (past a) (actionPast t (future a))) := by
    funext a
    exact actionPast_join_positive c t ht (past a) (future a) (hp a).2.1
  rw [he, ← NNReal.coe_add, W.program_read,
    W.compose _ _ _ _ _ _ (fun a ↦ (hp a).actionPast t), W.program_read]

/-- Measurable endpoint memory update on the solver's actual V records.
It is computed from the world rule, never supplied as a transition. -/
def segmentAdvance (W : HomogeneousGroupWorld I G) (H : ℝ≥0)
    (p : (W.world.Memory × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) : W.world.Memory :=
  W.advance p.1.1 p.1.2 H (fun a ↦ (p.2 (a,false)).val)

omit [Fintype A] [Nonempty A] in
theorem segmentAdvance_measurable (W : HomogeneousGroupWorld I G) (H : ℝ≥0) :
    Measurable (W.segmentAdvance H) := by
  change Measurable (fun p : (W.world.Memory × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
    W.advance p.1.1 p.1.2 H (fun a ↦ (p.2 (a,false)).val))
  apply W.advance_joint.comp (f := fun p :
    (W.world.Memory × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        ((p.1, fun a ↦ p.2 (a,false)), H))
  exact (measurable_fst.prodMk (Measurable.of_eval (fun a ↦
    (measurable_pi_apply (a,false)).comp measurable_snd))).prodMk measurable_const

end HomogeneousGroupWorld
end
end MindFormal
