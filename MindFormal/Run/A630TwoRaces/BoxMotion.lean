import MindFormal.Run.A630TwoRaces.FiniteMotion
set_option linter.style.header false

namespace MindFormal.A630TwoRaces.CertifiedPath
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H} {ω : Ω}
  (G : CertifiedPath P ω)

include G in
/-- Integrating a complete II coordinate on the certified prefix gives
its displacement from the actual entering bank. -/
theorem relation_displacement (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i j : Fin (N a)) :
    |mindRelation (E.observed.path a t ω) i j -
      mindRelation (E.observed.path a 0 ω) i j| ≤
      P.FW i j * (t : ℝ) + P.allowance (.inl (i, j)) := by
  have hh := G.realization.path.coord_bound (.inl (i, j)) rfl t.coe_nonneg (by
    intro s hs
    rw [G.realization.data]
    exact P.relation _ (G.box_real ht htu ⟨hs.1.le, hs.2.le⟩) _ _
      (G.realization.path.input_nonneg s) (G.input_real ht htu ⟨hs.1.le, hs.2.le⟩)
      (G.realization.path.pulse_mem s) i j)
  rw [G.realization.state, G.realization.state, Real.toNNReal_coe,
    Real.toNNReal_zero] at hh
  simpa only [mindRelation, mul_comm] using hh.trans
    (add_le_add le_rfl (G.noise _ t ht htu))

include G in
/-- Every value kind and horizon retains its own full III coordinate. -/
theorem value_displacement (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) (b : Fin (n a)) (z : V a) :
    |mindValue (E.observed.path a t ω) i b z -
      mindValue (E.observed.path a 0 ω) i b z| ≤
      P.Fv i b z * (t : ℝ) + P.allowance (.inr (.inr (.inl (i, b, z)))) := by
  have hh := G.realization.path.coord_bound (.inr (.inr (.inl (i, b, z)))) rfl
    t.coe_nonneg (by
      intro s hs
      rw [G.realization.data]
      exact P.value _ (G.box_real ht htu ⟨hs.1.le, hs.2.le⟩) _ _
        (G.realization.path.input_nonneg s) (G.input_real ht htu ⟨hs.1.le, hs.2.le⟩)
        (G.realization.path.pulse_mem s) i b z)
  rw [G.realization.state, G.realization.state, Real.toNNReal_coe,
    Real.toNNReal_zero] at hh
  simpa only [mindValue, mul_comm] using hh.trans
    (add_le_add le_rfl (G.noise _ t ht htu))

end
end MindFormal.A630TwoRaces.CertifiedPath
