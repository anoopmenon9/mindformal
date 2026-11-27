import MindFormal.Run.A630TwoRaces.FiniteData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- An original-noise path on the event proved by the prefix template.
Only its stopped noise and box bounds are stored here. -/
structure CertifiedPath (P : Prefix.Parameters E a H) (ω : Ω) where
  realization : SharpRealization E a ω
  stream : ω ∈ P.stream
  box : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω →
    InCorridorBox P.center P.X P.Xr P.W P.v (E.observed.path a t ω)
  noise : ∀ c (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ P.endTime ω →
    |realization.path.driver t c| ≤ P.allowance c

namespace CertifiedPath
variable {ω : Ω} (G : CertifiedPath P ω)

theorem box_real {t : ℝ≥0} (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    InCorridorBox P.center P.X P.Xr P.W P.v (G.realization.path.state s) := by
  rw [G.realization.state]
  have hst := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact G.box _ (hst.trans ht) ((WithTop.coe_le_coe.mpr hst).trans htu)

theorem input_real {t : ℝ≥0} (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    G.realization.path.input s ∈ P.inputs := by
  rw [G.realization.input]
  have hst := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact P.input ω G.stream _ (hst.trans ht) ((WithTop.coe_le_coe.mpr hst).trans htu)

end CertifiedPath

namespace FiniteData
variable (C : FiniteData P) {ω : Ω} (G : CertifiedPath P ω)

include G in
theorem relation_motion (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i j : Fin (N a)) :
    |mindRelation (E.observed.path a t ω) i j - mindRelation P.center i j| ≤ C.EW := by
  have hh := G.realization.path.coord_bound (.inl (i, j)) rfl t.coe_nonneg (by
    intro s hs
    rw [G.realization.data]
    exact (P.relation _ (G.box_real ht htu ⟨hs.1.le, hs.2.le⟩) _ _
      (G.realization.path.input_nonneg s) (G.input_real ht htu ⟨hs.1.le, hs.2.le⟩)
      (G.realization.path.pulse_mem s) i j).trans (C.relation_bound i j))
  rw [G.realization.state, G.realization.state, Real.toNNReal_coe,
    Real.toNNReal_zero, C.initial ω G.stream] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht) C.KW.coe_nonneg)
    ((G.noise _ t ht htu).trans (C.allowance _)))

include G in
theorem value_motion (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) (b : Fin (n a)) (z : V a) :
    |mindValue (E.observed.path a t ω) i b z - mindValue P.center i b z| ≤ C.Ev := by
  have hh := G.realization.path.coord_bound (.inr (.inr (.inl (i, b, z)))) rfl
    t.coe_nonneg (by
      intro s hs
      rw [G.realization.data]
      exact (P.value _ (G.box_real ht htu ⟨hs.1.le, hs.2.le⟩) _ _
        (G.realization.path.input_nonneg s) (G.input_real ht htu ⟨hs.1.le, hs.2.le⟩)
        (G.realization.path.pulse_mem s) i b z).trans (C.value_bound i b z))
  rw [G.realization.state, G.realization.state, Real.toNNReal_coe,
    Real.toNNReal_zero, C.initial ω G.stream] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht) C.Kv.coe_nonneg)
    ((G.noise _ t ht htu).trans (C.allowance _)))

include G in
theorem trace_motion (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) (l : Λ a) :
    |mindTrace (E.observed.path a t ω) i l - mindTrace P.center i l| ≤ C.Er := by
  have hxr : 0 ≤ P.Xr := P.X_pos.le.trans P.trace_cap
  have hh := G.realization.path.coord_bound (.inr (.inr (.inr (i, l)))) rfl
    t.coe_nonneg (K := C.lam * P.Xr) (by
      intro s hs
      rw [G.realization.data]
      change |(E.observed.member a).rate l *
        (mindActivity (G.realization.path.state s) i -
          mindTrace (G.realization.path.state s) i l)| ≤ _
      have hb := G.box_real ht htu ⟨hs.1.le, hs.2.le⟩
      have hx := hb.1 i
      have hr := hb.2.1 i l
      rw [C.activity_radius] at hx
      have hxcap : mindActivity (G.realization.path.state s) i ≤ P.Xr := by
        have hcap := P.trace_cap
        rw [C.activity_radius] at hcap
        exact hx.2.trans hcap
      have hrate : (0 : ℝ) ≤ (E.observed.member a).rate l := by
        simpa only [G.realization.data, EquationInstance.drift] using
          G.realization.path.rate_nonneg l
      rw [abs_mul, abs_of_nonneg hrate]
      exact mul_le_mul (C.rate l) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) C.lam.coe_nonneg)
  have hz := G.realization.path.driver_trace t i l
  rw [Real.toNNReal_coe] at hh
  change G.realization.path.driver t (.inr (.inr (.inr (i, l)))) = 0 at hz
  rw [hz, abs_zero, add_zero, G.realization.state, G.realization.state,
    Real.toNNReal_coe, Real.toNNReal_zero, C.initial ω G.stream] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht)
    (mul_nonneg C.lam.coe_nonneg hxr))

include G in
theorem value_norm (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    ‖mindValue (E.observed.path a t ω) i - mindValue P.center i‖ ≤ C.Ev := by
  have hn : 0 ≤ C.Ev := by unfold Ev; positivity
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun b ↦
    (pi_norm_le_iff_of_nonneg hn).mpr fun z ↦ ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using C.value_motion G t ht htu i b z

include G in
theorem trace_norm (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    ‖mindTrace (E.observed.path a t ω) i - mindTrace P.center i‖ ≤ C.Er := by
  have hn : 0 ≤ C.Er := by
    unfold Er
    exact mul_nonneg (mul_nonneg C.lam.coe_nonneg (P.X_pos.le.trans P.trace_cap)) H.coe_nonneg
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun l ↦ ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using C.trace_motion G t ht htu i l

theorem event [Finite J] (Q : Prefix.Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good, Nonempty (CertifiedPath P ω) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := Q.event
  refine ⟨good, hm, hs, hp, ?_⟩
  intro ω hω
  obtain ⟨R, _, hb, hn⟩ := hg ω hω
  exact ⟨⟨R, hs hω, hb, hn⟩⟩

end FiniteData
end
end MindFormal.A630TwoRaces
