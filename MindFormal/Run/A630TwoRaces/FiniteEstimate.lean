import MindFormal.Run.A630TwoRaces.FiniteMotion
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

namespace FiniteData
variable (C : FiniteData P)

theorem Ev_nonneg : 0 ≤ C.Ev := by unfold Ev; positivity
theorem EW_nonneg : 0 ≤ C.EW := by unfold EW; positivity
theorem Er_nonneg : 0 ≤ C.Er := by
  exact mul_nonneg (mul_nonneg C.lam.coe_nonneg (P.X_pos.le.trans P.trace_cap)) H.coe_nonneg
theorem LT_nonneg : 0 ≤ C.LT := by
  unfold LT
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) C.Lψ.coe_nonneg)
    (E.observed.member a).activity.σ_pos.le
theorem LW_nonneg : 0 ≤ C.LW := by
  unfold LW
  exact mul_nonneg (div_nonneg C.Lψ.coe_nonneg (E.observed.member a).activity.σ_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
theorem Q_nonneg : 0 ≤ C.Q := by
  unfold Q
  exact mul_nonneg C.LT_nonneg (by
    have := C.Ev_nonneg
    have := C.EW_nonneg
    have := C.Er_nonneg
    positivity)

theorem Ex_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ C.Ex p := by
  have he : 0 ≤ 1 - Real.exp (-(E.observed.member a).activity.ν * H) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      have := (E.observed.member a).activity.ν_pos
      nlinarith [H.coe_nonneg]))
  unfold Ex
  have := C.Q_nonneg
  have := C.LW_nonneg
  positivity

theorem error_horizon {p t : ℝ} (hp : 0 ≤ p) (ht : t ∈ Icc 0 (H : ℝ)) :
    (2 * C.b + C.Q + C.LW * (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * p) *
      Real.exp ((E.observed.member a).activity.ν * C.LW * t) ≤ C.Ex p := by
  have hν := (E.observed.member a).activity.ν_pos
  have he : Real.exp (-(E.observed.member a).activity.ν * H) ≤
      Real.exp (-(E.observed.member a).activity.ν * t) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hleft := add_le_add (le_refl (2 * (C.b : ℝ) + C.Q))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) C.LW_nonneg) hp)
  apply mul_le_mul hleft
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hν.le C.LW_nonneg)))
    (Real.exp_pos _).le
  exact add_nonneg (add_nonneg (by positivity) C.Q_nonneg)
    (mul_nonneg (mul_nonneg C.LW_nonneg
      (sub_nonneg.mpr (he.trans he1))) hp)

variable {ω : Ω} (G : CertifiedPath P ω)

include G in
theorem target_discrepancy (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    |unfocusedTarget G.realization.path i t - C.referenceTarget i t| ≤
      C.Q + C.LW * ‖mindActivity (E.observed.path a t ω) - C.reference t‖ := by
  have htH : (t : ℝ) ∈ Icc 0 (H : ℝ) := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have hb := G.box t ht htu
  have hu := P.input ω G.stream t ht htu
  have hx (j) : 0 ≤ mindActivity (E.observed.path a t ω) j ∧
      mindActivity (E.observed.path a t ω) j ≤ 1 := by
    simpa only [C.activity_radius] using hb.1 j
  have hbar (j) : 0 ≤ C.reference t j ∧ C.reference t j ≤ 1 :=
    (C.reference_bounds t htH j).imp_right fun hh ↦ hh.trans (by
      have := (E.observed.member a).activity.g_pos
      linarith)
  have hD (j) : |(E.observed.member a).drive (E.observed.input t ω a j) 0
      (mindValue (E.observed.path a t ω) j) -
      (E.observed.member a).drive (C.referenceInput t j) 0 (mindValue P.center j)| ≤
      C.Du * C.du + C.Dv * C.Ev := by
    have hh := C.drive t htH _ hu j _ (fun b z ↦ by
      simpa only [C.value_radius] using hb.2.2.2 j b z)
    have hdu : |E.observed.input t ω a j - C.referenceInput t j| ≤ C.du := by
      exact (show |E.observed.input t ω a j - C.referenceInput t j| ≤
        ‖E.observed.input t ω a - C.referenceInput t‖ by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            norm_le_pi_norm (E.observed.input t ω a - C.referenceInput t) j).trans
        (C.stream_distance ω G.stream t ht htu)
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hdu C.Du.coe_nonneg)
      (mul_le_mul_of_nonneg_left (C.value_norm G t ht htu j) C.Dv.coe_nonneg))
  have hR (j) : |(E.observed.member a).residue (mindTrace (E.observed.path a t ω) j) -
      (E.observed.member a).residue (mindTrace P.center j)| ≤ C.LR * C.Er :=
    (C.residue j _ (hb.2.1 j)).trans
      (mul_le_mul_of_nonneg_left (C.trace_norm G t ht htu j) C.LR.coe_nonneg)
  have hh := target_move_bound (E.observed.member a).drift
    (E.observed.path a t ω) P.center (E.observed.input t ω a)
    (C.referenceInput t) (C.reference t) C.Lψ.coe_nonneg hx
    (C.relation_motion G t ht htu) hD hR
    (C.transform _ _ _ _ 0 0 hb (C.held_box _ hbar)
      (by simpa only [G.realization.input, Real.toNNReal_coe] using
        G.realization.path.input_nonneg t) hu
      (C.reference_nonneg t) (C.reference_region t htH)
      (fun _ ↦ by simp) (fun _ ↦ by simp)) i
  rw [unfocusedTarget, G.realization.data, G.realization.input,
    G.realization.state, Real.toNNReal_coe]
  exact hh

/-- TR1.14 on the actual prefix. The no-focus comparison was constructed
from the entering bank and reference stream; full writer, stream and trace
motion are discharged above. Only the printed pulse budget remains a
conditional premise. -/
theorem activity_estimate_to {p : ℝ} (hp : 0 ≤ p)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω)
    (hpulse : ∀ s ≤ t, ∀ i,
      |directPulse G.realization.path (unfocusedTarget G.realization.path) i s| ≤ p)
    (i : Fin (N a)) :
    |mindActivity (E.observed.path a t ω) i - C.reference t i -
      directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ C.Ex p := by
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl (show (t : ℝ) ≤ H from ht)
  have hbef (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      (s.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω :=
    (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans htu
  have hH (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : s.toNNReal ≤ H :=
    (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
  have hreal (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : (s.toNNReal : ℝ) = s :=
    Real.coe_toNNReal s hs.1
  have hh := signed_path_estimate G.realization.path t.coe_nonneg C.b.coe_nonneg
    C.Q_nonneg C.LW_nonneg hp (unfocusedTarget G.realization.path)
    C.referenceTarget C.reference
    (fun j ↦ native_unfocused_integrable G.realization j t)
    (fun j ↦ (C.reference_integrable j).mono_set hsub)
    (by
      intro s hs j
      rw [G.realization.state, Real.toNNReal_zero, C.initial ω G.stream,
        G.realization.data]
      exact C.reference_formula s ⟨hs.1, hs.2.trans (show (t : ℝ) ≤ H from ht)⟩ j)
    (fun s hs j ↦ (G.noise _ _ (hH s hs) (hbef s hs)).trans (C.allowance _))
    (by
      intro s hs j
      have hh := hpulse _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) j
      rwa [hreal s hs] at hh)
    (by
      intro s hs j
      have hh := C.target_discrepancy G s.toNNReal (hH s hs) (hbef s hs) j
      rw [hreal s hs, ← G.realization.state s] at hh
      exact hh)
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩ i
  rw [G.realization.state, Real.toNNReal_coe, G.realization.data] at hh
  exact hh.trans (C.error_horizon hp ⟨t.coe_nonneg, by exact_mod_cast ht⟩)

theorem activity_estimate {p : ℝ} (hp : 0 ≤ p)
    (hpulse : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      |directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ p)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω)
    (i : Fin (N a)) :
    |mindActivity (E.observed.path a t ω) i - C.reference t i -
      directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ C.Ex p :=
  C.activity_estimate_to G hp t ht htu
    (fun s hs ↦ hpulse s (hs.trans ht) ((WithTop.coe_le_coe.mpr hs).trans htu)) i

end FiniteData
end
end MindFormal.A630TwoRaces
