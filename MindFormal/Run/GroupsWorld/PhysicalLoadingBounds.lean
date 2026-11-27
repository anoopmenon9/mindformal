import MindFormal.Run.GroupsWorld.PhysicalLoadingExtension
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Full-row growth and activity/trace bounds survive the physical extension.
Every factor counts finite native coordinates or binary branches, never drivers. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal Topology

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]

theorem extendedPhysicalLoading_growth
    {rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J}
    (hg : PrimitiveGrowth rows instanceArgumentDomain) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ u q s,
      ‖extendedPhysicalLoading rows (u, q, s)‖ ≤ G * (1 + ‖u‖ + ‖s‖) := by
  classical
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨Fintype.card (Fin N → Bool) * (2 * G), by positivity, fun u q s ↦ ?_⟩
  have hb (b : Fin N → Bool) :
      ‖modeProductWeight q b • rows (loadingBranchArgument b (u, q, s))‖ ≤
        (2 * G) * (1 + ‖u‖ + ‖s‖) := by
    have hw := modeProductWeight_bounds q b
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1]
    calc
      _ ≤ ‖rows (loadingBranchArgument b (u, q, s))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hw.2
      _ ≤ G * (1 + ‖loadingBranchArgument b (u, q, s)‖) :=
        hg _ (loadingBranchArgument_mem b _)
      _ ≤ G * (1 + (1 + ‖u‖ + ‖s‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (loadingBranchArgument_norm_le b _)) hG
      _ ≤ (2 * G) * (1 + ‖u‖ + ‖s‖) := by
        nlinarith [mul_nonneg hG (norm_nonneg u), mul_nonneg hG (norm_nonneg s)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun b _ ↦ hb b)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring))

theorem HSInstanceAdmission.physical_base_bound {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ instanceArgumentDomain,
      ‖loadingSelect mindBaseCoordinate (hI.rows z)‖ ≤ G := by
  obtain ⟨K, hK⟩ := hI.activity_amplitude_bounded
  let D : ℝ := Fintype.card (Fin N ⊕ (Fin N × Λ))
  refine ⟨Real.sqrt D * |K|, by positivity, fun z hz ↦ ?_⟩
  have hr (i : Fin N ⊕ (Fin N × Λ)) :
      ‖loadingSelect mindBaseCoordinate (hI.rows z) i‖ ≤ |K| := by
    rcases i with i | il
    · exact (hK z hz i).trans (le_abs_self K)
    · change ‖hI.rows z (.inr (.inr (.inr il)))‖ ≤ |K|
      rw [hI.trace_rows_zero, norm_zero]
      exact abs_nonneg K
  have hs : ‖loadingSelect mindBaseCoordinate (hI.rows z)‖ ^ 2 ≤ D * |K| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin N ⊕ (Fin N × Λ), |K| ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
      _ = D * |K| ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsqrt := Real.sq_sqrt hD
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg D) (abs_nonneg K))).mp
  simpa only [mul_pow, hsqrt] using hs

omit [Fintype V] in
theorem extendedPhysicalLoading_base_bound
    {rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J}
    {G : ℝ}
    (hb : ∀ z ∈ instanceArgumentDomain, ‖loadingSelect mindBaseCoordinate (rows z)‖ ≤ G) :
    ∀ z, ‖loadingSelect mindBaseCoordinate (extendedPhysicalLoading rows z)‖ ≤
      Fintype.card (Fin N → Bool) * G := by
  classical
  intro z
  rw [extendedPhysicalLoading, map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin N → Bool, G := by
      apply Finset.sum_le_sum
      intro b _
      rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (modeProductWeight_bounds z.2.1 b).1]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (modeProductWeight_bounds z.2.1 b).2).trans (hb _ (loadingBranchArgument_mem b z))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end MindFormal.GroupsWorld
