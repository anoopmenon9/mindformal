import MindFormal.Run.GroupsWorld.PhysicalLoadingTools
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Extend a physical full-row loading without imposing regularity outside
its admitted domain. Binary modes are interpolated using finitely many branches. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set Filter
open scoped NNReal Topology

theorem locallyLipschitz_sum_normed {E F K : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [Fintype K] {f : K → E → F}
    (hf : ∀ k, LocallyLipschitz (f k)) : LocallyLipschitz (fun x ↦ ∑ k, f k x) := by
  classical
  have h (s : Finset K) : LocallyLipschitz (fun x ↦ ∑ k ∈ s, f k x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (LocallyLipschitz.const (0 : F) : LocallyLipschitz (fun _ : E ↦ (0 : F)))
    | @insert k s hk ih => simpa only [Finset.sum_insert hk] using (hf k).add ih
  exact h Finset.univ

theorem locallyLipschitz_real_smul {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x • g x) :=
  (show ContDiff ℝ 1 (fun z : ℝ × F ↦ z.1 • z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]

def loadingBranchArgument (b : Fin N → Bool) (z : MindArguments (Fin N) n V Λ) :
    InstanceArguments N n V Λ := (physicalState z.2.2, positiveVector z.1, booleanMode b)

theorem loadingBranchArgument_lipschitz (b : Fin N → Bool) :
    LipschitzWith 1 (loadingBranchArgument (n := n) (V := V) (Λ := Λ) b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hs := physicalState_lipschitz.dist_le_mul x.2.2 y.2.2
  have hu := positiveVector_properties.1.dist_le_mul x.1 y.1
  simp only [NNReal.coe_one, one_mul] at hs hu
  simp only [loadingBranchArgument, Prod.dist_eq, dist_self,
    NNReal.coe_one, one_mul]
  exact max_le
    (hs.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (max_le (hu.trans (le_max_left _ _))
      (dist_nonneg.trans (le_max_left _ _)))

omit [Fintype V] [Fintype Λ] in
theorem loadingBranchArgument_mem (b : Fin N → Bool) (z : MindArguments (Fin N) n V Λ) :
    loadingBranchArgument b z ∈ instanceArgumentDomain :=
  ⟨physicalState_mem _, (fun _ ↦ le_max_right _ _), booleanMode_mem b⟩

theorem loadingBranchArgument_norm_le (b : Fin N → Bool) (z : MindArguments (Fin N) n V Λ) :
    ‖loadingBranchArgument b z‖ ≤ 1 + ‖z.1‖ + ‖z.2.2‖ := by
  rw [loadingBranchArgument, Prod.norm_def, Prod.norm_def]
  apply max_le
  · exact (physicalState_norm_le _).trans (by linarith [norm_nonneg z.1])
  · apply max_le
    · exact (positiveVector_properties.2.1 _).trans (by linarith [norm_nonneg z.2.2])
    · exact (booleanMode_norm_le _).trans (by linarith [norm_nonneg z.1, norm_nonneg z.2.2])

def extendedPhysicalLoading
    (rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J)
    (z : MindArguments (Fin N) n V Λ) : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J :=
  ∑ b : Fin N → Bool, modeProductWeight z.2.1 b • rows (loadingBranchArgument b z)

theorem extendedPhysicalLoading_regular
    {rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J}
    (hrows : LipschitzOnBalls rows instanceArgumentDomain) :
    LocallyLipschitz (extendedPhysicalLoading rows) := by
  apply locallyLipschitz_sum_normed
  intro b
  apply locallyLipschitz_real_smul
  · exact (modeProductWeight_localLipschitz b).comp
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  · exact locallyLipschitz_comp_into hrows (loadingBranchArgument_lipschitz b)
      (loadingBranchArgument_mem b)

omit [Fintype V] [Fintype Λ] in
theorem extendedPhysicalLoading_eq
    (rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n V Λ)
    (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (hs : PhysicalMindState s) :
    extendedPhysicalLoading rows (u, q, s) = rows (s, u, q) := by
  classical
  let b : Fin N → Bool := fun i ↦ decide (q i = 1)
  have hb : booleanMode b = q := by
    funext i
    rcases hq i with hi | hi
    · simp [booleanMode, b, hi]
    · simp only [Set.mem_singleton_iff] at hi
      simp [booleanMode, b, hi]
  have he : ∀ b', modeProductWeight q b' = if b' = b then 1 else 0 := by
    intro b'
    rw [← hb]
    exact modeProductWeight_boolean b' b
  simp only [extendedPhysicalLoading, he]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, one_smul, loadingBranchArgument, physicalState_eq hs,
      positiveVector_properties.2.2.2 _ hu, hb]
  · intro b' _ hne
    simp only [ite_eq_right hne, zero_smul]
  · simp

end
end MindFormal.GroupsWorld
