import MindFormal.Equations.A881AcquiredRoutes.FormationPlan
import MindFormal.Run.A881AcquiredRoutes.SeedPrice
set_option linter.style.header false

/-! The actual ramp constructs the finite-energy translation. Full II,
III and D4 identify zero relation/value controls and zero trace residuals;
only the activity controls remain. Their energy is finite at the ramp corner.
-/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped BigOperators NNReal

variable {N n : ℕ} {T : Type*} [Fintype T] {H : ℝ≥0}

def FormationPlan.path (F : FormationPlan N n T) :
    C(HorizonTime H, MindState (Fin N) n T Unit) :=
  proposedPath F.state (F.ac H)

theorem FormationPlan.forcing (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    quietForcing D F.path t = assembledDrift F.data F.U 0 (F.state t) := by
  unfold quietForcing
  rw [hd, hu t ht]
  change assembledDrift F.data F.U 0 (Set.IccExtend H.coe_nonneg F.path t) = _
  rw [Set.IccExtend_of_mem _ _ ht]
  rfl

theorem FormationPlan.trace_control (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (i : Fin N) (l : Unit) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun u => F.state u (.inr (.inr (.inr (i, l))))) t =
        quietForcing D F.path t (.inr (.inr (.inr (i, l)))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  cases l
  rw [F.forcing D hd hu t ⟨ht.1.le, ht.2⟩]
  exact (F.full_D4 i t).deriv

theorem FormationPlan.centered_relation (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j)
    (i j : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    controlDerivative S F.state (quietForcing D F.path) t (.inl (i, j)) = 0 := by
  rw [diagonal_control S s hs hS, F.forcing D hd hu t ht]
  change (deriv (fun u => mindRelation (F.state u) i j) t - _) / _ = 0
  rw [(F.full_II i j t).deriv]
  simp only [noisyIndex, sub_self, zero_div]

theorem FormationPlan.centered_value (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j)
    (i : Fin N) (b : Fin n) (h : T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    controlDerivative S F.state (quietForcing D F.path) t (.inr (.inr (i, b, h))) = 0 := by
  rw [diagonal_control S s hs hS, F.forcing D hd hu t ht]
  change (deriv (fun u => mindValue (F.state u) i b h) t - _) / _ = 0
  rw [(F.full_III i b h t).deriv]
  simp only [noisyIndex, sub_self, zero_div]

/-- Finite slopes and the compact full native drift bound give finite
activity energy. The proof requires no C1 regularity at the ramp corner.
Every relation and value residual is zero by its full equation. -/
theorem FormationPlan.finite_energy (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j) :
    ∀ j, MemLp (fun t => controlDerivative S F.state (quietForcing D F.path) t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  let y : C(HorizonTime H, MindState (Fin N) n T Unit) := F.path
  let g := quietForcing D y
  have hg := (quietForcing_integrable D y (fun t => F.physical t.property.1))
  have hmeas (j) : AEStronglyMeasurable
      (fun t => controlDerivative S F.state g t j)
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
    let A := (ContinuousLinearMap.proj j).comp
      (S.symm.toContinuousLinearMap.comp (noisyProjection (Λ := Unit)))
    apply A.continuous.comp_aestronglyMeasurable
    exact ((measurable_pi_iff.mpr fun c =>
      measurable_deriv (fun t => F.state t c)).aestronglyMeasurable).sub hg.1.aestronglyMeasurable
  obtain ⟨U, hU, hub⟩ := D.world.bounded _ (emptyHistory_valid _)
  let B := fullBoxDriftBound D.data D.regular U ‖y‖
  have hgb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (H : ℝ)) : ‖g t‖ ≤ B := by
    let a : HorizonTime H := ⟨t, ht.1.le, ht.2⟩
    have hin : ‖D.world.input (emptyHistory (Fin N)) t‖ ≤ U := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using hub t a.property
    have hn : 0 ≤ D.world.input (emptyHistory (Fin N)) t := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using
        D.world.nonnegative _ (emptyHistory_valid _) t a.property
    change ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
      (Set.IccExtend H.coe_nonneg y t)‖ ≤ B
    rw [Set.IccExtend_of_mem _ _ a.property]
    exact physicalDrift_box_bound D.data D.regular hU (norm_nonneg _)
      _ 0 (y a) hin (by simp) (ContinuousMap.norm_coe_le_norm y a)
      hn (by intro _; simp) (F.physical ht.1.le).2
  intro j
  rcases j with ij | (i | iba)
  · apply MemLp.of_bound (hmeas _) 0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [F.centered_relation D hd hu S s hs hS ij.1 ij.2 t ⟨ht.1.le, ht.2⟩]
    simp
  · apply MemLp.of_bound (hmeas _) ((‖F.a i‖ * ‖F.t₀⁻¹‖ + B) / s (.inr (.inl i)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [diagonal_control S s hs hS]
    simp only [norm_div, Real.norm_eq_abs, abs_of_pos (hs (.inr (.inl i)))]
    apply div_le_div_of_nonneg_right _ (hs _).le
    change ‖deriv (fun u => F.state u (noisyIndex (.inr (.inl i)))) t -
      g t (noisyIndex (.inr (.inl i)))‖ ≤ _
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · exact norm_deriv_le_of_lipschitz (activityRamp_lipschitz (F.a i) F.t₀)
    · exact (norm_le_pi_norm (g t) _).trans (hgb t ht)
  · apply MemLp.of_bound (hmeas _) 0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [F.centered_value D hd hu S s hs hS iba.1 iba.2.1 iba.2.2 t ⟨ht.1.le, ht.2⟩]
    simp

def FormationPlan.driveDerivative (F : FormationPlan N n T) (t : ℝ) (i : Fin N) : ℝ :=
  deriv (fun u => F.a i * ramp F.t₀ u) t - F.activity.ν *
    (normalizedTarget F.activity.σ F.activity.g (assembledInputs F.data F.U 0 (F.state t)) i -
      F.a i * ramp F.t₀ t)

def FormationPlan.energy (F : FormationPlan N n T) (H : ℝ) (s : Noisy N n T → ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) H, ∑ i, |F.driveDerivative t i| ^ 2 / s (.inr (.inl i)) ^ 2

/-- The price pays precisely the activity drive energy. The N² relation
and Nn|T| value sources still appear in the survival product, but their
reference controls are centered by the proved full II/III equations. -/
theorem FormationPlan.activity_energy (F : FormationPlan N n T)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = F.U)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j) :
    (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j,
      controlDerivative S F.state (quietForcing D F.path) t j ^ 2) = F.energy H s := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hrel (ij : Fin N × Fin N) := F.centered_relation D hd hu S s hs hS
    ij.1 ij.2 t ⟨ht.1.le, ht.2⟩
  have hval (iba : Fin N × Fin n × T) := F.centered_value D hd hu S s hs hS
    iba.1 iba.2.1 iba.2.2 t ⟨ht.1.le, ht.2⟩
  simp only [hrel, hval, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_control S s hs hS, F.forcing D hd hu t ⟨ht.1.le, ht.2⟩, div_pow]
  rw [sq_abs]
  rfl

end
end MindFormal.A881AcquiredRoutes
