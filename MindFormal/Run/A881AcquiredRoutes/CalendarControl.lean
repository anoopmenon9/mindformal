import MindFormal.Equations.A881AcquiredRoutes.CalendarReference
import MindFormal.Run.A881AcquiredRoutes.SeedPrice
set_option linter.style.header false

/-! The full finite-calendar reference has only activity translations.
The complete II/III and D4 equations prove that every other control is
centered, while its original positive innovation remains in the tube. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped BigOperators NNReal

variable {N n : ℕ} {T : Type*} [Fintype T] {H : ℝ≥0} {F : FormationPlan N n T}

namespace FormationSchedule

def path (S : FormationSchedule F H) : C(HorizonTime H, MindState (Fin N) n T Unit) :=
  proposedPath S.state S.ac

theorem forcing_eq (S : FormationSchedule F H) (D : PhysicalCouplingData H N n T Unit)
    (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    quietForcing D S.path t = assembledDrift F.data (S.U t) 0 (S.state t) := by
  unfold quietForcing
  rw [hd, hu t ht]
  change assembledDrift F.data (S.U t) 0 (Set.IccExtend H.coe_nonneg S.path t) = _
  rw [Set.IccExtend_of_mem _ _ ht]
  rfl

theorem trace_control (S : FormationSchedule F H) (D : PhysicalCouplingData H N n T Unit)
    (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (i : Fin N) (l : Unit) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
      deriv (fun u => S.state u (.inr (.inr (.inr (i, l))))) t =
        quietForcing D S.path t (.inr (.inr (.inr (i, l)))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  cases l
  rw [S.forcing_eq D hd hu t ⟨ht.1.le, ht.2⟩]
  exact (S.full_D4 i t).deriv

theorem centered_relation (S : FormationSchedule F H)
    (D : PhysicalCouplingData H N n T Unit) (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, L v j = s j * v j) (i j : Fin N) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
      controlDerivative L S.state (quietForcing D S.path) t (.inl (i, j)) = 0 := by
  filter_upwards [S.full_II i j, ae_restrict_mem measurableSet_Ioc] with t hII ht
  rw [diagonal_control L s hs hL, S.forcing_eq D hd hu t ⟨ht.1.le, ht.2⟩]
  change (deriv (fun u => mindRelation (S.state u) i j) t - _) / _ = 0
  rw [hII]
  simp only [noisyIndex, sub_self, zero_div]

theorem centered_value (S : FormationSchedule F H) (D : PhysicalCouplingData H N n T Unit)
    (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, L v j = s j * v j) (i : Fin N) (b : Fin n) (h : T)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    controlDerivative L S.state (quietForcing D S.path) t (.inr (.inr (i, b, h))) = 0 := by
  rw [diagonal_control L s hs hL, S.forcing_eq D hd hu t ht]
  change (deriv (fun u => mindValue (S.state u) i b h) t - _) / _ = 0
  rw [(S.full_III i b h t ht).deriv]
  simp only [noisyIndex, sub_self, zero_div]

theorem finite_energy (S : FormationSchedule F H) (D : PhysicalCouplingData H N n T Unit)
    (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j) (hL : ∀ v j, L v j = s j * v j) :
    ∀ j, MemLp (fun t => controlDerivative L S.state (quietForcing D S.path) t j) 2
      (volume.restrict (Ioc (0 : ℝ) H)) := by
  let y := S.path
  let g := quietForcing D y
  have hg := quietForcing_integrable D y (fun t => S.physical t.property)
  have hmeas (j) : AEStronglyMeasurable
      (fun t => controlDerivative L S.state g t j) (volume.restrict (Ioc (0 : ℝ) H)) := by
    let A := (ContinuousLinearMap.proj j).comp
      (L.symm.toContinuousLinearMap.comp (noisyProjection (Λ := Unit)))
    apply A.continuous.comp_aestronglyMeasurable
    exact ((measurable_pi_iff.mpr fun c =>
      measurable_deriv (fun t => S.state t c)).aestronglyMeasurable).sub hg.1.aestronglyMeasurable
  obtain ⟨U, hU, hub⟩ := D.world.bounded _ (emptyHistory_valid _)
  let B := fullBoxDriftBound D.data D.regular U ‖y‖
  have hgb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) H) : ‖g t‖ ≤ B := by
    let a : HorizonTime H := ⟨t, ht.1.le, ht.2⟩
    have hin : ‖D.world.input (emptyHistory (Fin N)) t‖ ≤ U := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using hub t a.property
    have hn : 0 ≤ D.world.input (emptyHistory (Fin N)) t := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using
        D.world.nonnegative _ (emptyHistory_valid _) t a.property
    change ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
      (Set.IccExtend H.coe_nonneg y t)‖ ≤ B
    rw [Set.IccExtend_of_mem _ _ a.property]
    exact physicalDrift_box_bound D.data D.regular hU (norm_nonneg _) _ 0 (y a) hin
      (by simp) (ContinuousMap.norm_coe_le_norm y a) hn (by intro _; simp)
      (S.physical a.property).2
  intro j
  rcases j with ij | (i | iba)
  · apply MemLp.of_bound (hmeas _) 0
    filter_upwards [S.centered_relation D hd hu L s hs hL ij.1 ij.2] with t ht
    rw [ht]
    simp
  · obtain ⟨K, hK⟩ := S.slope i
    apply MemLp.of_bound (hmeas _) (((K : ℝ) + B) / s (.inr (.inl i)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [diagonal_control L s hs hL]
    simp only [norm_div, Real.norm_eq_abs, abs_of_pos (hs (.inr (.inl i)))]
    apply div_le_div_of_nonneg_right _ (hs _).le
    change ‖deriv (fun u => S.state u (noisyIndex (.inr (.inl i)))) t -
      g t (noisyIndex (.inr (.inl i)))‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_deriv_le_of_lipschitz hK) ((norm_le_pi_norm (g t) _).trans (hgb t ht)))
  · apply MemLp.of_bound (hmeas _) 0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [S.centered_value D hd hu L s hs hL iba.1 iba.2.1 iba.2.2 t ⟨ht.1.le, ht.2⟩]
    simp

def driveDerivative (S : FormationSchedule F H) (t : ℝ) (i : Fin N) : ℝ :=
  deriv (fun u => S.x u i) t - F.activity.ν *
    (normalizedTarget F.activity.σ F.activity.g (assembledInputs F.data (S.U t) 0 (S.state t)) i -
      S.x t i)

def energy (S : FormationSchedule F H) (s : Noisy N n T → ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) H, ∑ i, |S.driveDerivative t i| ^ 2 / s (.inr (.inl i)) ^ 2

theorem activity_energy (S : FormationSchedule F H) (D : PhysicalCouplingData H N n T Unit)
    (hd : D.data = F.data)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.world.input (emptyHistory (Fin N)) t = S.U t)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j) (hL : ∀ v j, L v j = s j * v j) :
    (∫ t in Ioc (0 : ℝ) H, ∑ j,
      controlDerivative L S.state (quietForcing D S.path) t j ^ 2) = S.energy s := by
  have hrel : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H), ∀ ij : Fin N × Fin N,
      controlDerivative L S.state (quietForcing D S.path) t (.inl ij) = 0 :=
    ae_all_iff.mpr fun ij => S.centered_relation D hd hu L s hs hL ij.1 ij.2
  apply integral_congr_ae
  filter_upwards [hrel, ae_restrict_mem measurableSet_Ioc] with t hrel ht
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hval (iba : Fin N × Fin n × T) :=
    S.centered_value D hd hu L s hs hL iba.1 iba.2.1 iba.2.2 t ⟨ht.1.le, ht.2⟩
  simp only [hrel, hval, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_control L s hs hL, S.forcing_eq D hd hu t ⟨ht.1.le, ht.2⟩, div_pow, sq_abs]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

theorem seed_price (S : FormationSchedule F H) (C : ConstantSetting H Ω N n T Unit)
    (hH : 0 < H) (hd : C.deterministic.data = F.data) (hstart : C.start.val = 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, C.input t = S.U t)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j)
    (α ι ω : ℝ) (outputs : Fin N → Bool)
    (hread : ∀ c (z : PhysicalState N n T Unit) i, C.deterministic.guard c z i =
      if c then min (mindActivity z.val i - α) (mindActivity z.val i - ι)
        else if outputs i then mindActivity z.val i - ω else -1)
    {A b clearance : ℝ} (hcap : ∀ (t : HorizonTime H) i, S.x t i ≤ A)
    (hb : 0 < b) (hc : 0 < clearance) (hι : A + clearance < ι) (hω : A + clearance < ω)
    (hclose : formationError C S.path clearance b < clearance) :
    0 < seedPrice (H : ℝ) b s (S.energy s) ∧
      ∃ A : Set Ω, MeasurableSet[C.ground.filtration H] A ∧
        seedPrice (H : ℝ) b s (S.energy s) ≤ C.ground.μ.real A ∧
        A ≤ᵐ[C.ground.μ] seedEvent C S.path (formationError C S.path clearance b) := by
  have hinput : ∀ t ∈ Icc (0 : ℝ) H,
      C.deterministic.world.input (emptyHistory (Fin N)) t = S.U t := by
    intro t ht
    change C.input (max t 0) = S.U t
    rw [max_eq_left ht.1]
    exact hu t ht
  have he := S.finite_energy C.deterministic hd hinput C.loading s hs hL
  have hh := native_seed_past_event C hH S.state S.ac (fun t => S.physical t.property)
    (S.zero_state.trans hstart.symm) s hs hL he
    (S.trace_control C.deterministic hd hinput) hb hc hclose
    (activity_race_clearance C.deterministic S.path α ι ω clearance A outputs hread
      hcap hι hω)
  have hen := S.activity_energy C.deterministic hd hinput C.loading s hs hL
  dsimp only [path] at hen
  rw [hen] at hh
  exact hh

end FormationSchedule
end
end MindFormal.A881AcquiredRoutes
