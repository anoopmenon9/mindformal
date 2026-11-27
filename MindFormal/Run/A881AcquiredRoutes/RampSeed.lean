import MindFormal.Run.A881AcquiredRoutes.FormationControl
set_option linter.style.header false

/-! The R1c/R9 paid seed for the primitive homogeneous zero-start family.
The reference is the solved full-II ramp bank, not an installed matrix.
-/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T : Type*} [Fintype T]

/-- Native continuous ramp seed, exact activity-only energy and the
printed anisotropic survival product. Both actual records are empty and
the entire state stays within 2b exp(2L H), even from the activity floor.
All original positive signed relation/value noises remain in the price. -/
theorem FormationPlan.seed_price (F : FormationPlan N n T)
    (C : ConstantSetting H Ω N n T Unit) (hH : 0 < H)
    (hd : C.deterministic.data = F.data) (hstart : C.start.val = 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, C.input t = F.U)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, C.loading v j = s j * v j)
    (α ι ω : ℝ) (outputs : Fin N → Bool)
    (hread : ∀ c (z : PhysicalState N n T Unit) i, C.deterministic.guard c z i =
      if c then min (mindActivity z.val i - α) (mindActivity z.val i - ι)
        else if outputs i then mindActivity z.val i - ω else -1)
    {A b clearance : ℝ} (ha : ∀ i, F.a i ≤ A)
    (hb : 0 < b) (hc : 0 < clearance)
    (hι : A + clearance < ι) (hω : A + clearance < ω)
    (hclose : formationError C F.path clearance b < clearance) :
    0 < seedPrice (H : ℝ) b s (F.energy H s) ∧
      seedPrice (H : ℝ) b s (F.energy H s) ≤
        C.ground.μ.real (seedEvent C F.path (formationError C F.path clearance b)) := by
  have hinput : ∀ t ∈ Icc (0 : ℝ) H,
      C.deterministic.world.input (emptyHistory (Fin N)) t = F.U := by
    intro t ht
    change C.input (max t 0) = F.U
    rw [max_eq_left ht.1]
    exact hu t ht
  have hcap : ∀ (t : HorizonTime H) i, mindActivity (F.path t) i ≤ A := by
    intro t i
    exact (mul_le_of_le_one_right (F.plateau_nonnegative i)
      (ramp_bounds F.ramp_positive t.property.1).2).trans (ha i)
  have he := F.finite_energy C.deterministic hd hinput C.loading s hs hS
  have hh := native_seed_price C hH F.state (F.ac H)
    (fun t => F.physical t.property.1) (F.zero.trans hstart.symm) s hs hS he
    (F.trace_control C.deterministic hd hinput) hb hc hclose
    (activity_race_clearance C.deterministic F.path α ι ω clearance A outputs hread hcap hι hω)
  have hen := F.activity_energy C.deterministic hd hinput C.loading s hs hS
  dsimp only [FormationPlan.path] at hen
  rw [hen] at hh
  exact hh

end
end MindFormal.A881AcquiredRoutes
