import MindFormal.Tools.SolverMeasurability
import MindFormal.Run.PhysicalCoupledMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- 02.12, constant-additive modes: the prescribed half-open pulse is
jointly measurable in real pause, finite typed history and real time, for
finite labels with their discrete sigma algebra. Countable unions of the
explicit time windows prove this; no endogenous record is a premise. -/
theorem historyPulse_joint_measurable {N : ℕ} :
    Measurable (fun p : (ℝ × FiniteActionHistory (Fin N)) × ℝ ↦
      historyPulse p.1.1 p.1.2 p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have he : Measurable (fun p : (ℝ × FiniteActionHistory (Fin N)) × ℝ ↦ p.1.2.val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_fst.snd)
  have hl : MeasurableSet {p : (ℝ × FiniteActionHistory (Fin N)) × ℝ |
      (p.1.2.val k).2 = Sum.inl i} := by
    convert he.snd ((measurableSet_singleton i).inl_image (β := Unit)) using 1
    ext p
    simp
  exact hl.inter ((measurableSet_le he.fst measurable_snd).inter
    (measurableSet_lt measurable_snd (he.fst.add measurable_fst.fst)))

variable {Ω C T Λ : Type*} [MeasurableSpace Ω]
    [Fintype C] [Fintype T] [Fintype Λ] {n : ℕ} {H : ℝ}

/-- 02.12, constant-additive physical solver: fix finite coordinate types,
H>=0 and primitives satisfying PhysicalCoefficientRegularity on their actual
domains. Jointly measurable parameter/time input and binary mode, nonnegative
input bounded separately at each parameter, and measurable start/continuous
driver imply Borel measurability of every family of original physical fixed
solutions. Its equation and physical invariance identify it with the extended
local solver; no measurable-solution or global-growth assumption is used.
Path space throughout has the supremum-norm Borel structure. -/
theorem physicalFixedSolution_measurable
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d) (hH : 0 ≤ H)
    (u q : Ω → ℝ → C → ℝ)
    (hum : Measurable (fun p : Ω × ℝ ↦ u p.1 p.2))
    (hqm : Measurable (fun p : Ω × ℝ ↦ q p.1 p.2))
    (hub : ∀ z, ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖u z t‖ ≤ U)
    (hun : ∀ z, ∀ t ∈ Icc 0 H, 0 ≤ u z t)
    (hqb : ∀ z, ∀ t ∈ Icc 0 H, ∀ i, q z t i ∈ ({0,1} : Set ℝ))
    (start : Ω → MindState C n T Λ)
    (w x : Ω → C(HorizonTime H, MindState C n T Λ))
    (hs : Measurable start) (hw : Measurable w)
    (hx : ∀ z, PhysicalFixedSolution hH d (u z) (q z) (start z) (w z) (x z)) :
    Measurable x := by
  let b := fun z t s ↦ assembledDrift (extendMindData d) (u z t) (q z t) s
  have hd' := extendMindData_regular d hd
  have hb (z : Ω) : LocalDriftOn H (b z) := by
    obtain ⟨U, hU, hub⟩ := hub z
    apply assembledDrift_localDriftOn (extendMindData d) hd' hU (u z) (q z)
      (hum.comp (measurable_const.prodMk measurable_id))
      (hqm.comp (measurable_const.prodMk measurable_id)) hub
    intro t ht
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rcases hqb z t ht i with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]; norm_num
  have hbm : Measurable (fun p : (Ω × ℝ) × MindState C n T Λ ↦ b p.1.1 p.1.2 p.2) :=
    (assembledDrift_localLipschitz (extendMindData d) hd').continuous.measurable.comp
      ((hum.comp measurable_fst).prodMk ((hqm.comp measurable_fst).prodMk measurable_snd))
  apply localReflectedSolution_measurable hH mindFloor b hbm hb start w x hs hw
  intro z
  obtain ⟨_, hphys, hi, he⟩ := hx z
  apply (reflectedForcing_congr_on hH mindFloor _ _
    (localDrift_integrable hH (hb z) (x z)) hi (start z) (w z) ?_).trans he
  intro t ht
  change assembledDrift (extendMindData d) (u z t) (q z t) ((x z).IccExtend hH t) =
    assembledDrift d (u z t) (q z t) ((x z).IccExtend hH t)
  rw [show (x z).IccExtend hH t = x z ⟨t, ht⟩ from Set.IccExtend_val hH (x z) ⟨t, ht⟩]
  exact extendMindData_drift_eq d (u z t) (q z t) (x z ⟨t, ht⟩)
    (hun z t ht) (hqb z t ht) (hphys ⟨t, ht⟩).2

/-- 02.12, constant-additive finite-time information: the physical solver
is measurable using input measurability only on the compact horizon. Fixed
physical regular primitives, finite coordinates, H>=0, separately bounded
nonnegative input, jointly measurable binary mode, measurable start/driver
and the original solution identities are the hypotheses. Constant extension
of the input past both endpoints reduces to the proved Picard-limit solver;
future random input information is neither used nor assumed measurable. -/
theorem physicalFixedSolution_measurable_horizon
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d) (hH : 0 ≤ H)
    (u q : Ω → ℝ → C → ℝ)
    (hum : Measurable (fun p : Ω × HorizonTime H ↦ u p.1 p.2))
    (hqm : Measurable (fun p : Ω × ℝ ↦ q p.1 p.2))
    (hub : ∀ z, ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖u z t‖ ≤ U)
    (hun : ∀ z, ∀ t ∈ Icc 0 H, 0 ≤ u z t)
    (hqb : ∀ z, ∀ t ∈ Icc 0 H, ∀ i, q z t i ∈ ({0,1} : Set ℝ))
    (start : Ω → MindState C n T Λ)
    (w x : Ω → C(HorizonTime H, MindState C n T Λ))
    (hs : Measurable start) (hw : Measurable w)
    (hx : ∀ z, PhysicalFixedSolution hH d (u z) (q z) (start z) (w z) (x z)) :
    Measurable x := by
  let u' := fun z t ↦ u z (Set.projIcc 0 H hH t)
  have hc : Continuous (Set.projIcc 0 H hH) := by fun_prop
  have hm : Measurable (fun p : Ω × ℝ ↦ u' p.1 p.2) :=
    hum.comp (measurable_fst.prodMk
      (hc.measurable.comp measurable_snd))
  refine physicalFixedSolution_measurable d hd hH u' q hm hqm ?_ ?_ hqb
    start w x hs hw ?_
  · intro z
    obtain ⟨U, hU, hb⟩ := hub z
    exact ⟨U, hU, fun t _ ↦ hb _ (Set.projIcc 0 H hH t).property⟩
  · intro z t _
    exact hun z _ (Set.projIcc 0 H hH t).property
  · intro z
    apply physicalSolution_data_before_transfer hH d (u z) (q z) (u' z) (q z)
      ?_ (fun _ _ ↦ rfl) (start z) (w z) (x z) (hx z)
    intro t ht
    dsimp only [u']
    rw [Set.projIcc_of_mem hH ⟨ht.1, ht.2.le⟩]

/-- 02.12, constant-additive fixed-history solver: the actual selected
physical response is jointly Borel measurable in parameter and both valid
histories. The family has full PhysicalCouplingData at fixed H, fixed regular
physical primitives d, measurable physical start and continuous driver, a
measurable focus pause, and joint prescribed world-input measurability on
valid histories and the compact horizon. The last premise follows from the
corresponding CausalWorldHyp joint/progressive field. Per-history bounds come
from the data; no uniform bound or
solution-measurability premise is used. Path spaces use supremum-norm Borel
sigma algebras, and W/v stay signed. -/
theorem physical_response_measurable_horizon {N : ℕ}
    (D : Ω → PhysicalCouplingData H N n T Λ)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hdata : ∀ z, (D z).data = d) (hH : 0 ≤ H)
    (hs : Measurable (fun z ↦ (D z).start.val))
    (hw : Measurable (fun z ↦ (D z).driver))
    (hp : Measurable (fun z ↦ (D z).pause true))
    (hu : Measurable (fun p :
      (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) × HorizonTime H ↦
        (D p.1.1).world.input p.1.2.val p.2)) :
    Measurable (fun p : Ω × ClockHistories N ↦ (D p.1).physicalPath p.2) := by
  have hhist (c : Bool) : Measurable (fun p : Ω × ClockHistories N ↦ (p.2 c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp measurable_snd)
  have hum : Measurable (fun p : (Ω × ClockHistories N) × HorizonTime H ↦
      (D p.1.1).world.input (p.1.2 false).val p.2) := by
    have hm : Measurable (fun p : (Ω × ClockHistories N) × HorizonTime H ↦
        ((p.1.1, p.1.2 false), p.2)) :=
      (measurable_fst.fst.prodMk
        ((measurable_pi_apply false).comp measurable_fst.snd)).prodMk measurable_snd
    exact hu.comp hm
  have hqm : Measurable (fun p : (Ω × ClockHistories N) × ℝ ↦
      historyPulse ((D p.1.1).pause true) (p.1.2 true).val p.2) :=
    historyPulse_joint_measurable.comp (((hp.comp measurable_fst.fst).prodMk
      ((hhist true).comp measurable_fst)).prodMk measurable_snd)
  have hr : Measurable (fun p : Ω × ClockHistories N ↦ (D p.1).response p.2) := by
    refine physicalFixedSolution_measurable_horizon (Ω := Ω × ClockHistories N) d hd hH
      (fun p t ↦ (D p.1).world.input (p.2 false).val t)
      (fun p t ↦ historyPulse ((D p.1).pause true) (p.2 true).val t) hum hqm
      ?_ ?_ (fun p t _ i ↦ historyPulse_binary _ _ t i)
      (fun p ↦ (D p.1).start.val) (fun p ↦ (D p.1).driver)
      (fun p ↦ (D p.1).response p.2) (hs.comp measurable_fst) (hw.comp measurable_fst) ?_
    · intro p
      obtain ⟨U, hU, hb⟩ := (D p.1).world.bounded (p.2 false).val (p.2 false).property
      exact ⟨U, hU, fun t ht ↦ by
        simpa only [PhysicalWorld.input, max_eq_left ht.1] using hb t ht⟩
    · intro p t ht
      simpa only [PhysicalWorld.input, max_eq_left ht.1] using
        (D p.1).world.nonnegative (p.2 false).val (p.2 false).property t ht
    · intro p
      simpa only [hdata] using physical_response_spec (D p.1) p.2
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp hr).subtype_mk

end
end MindFormal
