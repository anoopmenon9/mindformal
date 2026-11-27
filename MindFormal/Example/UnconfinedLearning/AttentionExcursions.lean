import MindFormal.Example.UnconfinedLearning.Construction
import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.BrownianOccupation.BlockRecurrence
set_option linter.style.header false

/-! Excursions of the original activity coordinate, with every writer,
the actual target, its original innovation and its floor push retained. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

abbrev activityCoord : Coord := .inr (.inl 0)

theorem driver_activity (ε : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Coord) (t : ℝ≥0) (ω : Ω) :
    ((constantNoise ε).noise G).driver.path t ω activityCoord =
      ε * G.brownian activityCoord t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    constantNoise, mind, activityCoord]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem activity_large_increment (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (a : ℝ) (ha : 0 ≤ a)
    (hinc : 3 < (global ε hε G hG ω).driver (a + 1).toNNReal activityCoord -
      (global ε hε G hG ω).driver a.toNNReal activityCoord) :
    ∃ r ∈ Icc a (a + 1), (6 / 5 : ℝ) < mindActivity ((global ε hε G hG ω).state r) 0 := by
  let D := global ε hε G hG ω
  by_contra hn
  have hb : ∀ r ∈ Icc a (a + 1), mindActivity (D.state r) 0 ≤ (6 / 5 : ℝ) := by
    intro r hr
    exact not_lt.mp (fun h ↦ hn ⟨r,hr,h⟩)
  have hi := physicalGlobal_drift_coordinate_integrable D activityCoord ha
    (by linarith : a ≤ a+1)
  have hm := intervalIntegral.integral_mono_on (by linarith : a ≤ a+1)
    (intervalIntegrable_const (c := -(6 / 5 : ℝ))) hi (fun r hr ↦ by
      change -(6 / 5 : ℝ) ≤ 1 * (D.target 0 r - mindActivity (D.state r) 0)
      linarith [(D.target_bounds 0 r).1, hb r hr])
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at hm
  have he := D.activity_increment 0 ha (by linarith : a ≤ a+1)
  have hp := (physicalGlobal_reflection_field D 0).2.2.1 ha
    (by linarith : 0 ≤ a+1) (by linarith : a ≤ a+1)
  have hx0 := (D.realPath a).property.1 0
  change 0 ≤ mindActivity (D.state a) 0 at hx0
  change mindActivity (D.state (a + 1)) 0 - mindActivity (D.state a) 0 =
    (∫ r in a..a+1, assembledDrift D.data (D.input r) (D.pulse r) (D.state r) activityCoord) +
      (D.driver (a + 1).toNNReal activityCoord - D.driver a.toNNReal activityCoord) +
      (D.realPush (a + 1) 0 - D.realPush a 0) at he
  linarith [hb (a + 1) ⟨by linarith,le_rfl⟩]

/-- Original activity-noise increments are large on arbitrarily late unit
blocks. Second Borel--Cantelli and the existing whole-block Brownian law
discharge recurrence; independence and a success chance are not premises. -/
theorem ae_large_activity_increments (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) :
    ∀ᵐ ω ∂G.μ, ∃ᶠ n : ℕ in atTop,
      3 < ε * (G.brownian activityCoord ((n:ℝ≥0)+1) ω -
        G.brownian activityCoord (n:ℝ≥0) ω) := by
  have hB := G.isBrownian activityCoord
  have hs : StrictMono (fun n : ℕ ↦ (n : ℝ≥0)) := by
    intro n m hnm
    change (n : ℝ≥0) < (m : ℝ≥0)
    exact_mod_cast hnm
  let y : ℝ≥0 → ℝ := fun t ↦ (3/ε+1)*(t:ℝ)
  have hr := BrownianOccupation.ae_frequently_scaledBlock_tube
    hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk
    hs y (by fun_prop) (by simp [y]) (by norm_num : (0:ℝ) < 1)
  filter_upwards [hr, hB.mk_ae_forall_eq] with ω hω he
  apply hω.mono
  intro n hn
  have h := (abs_lt.mp (hn 1 le_rfl)).1
  have h' : -1 < (G.brownian activityCoord ((n:ℝ≥0)+1) ω -
      G.brownian activityCoord (n:ℝ≥0) ω) - (3/ε+1) := by
    simpa [BrownianOccupation.scaledBlock, y, Nat.cast_add, he] using h
  have hh := mul_lt_mul_of_pos_left h' hε
  have hd : ε*(3/ε) = 3 := mul_div_cancel₀ _ hε.ne'
  nlinarith

/-- All-time excursions belong to the same constructed global activity
path, with no substituted scalar process. -/
theorem ae_late_activity (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ R : ℝ, ∃ t, R ≤ t ∧ 0 ≤ t ∧
      (6 / 5 : ℝ) < mindActivity ((global ε hε G hG ω).state t) 0 := by
  filter_upwards [ae_large_activity_increments ε hε G,
    physicalBrownian_global_identification (data ε hε G hG).toPhysicalNoiseData]
    with ω hr hi
  intro R
  obtain ⟨n,hnR,hn⟩ := Filter.frequently_atTop.mp hr (⌈max R 0⌉₊)
  have hR : R ≤ (n : ℝ) := le_trans (le_max_left _ _)
    ((Nat.le_ceil _).trans (by exact_mod_cast hnR))
  have hd (t : ℝ≥0) : (global ε hε G hG ω).driver t activityCoord =
      ε * G.brownian activityCoord t ω := by
    have h := congrArg (fun s ↦ s activityCoord) (hi.1 t)
    change (global ε hε G hG ω).driver t activityCoord =
      ((constantNoise ε).noise G).driver.path t ω activityCoord at h
    exact h.trans (driver_activity ε G t ω)
  have hn' : 3 < (global ε hε G hG ω).driver ((n:ℝ)+1).toNNReal activityCoord -
      (global ε hε G hG ω).driver (n:ℝ).toNNReal activityCoord := by
    rw [hd,hd, Real.toNNReal_add (by positivity) (by norm_num),
      Real.toNNReal_natCast, Real.toNNReal_one]
    simpa only [mul_sub] using hn
  obtain ⟨t,ht,hx⟩ := activity_large_increment ε hε G hG ω n (by positivity) hn'
  exact ⟨t,hR.trans ht.1,(by positivity : (0:ℝ) ≤ n).trans ht.1,hx⟩

end
end MindFormal.UnconfinedLearning
