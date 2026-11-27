import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.FrozenScoreBounds
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {S : PhysicalNoiseData Ω N n T Λ J 𝒩} [IsProbabilityMeasure S.μ]
    {H : ℝ≥0} {R : Ω → LearningReference S.data H}

/-- 02.20, 04.24, 05.26: actual native read of the constructed global run. -/
def learningScoreActual (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (f : C(NativeReadState n T, ℝ)) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  f (physicalReadState i ((S.globalData z).realPath t))

/-- 02.20, 04.23: reference read retains variation in the prepared criterion. -/
def learningScoreReference {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : Ω → LearningReference d H) (f : C(NativeReadState n T, ℝ))
    (z : Ω) (i : Fin N) (t : ℝ) : ℝ := f (physicalReadState i ((R z).realPath t))

/-- 02.20: event constructed from the source innovations and world controls. -/
def LearningCorridorControl.good (P : LearningCorridorControl S R) : Set Ω :=
  (physical_learning_event S R P).choose

/-- 02.20, 05.26 HW20: primitive probability data, verified full-learning
reference family, uniform coefficient/input/focus/start/innovation controls
and strict closure derive ONE measurable event, its mass, full-state distance
and box enclosure. The reference may vary with preparation; no independence
from innovations is used and no solved actual equation is a hypothesis. -/
theorem learning_good_spec (P : LearningCorridorControl S R) :
    MeasurableSet P.good ∧ 1-P.failure ≤ S.μ.real P.good ∧
      ∀ z ∈ P.good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖(S.globalData z).state t-(R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧
        ‖(S.globalData z).state t‖ ≤ P.B+P.C := by
  have h := (physical_learning_event S R P).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- 02.20 RP7/RP10: primitive probability data, a verified learning reference family
and a corridor control give, on the SAME constructed event as `learning_good_spec`,
each coordinate's raw-noise bound: at every time up to the horizon, every coordinate
of the noise driver is within the driver's allowance at the control's source levels,
an allowance the control's rows bound by dw. -/
theorem learning_good_noise (P : LearningCorridorControl S R) :
    ∀ z ∈ P.good, ∀ t ≤ H, ∀ i, |S.driver.path t z i| ≤ S.driver.allow P.levels i :=
  (physical_learning_event S R P).choose_spec.2.2.2

/-- 02.20, 04.24: every coordinate of the actual complete run is within
the computed error of its verified continuing reference, on the constructed
event and closed horizon. This follows from full-state distance, not a Tube premise. -/
theorem learning_state_distance (P : LearningCorridorControl S R)
    (z : Ω) (hz : z ∈ P.good) (j : CoordinateIndex (Fin N) n T Λ)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |(S.globalData z).state t j-(R z).path.IccExtend H.coe_nonneg t j| ≤ P.error := by
  exact (norm_le_pi_norm ((S.globalData z).state t-
    (R z).path.IccExtend H.coe_nonneg t) j).trans ((learning_good_spec P).2.2 z hz t ht).1

/-- 02.20: native read error includes all signed values and the full state. -/
def LearningCorridorControl.scoreError (P : LearningCorridorControl S R)
    (f : C(NativeReadState n T, ℝ)) (hf : LocallyLipschitz f) : ℝ :=
  2*physicalScoreConstant f hf (P.B+P.C)*P.error

/-- 02.20, 04.23: physical C1 score regularity, primitive probability data,
verified learning reference family and uniform controls derive the actual
score distance on the SAME event. Preparation-dependent criteria are allowed;
their distribution is not manufactured by this comparison. -/
theorem learning_score_distance (P : LearningCorridorControl S R)
    (f : C(NativeReadState n T, ℝ)) (hf : LocallyLipschitz f)
    (z : Ω) (hz : z ∈ P.good) (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |learningScoreActual S f z i t-learningScoreReference R f z i t| ≤
      P.scoreError f hf := by
  have he := (learning_good_spec P).2.2 z hz t ht
  have hr : ‖((R z).realPath t).val‖ ≤ P.B+P.C := by
    change ‖(R z).path.IccExtend H.coe_nonneg t‖ ≤ P.B+P.C
    rw [show (R z).path.IccExtend H.coe_nonneg t = (R z).path ⟨t, ht⟩ from
      Set.IccExtend_val H.coe_nonneg (R z).path ⟨t, ht⟩]
    exact (P.reference_bound z ⟨t, ht⟩).trans (le_add_of_nonneg_right P.hC)
  exact (physicalScore_fullState_bound f hf ((S.globalData z).realPath t)
    ((R z).realPath t) he.2 hr i).trans
    (mul_le_mul_of_nonneg_left he.1 (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)))
end
end MindFormal
