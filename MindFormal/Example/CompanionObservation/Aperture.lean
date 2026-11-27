import MindFormal.Example.CompanionObservation.Preparation
import MindFormal.Tools.BrownianQuadraticVariation

set_option linter.style.header false

namespace MindFormal.CompanionObservation.Aperture
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := Preparation.Coord

/-- A bounded positive raw-input loading. C3 permits this dependence. -/
def size (z : InstanceArguments 1 1 Unit Unit) : ℝ := 2 + Real.sin (z.2.1 0)

def loading (z : InstanceArguments 1 1 Unit Unit) : Coord → Coord → ℝ :=
  size z • PageReductions.Flat.matrix (Preparation.parameters 1)

theorem size_bounds (z : InstanceArguments 1 1 Unit Unit) : size z ∈ Icc (1 : ℝ) 3 := by
  constructor <;> dsimp [size]
  · linarith [Real.neg_one_le_sin (z.2.1 0)]
  · linarith [Real.sin_le_one (z.2.1 0)]

theorem loading_smooth : ContDiff ℝ 1 loading := by
  unfold loading size
  fun_prop

theorem loading_bound (z : InstanceArguments 1 1 Unit Unit) :
    ‖loading z‖ ≤ 3 * ‖PageReductions.Flat.matrix (Preparation.parameters 1)‖ := by
  rw [loading, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by norm_num)
    (size_bounds z).1)]
  exact mul_le_mul_of_nonneg_right (size_bounds z).2 (norm_nonneg _)

/-- D=q, zero primary delivery, and one sensed set chosen explicitly.
All I/II/III/D4 coefficients and native IV/V data remain present. -/
def mind (sensed : Finset (Fin 1)) : EquationInstance 1 1 Unit Unit Coord :=
  { Preparation.mind 1 with
    sensed := sensed
    primary := ∅
    delivery := fun _ ↦ 0
    drive := fun _ q _ ↦ q
    amplitude := loading }

theorem regular (sensed : Finset (Fin 1)) : PresenceIndependentRegularity (mind sensed).drift := by
  refine { (Preparation.admission 1).regular with
    drive := fun _ _ ↦ admitted_lipschitz_on_balls (LipschitzWith.const _) _
    reward := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    drive_growth := ?_ }
  refine ⟨1, by norm_num, fun u hu q hq v ↦ ?_⟩
  change |q| ≤ 1 * (1 + u + ‖v‖)
  rcases hq with rfl | hq
  · simp only [abs_zero, one_mul]
    linarith [norm_nonneg v]
  · change q = 1 at hq
    rw [hq]
    simp only [abs_one, one_mul]
    linarith [norm_nonneg v]

theorem admission (sensed : Finset (Fin 1)) : InstanceAdmission (mind sensed) := by
  refine { Preparation.admission 1 with
    primary_sensed := Finset.empty_subset _
    regular := regular sensed
    drive_bounded_lipschitz := admitted_lipschitz_on_balls
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd) _
    delivery_lipschitz := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    delivery_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    drive_nonnegative := ?_
    drive_input_monotone := fun _ _ _ _ _ _ _ _ ↦ le_rfl
    drive_attended := fun _ _ _ ↦ by norm_num [mind]
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun _ _ q _ _ _ _ ↦ ⟨|q|, fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ rfl
    delivery_nonnegative := fun _ _ ↦ le_rfl
    delivery_zero := rfl
    amplitude_lipschitz := lipschitzOnBalls_of_locallyLipschitz loading_smooth.locallyLipschitz _
    amplitude_growth := ?_
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · intro u _ q hq v
    change 0 ≤ q
    rcases hq with rfl | hq
    · exact le_rfl
    · change q = 1 at hq
      rw [hq]
      norm_num
  · refine ⟨3 * ‖PageReductions.Flat.matrix (Preparation.parameters 1)‖,
      mul_nonneg (by norm_num) (norm_nonneg _), fun z _ ↦ ?_⟩
    exact (loading_bound z).trans (le_mul_of_one_le_right (by positivity) (by simp))
  · refine ⟨3 * ‖PageReductions.Flat.matrix (Preparation.parameters 1)‖, fun z _ i ↦ ?_⟩
    exact (norm_le_pi_norm (loading z) (.inr (.inl i))).trans (loading_bound z)
  · intro z _ i hz
    have he := congrFun hz (.inr (.inl i))
    have hp : 0 < size z := lt_of_lt_of_le (by norm_num) (size_bounds z).1
    exact hp.ne' (by simpa [mind, loading, PageReductions.Flat.matrix,
      Preparation.parameters] using he)
  · intro z _ i j hz
    have he := congrFun hz (.inl (i, j))
    have hp : 0 < size z := lt_of_lt_of_le (by norm_num) (size_bounds z).1
    exact hp.ne' (by simpa [mind, loading, PageReductions.Flat.matrix,
      Preparation.parameters] using he)
  · intro z _ i t hz
    have he := congrFun (congrFun hz 0) (.inr (.inr (.inl (i, 0, t))))
    have hp : 0 < size z := lt_of_lt_of_le (by norm_num) (size_bounds z).1
    exact hp.ne' (by simpa [mind, loading, PageReductions.Flat.matrix,
      Preparation.parameters] using he)
  · intro z i l j
    simp [mind, loading, PageReductions.Flat.matrix]

/-- The D11 aperture acts before the drive and primary delivery. -/
def received (sensed : Finset (Fin 1)) (raw : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i ↦ if i ∈ sensed then raw i else 0

theorem off_sensed (sensed : Finset (Fin 1)) (raw : Fin 1 → ℝ) (i : Fin 1)
    (hi : i ∉ sensed) : received sensed raw i = 0 := by simp [received, hi]

/-- Held comparison of the FULL assembled drift, including III and D4.
No equality of diffusion or of worlds is inferred from this equality. -/
theorem held_drift (sensed : Finset (Fin 1)) (raw raw' q : Fin 1 → ℝ)
    (s : MindState (Fin 1) 1 Unit Unit) :
    assembledDrift (mind sensed).drift (received sensed raw) q s =
      assembledDrift (mind sensed).drift (received sensed raw') q s := by
  rfl

/-- The native relation innovation variance, against the original source
basis, can differ at the same physical state/mode despite that drift equality. -/
theorem held_loading_separation :
    (∑ j : Coord, ((mind Finset.univ).amplitude (0, 0, 0) (.inl (0, 0)) j) ^ 2) = 4 ∧
    (∑ j : Coord, ((mind Finset.univ).amplitude
      (0, (fun _ ↦ Real.pi / 2), 0) (.inl (0, 0)) j) ^ 2) = 9 := by
  constructor <;> norm_num [mind, loading, size, PageReductions.Flat.matrix,
    Preparation.parameters, Pi.smul_apply]

/-- Original innovations for a held raw input, not a behavioral decoder. -/
def heldInnovation {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)
    (u : Fin 1 → ℝ) (t : ℝ≥0) : Ω → ℝ :=
  loadedSum ((mind Finset.univ).amplitude (0, u, 0) (.inl (0, 0))) G.brownian t

theorem held_innovation_laws_ne {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Coord) (t : ℝ≥0) (ht : 0 < t) :
    G.μ.map (heldInnovation G 0 t) ≠
      G.μ.map (heldInnovation G (fun _ ↦ Real.pi / 2) t) := by
  have := G.probability
  have hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hm (u : Fin 1 → ℝ) : Measurable (heldInnovation G u t) :=
    hB.measurable_loadedSum _ t
  intro he
  have hc : cov[heldInnovation G 0 t, heldInnovation G 0 t; G.μ] =
      cov[heldInnovation G (fun _ ↦ Real.pi / 2) t,
        heldInnovation G (fun _ ↦ Real.pi / 2) t; G.μ] := by
    calc
      _ = cov[id, id; G.μ.map (heldInnovation G 0 t)] :=
        (covariance_map measurable_id.aestronglyMeasurable
          measurable_id.aestronglyMeasurable (hm 0).aemeasurable).symm
      _ = cov[id, id; G.μ.map (heldInnovation G (fun _ ↦ Real.pi / 2) t)] := by rw [he]
      _ = _ := covariance_map measurable_id.aestronglyMeasurable
        measurable_id.aestronglyMeasurable (hm _).aemeasurable
  have h0 := loaded_covariance G.isBrownian G.joint_independent
    ((mind Finset.univ).amplitude (0, 0, 0) (.inl (0, 0))) (s := t) (t := t) le_rfl
  have h1 := loaded_covariance G.isBrownian G.joint_independent
    ((mind Finset.univ).amplitude (0, (fun _ ↦ Real.pi / 2), 0) (.inl (0, 0)))
    (s := t) (t := t) le_rfl
  change _ = loadNormSq _ * t at h0 h1
  change cov[loadedSum _ _ _, loadedSum _ _ _; G.μ] =
    cov[loadedSum _ _ _, loadedSum _ _ _; G.μ] at hc
  rw [h0, h1] at hc
  dsimp only [loadNormSq] at hc
  rw [held_loading_separation.1, held_loading_separation.2] at hc
  have ht' : (0 : ℝ) < t := ht
  nlinarith

end
end MindFormal.CompanionObservation.Aperture
