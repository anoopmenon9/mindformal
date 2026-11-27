import MindFormal.Equations.PhysicalCoefficientRegularity
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
open scoped NNReal

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

/-- 02.20 RP7--RP9: the verified physical extension of the full drift. -/
def extendedCompleteDrift (d : MindDriftData C n T Λ) (z : MindArguments C n T Λ) :=
  assembledDrift (extendMindData d) z.1 z.2.1 z.2.2

/-- 02.20 RP7--RP9, constant amplitudes: primitive physical regularity
produces a finite Lipschitz constant on any joint closed input/mode/state
ball. The radius is arbitrary; both writers, every pool/residual contributor
and D4 remain in the bounded function. No solution or box enclosure is assumed. -/
theorem extendedCompleteDrift_lipschitz (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) (A : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (extendedCompleteDrift d)
      (Metric.closedBall 0 A) := by
  have hf := assembledDrift_localLipschitz (extendMindData d) (extendMindData_regular d hd)
  exact hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)

/-- 02.20: choose the proved finite joint coefficient constant. -/
def fullBoxLipschitz (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (U R : ℝ) : ℝ≥0 := Classical.choose (extendedCompleteDrift_lipschitz d hd (U+1+R))

/-- 02.20 RP7--RP9: the chosen coefficient constant has its proved
Lipschitz property, from finite coordinates and primitive physical regularity.
This is a bound on coefficients, not a path or a probabilistic corridor. -/
theorem fullBoxLipschitz_spec (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) (U R : ℝ) :
    LipschitzOnWith (fullBoxLipschitz d hd U R) (extendedCompleteDrift d)
      (Metric.closedBall 0 (U+1+R)) := by
  exact Classical.choose_spec (extendedCompleteDrift_lipschitz d hd (U+1+R))

/-- 02.20 RP7: a computed bound on every full drift coordinate, including
both II writers, III and D4. It uses the coefficient value at zero and the
proved local Lipschitz constant; no drift bound is an input. -/
def fullBoxDriftBound (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (U R : ℝ) : ℝ := ‖extendedCompleteDrift d 0‖+fullBoxLipschitz d hd U R*(U+1+R)

/-- 02.20 RP7: nonnegative input/state radii make the computed full drift
bound nonnegative. Finite physical coefficients satisfy the primitive C1
conditions; stochastic uses retain constant additive noise. -/
theorem fullBoxDriftBound_nonneg (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) :
    0 ≤ fullBoxDriftBound d hd U R := by
  unfold fullBoxDriftBound
  positivity

/-- 02.20 RP7: joint input/mode/state norm bound. Input radius U>=0,
state radius R>=0 and mode norm<=1 put the arguments in the exact compact
ball used by fullBoxLipschitz. This deterministic geometry uses finite indices. -/
theorem mindArguments_mem_ball {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u q : C → ℝ) (s : MindState C n T Λ)
    (hu : ‖u‖ ≤ U) (hq : ‖q‖ ≤ 1) (hs : ‖s‖ ≤ R) :
    (u,q,s) ∈ Metric.closedBall (0 : MindArguments C n T Λ) (U+1+R) := by
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 02.20 RP7: within a physical input/state box with binary modes, the
computed constant bounds the complete I--III/D4 drift norm and thus both
writer families. Primitive physical C1, finite indices and nonnegative
radii are sufficient. Signed relations/values and every residual entry stay. -/
theorem physicalDrift_box_bound (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u q : C → ℝ) (s : MindState C n T Λ)
    (hu : ‖u‖ ≤ U) (hq : ‖q‖ ≤ 1) (hs : ‖s‖ ≤ R)
    (hun : 0 ≤ u) (hqb : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (hsr : ∀ i, 0 ≤ mindTrace s i) :
    ‖assembledDrift d u q s‖ ≤ fullBoxDriftBound d hd U R := by
  have hz : (0 : MindArguments C n T Λ) ∈ Metric.closedBall 0 (U+1+R) := by
    simp only [Metric.mem_closedBall, dist_self]
    positivity
  have hb := (fullBoxLipschitz_spec d hd U R).dist_le_mul
    (u,q,s) (mindArguments_mem_ball hU hR u q s hu hq hs) 0 hz
  rw [dist_zero_right] at hb
  have he : extendedCompleteDrift d (u,q,s) = assembledDrift d u q s :=
    extendMindData_drift_eq d u q s hun hqb hsr
  rw [he, dist_eq_norm] at hb
  have hn := norm_le_norm_sub_add (assembledDrift d u q s) (extendedCompleteDrift d 0)
  have harg : ‖(u,q,s)‖ ≤ U+1+R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      mindArguments_mem_ball hU hR u q s hu hq hs
  have hk := mul_le_mul_of_nonneg_left harg (fullBoxLipschitz d hd U R).coe_nonneg
  unfold fullBoxDriftBound
  linarith

/-- 02.20 RP8--RP9: the complete physical drift changes by at most the
proved joint coefficient constant times input change plus focus change plus
full state change. Both arguments lie in the given physical box; inputs are
nonnegative and modes binary. No matching native modes or world continuity
is assumed. The constant-amplitude application pays those discrepancies. -/
theorem physicalDrift_box_difference (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u q u₀ q₀ : C → ℝ) (s s₀ : MindState C n T Λ)
    (hu : ‖u‖ ≤ U) (hq : ‖q‖ ≤ 1) (hs : ‖s‖ ≤ R)
    (hu₀ : ‖u₀‖ ≤ U) (hq₀ : ‖q₀‖ ≤ 1) (hs₀ : ‖s₀‖ ≤ R)
    (hun : 0 ≤ u) (hu₀n : 0 ≤ u₀)
    (hqb : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hq₀b : ∀ i, q₀ i ∈ ({0,1} : Set ℝ))
    (hsr : ∀ i, 0 ≤ mindTrace s i) (hs₀r : ∀ i, 0 ≤ mindTrace s₀ i) :
    ‖assembledDrift d u q s-assembledDrift d u₀ q₀ s₀‖ ≤
      fullBoxLipschitz d hd U R*(‖u-u₀‖+‖q-q₀‖+‖s-s₀‖) := by
  have hb := (fullBoxLipschitz_spec d hd U R).dist_le_mul
    (u,q,s) (mindArguments_mem_ball hU hR u q s hu hq hs)
    (u₀,q₀,s₀) (mindArguments_mem_ball hU hR u₀ q₀ s₀ hu₀ hq₀ hs₀)
  rw [show extendedCompleteDrift d (u,q,s) = assembledDrift d u q s from
      extendMindData_drift_eq d u q s hun hqb hsr,
    show extendedCompleteDrift d (u₀,q₀,s₀) = assembledDrift d u₀ q₀ s₀ from
      extendMindData_drift_eq d u₀ q₀ s₀ hu₀n hq₀b hs₀r] at hb
  simp only [dist_eq_norm] at hb
  change ‖assembledDrift d u q s-assembledDrift d u₀ q₀ s₀‖ ≤
    fullBoxLipschitz d hd U R * max ‖u-u₀‖ (max ‖q-q₀‖ ‖s-s₀‖) at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (fullBoxLipschitz d hd U R).coe_nonneg
  exact max_le (by linarith [norm_nonneg (q-q₀), norm_nonneg (s-s₀)])
    (max_le (by linarith [norm_nonneg (u-u₀), norm_nonneg (s-s₀)])
      (by linarith [norm_nonneg (u-u₀), norm_nonneg (q-q₀)]))

/-- 02.20: at one nonnegative input of norm at most U and one binary focus, the complete drift is
Lipschitz in the state, with the proved joint constant, on the states of norm at most R whose
traces are nonnegative. This is the drift's constant on a tube inside that box. -/
theorem physicalDrift_box_lipschitz (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (u q : C → ℝ) (hu : ‖u‖ ≤ U)
    (hun : 0 ≤ u) (hqb : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    LipschitzOnWith (fullBoxLipschitz d hd U R) (assembledDrift d u q)
      {s | ‖s‖ ≤ R ∧ ∀ i, 0 ≤ mindTrace s i} := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' ↦ ?_
  have hq : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    rcases hqb i with h | h <;> simp_all
  have h := physicalDrift_box_difference d hd ((norm_nonneg u).trans hu)
    ((norm_nonneg s).trans hs.1) u q u q s s' hu hq hs.1 hu hq hs'.1 hun hun hqb hqb hs.2 hs'.2
  simpa [dist_eq_norm] using h

end
end MindFormal
