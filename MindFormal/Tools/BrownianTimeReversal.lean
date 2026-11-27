import MindFormal.Tools.BrownianReflectionPrinciple
import MindFormal.Tools.LoadedBrownian
import MindFormal.Tools.Skorokhod
set_option linter.style.header false

/-! A time reversal route to the actual zero-floor reflected endpoint law. Reversing
increments before a finite horizon and leaving later increments in place preserves the
Brownian law. This does not identify a killed transition kernel. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace BrownianReversal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Reverse the increments before `T`; keep the later increments. -/
def reverse (B : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then B T ω - B (T - t) ω else B t ω - B 0 ω

theorem reverse_gaussian (hB : IsBrownianReal B μ) (T : ℝ≥0) :
    IsGaussianProcess (reverse B T) μ := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases ht : t ≤ T
  · refine ⟨{T, T-t},
      { toFun := fun x ↦ x ⟨T, by simp⟩ - x ⟨T-t, by simp⟩
        map_add' := by intros; dsimp; ring
        map_smul' := by intros; dsimp; ring }, ?_⟩
    intro ω
    simp [reverse, ht]
  · refine ⟨{t, 0},
      { toFun := fun x ↦ x ⟨t, by simp⟩ - x ⟨0, by simp⟩
        map_add' := by intros; dsimp; ring
        map_smul' := by intros; dsimp; ring }, ?_⟩
    intro ω
    simp [reverse, ht]

/-- Finite-horizon increment reversal is still a Brownian motion. -/
theorem reverse_brownian (hB : IsBrownianReal B μ) (T : ℝ≥0) :
    IsBrownianReal (reverse B T) μ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL (t) := brownian_memLp_two hB t
  have hm (t) := (hL t).integrable one_le_two
  refine ⟨(reverse_gaussian hB T).isPreBrownianReal_of_covariance
    (fun t ↦ ?_) (fun s t hst ↦ ?_), ?_⟩
  · by_cases ht : t ≤ T <;> simp only [reverse, ht, ite_true, ite_false]
    all_goals rw [integral_sub (hm _) (hm _), hB.integral_eval, hB.integral_eval, sub_self]
  · have hcov (a b c d : ℝ≥0) :
        cov[fun ω ↦ B a ω - B b ω, fun ω ↦ B c ω - B d ω; μ] =
          (min a c : ℝ≥0) - (min a d : ℝ≥0) -
            ((min b c : ℝ≥0) - (min b d : ℝ≥0)) := by
      change cov[B a - B b, B c - B d; μ] = _
      rw [covariance_sub_left (hL a) (hL b) ((hL c).sub (hL d)),
        covariance_sub_right (hL a) (hL c) (hL d),
        covariance_sub_right (hL b) (hL c) (hL d)]
      simp only [hB.covariance_fun_eval]
    change cov[fun ω ↦ reverse B T s ω, fun ω ↦ reverse B T t ω; μ] = _
    by_cases ht : t ≤ T
    · have hs := hst.trans ht
      simp only [reverse, ht, hs, ite_true]
      rw [hcov, min_self, min_eq_right (tsub_le_self : T-t ≤ T),
        min_eq_left (tsub_le_self : T-s ≤ T),
        min_eq_right (tsub_le_tsub_left hst T),
        NNReal.coe_sub hs, NNReal.coe_sub ht]
      ring
    · by_cases hs : s ≤ T
      · simp only [reverse, ht, hs, ite_true, ite_false]
        rw [hcov, min_eq_left (le_of_not_ge ht), min_zero, min_zero,
          min_eq_left ((tsub_le_self : T-s ≤ T).trans (le_of_not_ge ht)),
          NNReal.coe_sub hs]
        simp
      · simp only [reverse, ht, hs, ite_false]
        rw [hcov, min_eq_left hst, min_zero, zero_min, min_self]
        simp
  · filter_upwards [hB.cont] with ω hc
    unfold reverse
    apply Continuous.if_le
      (continuous_const.sub (hc.comp (by fun_prop : Continuous (fun t : ℝ≥0 ↦ T-t))))
      (hc.sub continuous_const) continuous_id continuous_const
    intro t ht
    change t = T at ht
    subst t
    simp

/-- A Brownian sample on the real-time interval used by the native Skorokhod map. -/
def samplePath (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) (ω : Ω) :
    C(HorizonTime (T : ℝ), ℝ) :=
  ⟨fun t ↦ B ⟨t, t.2.1⟩ ω, (hc ω).comp (by fun_prop)⟩

/-- The terminal value of the actual minimal zero-floor reflection. -/
def floorEndpoint (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) (ω : Ω) : ℝ :=
  floorReflection (samplePath hc T ω) ⟨T, T.coe_nonneg, le_rfl⟩

omit [MeasurableSpace Ω] in
/-- Pathwise, the reflected endpoint is the maximum of the reversed increments.
This is not a pathwise identification of the reflected process with absolute Brownian motion. -/
theorem floorEndpoint_ge_iff (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    {ω : Ω} (h0 : B 0 ω = 0) (a : ℝ) :
    a ≤ floorEndpoint hc T ω ↔ ∃ t ≤ T, a ≤ reverse B T t ω := by
  let f := samplePath hc T ω
  let e : HorizonTime (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  have he : floorEndpoint hc T ω = B T ω + floorRegulator f e := rfl
  rw [he]
  constructor
  · intro ha
    obtain ⟨s, _, hs⟩ := floorRegulator_attained f e
    let u : ℝ≥0 := ⟨s, s.2.1⟩
    have hu : u ≤ T := s.2.2
    change floorRegulator f e = max (-(B u ω)) 0 at hs
    by_cases hb : 0 ≤ B u ω
    · refine ⟨T, le_rfl, ?_⟩
      simp only [reverse, le_refl, ite_true, tsub_self, h0, sub_zero]
      rw [hs, max_eq_right (neg_nonpos.mpr hb), add_zero] at ha
      exact ha
    · refine ⟨T-u, tsub_le_self, ?_⟩
      rw [reverse, ite_eq_left (tsub_le_self : T-u ≤ T), tsub_tsub_cancel_of_le hu]
      rw [hs, max_eq_left (neg_nonneg.mpr (le_of_not_ge hb))] at ha
      linarith
  · rintro ⟨t, ht, ha⟩
    let s : HorizonTime (T : ℝ) :=
      ⟨((T-t : ℝ≥0) : ℝ), (T-t).coe_nonneg, by exact_mod_cast (tsub_le_self : T-t ≤ T)⟩
    have hr := (le_max_left (-(f s)) 0).trans (floorRegulator_ge f s e (by
      exact s.2.2))
    change -(B (T-t) ω) ≤ floorRegulator f e at hr
    rw [reverse, ite_eq_left ht] at ha
    linarith

omit [MeasurableSpace Ω] in
/-- A hit by the actual minimal floor process is a drawup of the original driver.
Unlike the endpoint tail, this depends on the ordered pair of times. It isolates the
path event whose law is needed for the reflecting/absorbing passage comparison. -/
theorem floorHit_iff_drawup (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    {ω : Ω} (h0 : B 0 ω = 0) (a : ℝ) :
    (∃ v ≤ T, a ≤ floorEndpoint hc v ω) ↔
      ∃ u v : ℝ≥0, u ≤ v ∧ v ≤ T ∧ a ≤ B v ω - B u ω := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨s, hs, ha⟩ := (floorEndpoint_ge_iff hc v h0 a).mp h
    refine ⟨v-s, v, tsub_le_self, hv, ?_⟩
    simpa only [reverse, ite_eq_left hs] using ha
  · rintro ⟨u, v, huv, hv, ha⟩
    refine ⟨v, hv, (floorEndpoint_ge_iff hc v h0 a).mpr ⟨v-u, tsub_le_self, ?_⟩⟩
    simpa only [reverse, ite_eq_left (tsub_le_self : v-u ≤ v), tsub_tsub_cancel_of_le huv] using ha

/-- **The zero-start reflected Brownian endpoint tail.** The path is the actual
minimal Skorokhod reflection, and its upper tail is twice the centered Gaussian upper
tail. Killing at an upper level, and a nonzero entering position, are separate problems. -/
theorem floorEndpoint_tail (hB : IsBrownianReal B μ)
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) {T : ℝ≥0} (hT : T ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ floorEndpoint hc T ω} = 2 * (gaussianReal 0 T).real (Ici a) := by
  have he : {ω | a ≤ floorEndpoint hc T ω} =ᵐ[μ]
      {ω | ∃ t ≤ T, a ≤ reverse B T t ω} := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    exact propext (floorEndpoint_ge_iff hc T hω a)
  exact (measureReal_congr he).trans
    (BrownianFiltration.reflection_principle (reverse_brownian hB T) ha hT)

end BrownianReversal
end
end MindFormal
