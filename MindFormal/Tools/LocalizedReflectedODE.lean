import MindFormal.Tools.PathwiseContinuation
import Mathlib.Topology.ContinuousMap.Ordered
set_option linter.style.header false

/-!
02.12: measurable-time local coefficient regularity and cutoff continuation.
There is no global linear-growth premise. Boundedness at zero and uniform local
state Lipschitz constants on a fixed horizon are supplied by bounded input in
the assembled application. Drivers are continuous and additive; stochastic
applications are restricted to constant amplitudes.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- 02.12: explicit finite-horizon local drift hypotheses. Joint measurability
alone does not imply integrability in time; the last field supplies the needed
bound at zero, and the second makes local state constants uniform in time. -/
structure LocalDriftOn {I : Type*} [Fintype I] (H : ℝ)
    (b : ℝ → (I → ℝ) → I → ℝ) : Prop where
  /-- 02.12: ordinary joint measurability of the time/state coefficient. -/
  measurable : Measurable (Function.uncurry b)
  /-- 02.12: one state Lipschitz constant for each ball over the finite horizon. -/
  lipschitz : ∀ R : ℝ, 0 < R → ∃ L : ℝ≥0, ∀ t ∈ Icc 0 H,
    LipschitzOnWith L (b t) (Metric.closedBall 0 R)
  /-- 02.12: local-in-time bound at the zero state, not on a solution. -/
  bounded_zero : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ M

/-- 02.12, constant-amplitude local construction. For H>=0, finite
coordinates and LocalDriftOn (joint measurability, uniform local state Lipschitz
constants and bounded drift at zero), the drift is interval integrable along
every continuous candidate. No global growth or bound on a solution is assumed. -/
theorem localDrift_integrable {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) {b : ℝ → (I → ℝ) → I → ℝ} (hb : LocalDriftOn H b)
    (x : C(HorizonTime H, I → ℝ)) :
    IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H := by
  obtain ⟨L, hL⟩ := hb.lipschitz (‖x‖ + 1) (by positivity)
  obtain ⟨M, _, hM⟩ := hb.bounded_zero
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
  have hm := hb.measurable.comp
    (measurable_id.prodMk (x.IccExtend hH).continuous.measurable)
  apply Integrable.of_bound hm.aestronglyMeasurable.restrict ((L : ℝ) * ‖x‖ + M)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  have hx : x t' ∈ Metric.closedBall 0 (‖x‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [x.norm_coe_le_norm t']
  have hz : (0 : I → ℝ) ∈ Metric.closedBall 0 (‖x‖ + 1) := by
    simp only [Metric.mem_closedBall, dist_self]
    positivity
  have h := (hL t ht).dist_le_mul _ hx _ hz
  rw [dist_eq_norm, dist_zero_right] at h
  change ‖b t (x.IccExtend hH t)‖ ≤ (L : ℝ) * ‖x‖ + M
  rw [show x.IccExtend hH t = x t' from Set.IccExtend_val hH x t']
  calc
    _ ≤ ‖b t (x t') - b t 0‖ + ‖b t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * ‖x t'‖ + M := add_le_add h (hM t ht)
    _ ≤ _ := by gcongr; exact x.norm_coe_le_norm t'

/-- 02.12, constant-amplitude localization. For finite coordinates and
LocalDriftOn, precomposing with a positive-radius coordinate clamp yields a
jointly measurable, globally state-Lipschitz drift with a nonnegative bound
at zero on the given horizon. The constants may depend on the cutoff radius. -/
theorem localDrift_cutoff {H : ℝ} {I : Type*} [Fintype I]
    {b : ℝ → (I → ℝ) → I → ℝ} (hb : LocalDriftOn H b)
    {R : ℝ} (hR : 0 < R) :
    Measurable (Function.uncurry (fun t z ↦ b t (vectorClamp R hR.le z))) ∧
    ∃ L : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      (∀ t ∈ Icc 0 H, LipschitzWith L (fun z ↦ b t (vectorClamp R hR.le z))) ∧
      ∀ t ∈ Icc 0 H, ‖b t (vectorClamp R hR.le 0)‖ ≤ M := by
  refine ⟨hb.measurable.comp (measurable_fst.prodMk
    ((vectorClamp_lipschitz (I := I) hR.le).continuous.measurable.comp measurable_snd)), ?_⟩
  obtain ⟨L, hL⟩ := hb.lipschitz R hR
  obtain ⟨M, hM, hm⟩ := hb.bounded_zero
  refine ⟨L, M, hM, ?_, ?_⟩
  · intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    apply ((hL t ht).dist_le_mul _ (vectorClamp_ball hR.le z).1
      _ (vectorClamp_ball hR.le z').1).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    simpa using (vectorClamp_lipschitz (I := I) hR.le).dist_le_mul z z'
  · intro t ht
    rw [(vectorClamp_ball hR.le (0 : I → ℝ)).2 (by simpa using hR.le)]
    exact hm t ht

/-- 02.12, constant-amplitude uniqueness. On H>=0, for finite coordinates,
any floor mask/start and continuous additive driver, LocalDriftOn suffices
for uniqueness of continuous reflected solutions on that horizon. A common
cutoff contains both compact path ranges; no growth bound or global existence
of the original equation is an assumption. -/
theorem localDrift_solution_unique {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) {b : ℝ → (I → ℝ) → I → ℝ}
    (hb : LocalDriftOn H b) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ))
    (hx : timeReflectedPicard hH reflect b (localDrift_integrable hH hb) start w x = x)
    (hy : timeReflectedPicard hH reflect b (localDrift_integrable hH hb) start w y = y) :
    x = y := by
  let Q := max ‖x‖ ‖y‖ + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨hm, L, M, _, hL, hM⟩ := localDrift_cutoff hb hQ
  let c := fun t z ↦ b t (vectorClamp Q hQ.le z)
  let hi := timeDrift_intervalIntegrable hH c hm hL M hM
  obtain ⟨p, _, hp⟩ := timeReflectedODE_global_lipschitz hH reflect c hm hL M hM start w
  have hfix (u : C(HorizonTime H, I → ℝ)) (hu : ‖u‖ ≤ max ‖x‖ ‖y‖)
      (huf : timeReflectedPicard hH reflect b (localDrift_integrable hH hb) start w u = u) :
      timeReflectedPicard hH reflect c hi start w u = u := by
    have he := timeReflectedPicard_congr_drift hH reflect c b hi
      (localDrift_integrable hH hb) start w u (fun t ↦ by
        dsimp [c]
        rw [(vectorClamp_ball hQ.le (u t)).2 (by
          have hg := (u.norm_coe_le_norm t).trans hu
          dsimp [Q]
          linarith)])
    exact he.trans huf
  exact (hp x (hfix x (le_max_left _ _) hx)).trans
    (hp y (hfix y (le_max_right _ _) hy)).symm

/-- 02.12, constant-amplitude continuation by a priori cutoff estimates.
On H>=0, finite coordinates, any floor mask/start and continuous additive
driver, assume LocalDriftOn and a nonnegative B bounding every cutoff solution,
independently of its positive cutoff radius. Then the original reflected
equation has a unique continuous solution on [0,H]. The cutoff solutions are
constructed, not assumed to exist; subsequent staged theorems derive B from
primitive coefficient bounds rather than taking this estimate as a new axiom. -/
theorem localDrift_continue_of_cutoff_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) {b : ℝ → (I → ℝ) → I → ℝ}
    (hb : LocalDriftOn H b) (start : I → ℝ) (w : C(HorizonTime H, I → ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ R : ℝ, ∀ hR : 0 < R, ∀ x : C(HorizonTime H, I → ℝ),
      ∀ hf : IntervalIntegrable (fun t ↦ b t (vectorClamp R hR.le (x.IccExtend hH t))) volume 0 H,
      reflectedForcing hH reflect _ hf start w = x → ∀ t, ‖x t‖ ≤ B) :
    ∃! x : C(HorizonTime H, I → ℝ),
      timeReflectedPicard hH reflect b (localDrift_integrable hH hb) start w x = x := by
  let R := B + 1
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨hm, L, M, _, hL, hM⟩ := localDrift_cutoff hb hR
  let c := fun t z ↦ b t (vectorClamp R hR.le z)
  let hi := timeDrift_intervalIntegrable hH c hm hL M hM
  obtain ⟨x, hx, _⟩ := timeReflectedODE_global_lipschitz hH reflect c hm hL M hM start w
  have hxB := hbound R hR x (hi x) hx
  have he := timeReflectedPicard_congr_drift hH reflect c b hi
    (localDrift_integrable hH hb) start w x (fun t ↦ by
      dsimp [c]
      rw [(vectorClamp_ball hR.le (x t)).2 (by
        have hg := hxB t
        dsimp [R]
        linarith)])
  have hxe := he.symm.trans hx
  exact ⟨x, hxe, fun y hy ↦ localDrift_solution_unique hH reflect hb start w y x hy hxe⟩

end
end MindFormal
