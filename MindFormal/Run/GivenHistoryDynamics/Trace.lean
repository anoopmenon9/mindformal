import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Tools.GroupsWorld.OccupationPredictable
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GivenCompleteHistory ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- Zero D4 loadings identify the entire original stopped row, without
enumerating J or adding any moment condition to the unstopped history. -/
theorem trace_row_zero (k : ℕ) (a : A) (i : Fin (N a)) (l : Λ a) :
    (E.equations.window k).rows a (.inr (.inr (.inr (i,l)))) = 0 := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  have hz : ∀ᵐ z ∂(predMeasure ℱ μ k),
      (E.equations.window k).rows a (.inr (.inr (.inr (i,l)))) j z = 0 := by
    apply ae_predMeasure_of_pathwise_ae
    · exact (Lp.stronglyMeasurable _).measurableSet_eq_fun stronglyMeasurable_const
    · filter_upwards [original_loading E k] with ω hω
      rw [ae_restrict_iff' measurableSet_Ioc] at hω
      filter_upwards [hω] with t ht htk
      rw [ht htk a (.inr (.inr (.inr (i,l)))) j]
      split_ifs
      · exact (E.admitted a).trace_noise_zero _ i l j
      · rfl
  filter_upwards [hz, Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ k)] with z hz h0
  exact hz.trans h0.symm

theorem trace_innovation_zero : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a i l (t : ℝ),
    innovation E k a (.inr (.inr (.inr (i,l)))) ω t = 0 := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ rowCont_loading_zero hB k] with ω hω k a i l t
  simpa only [innovation, trace_row_zero] using hω k t.toNNReal

/-- D4 on the original path: both trace noise and trace push vanish by
admission. Other coordinates may retain arbitrary signed normal pushes. -/
theorem trace_convolution : ∀ᵐ ω ∂μ, ∀ a (j : Fin (N a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) j l =
      Real.exp (-(E.observed.member a).rate l * t) *
        mindTrace (E.observed.path a 0 ω) j l +
      (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ)-s)) *
          mindActivity (state E.observed a ω s) j := by
  filter_upwards [coordinate_dynamics E, E.equations.coverage, E.normal.trace_zero,
    trace_innovation_zero E] with ω he hc hp hn a j l t
  obtain ⟨k, hk⟩ := hc t
  let lr := (E.observed.member a).rate l
  let r : ℝ → ℝ := fun s ↦ mindTrace (state E.observed a ω s) j l
  let x : ℝ → ℝ := fun s ↦ mindActivity (state E.observed a ω s) j
  have hr : Continuous r := (continuous_apply _).comp (state_continuous E a ω)
  have hx : Continuous x := (continuous_apply _).comp (state_continuous E a ω)
  have hw : ∀ s ∈ Icc (0 : ℝ) t, r s = r 0 +
      (∫ u in (0 : ℝ)..s, lr*x u-lr*r u) + (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hh := (he k a t hk (.inr (.inr (.inr (j,l))))).2 s.toNNReal hst
    rw [hp a s.toNNReal j l, hn k a j l s.toNNReal, add_zero, add_zero] at hh
    rw [Real.coe_toNNReal _ hs.1] at hh
    have hh' : r s = r 0 + ∫ u in (0 : ℝ)..s,
        writer E a ω u.toNNReal (.inr (.inr (.inr (j,l)))) := by
      simpa only [r, state, mindTrace, Real.toNNReal_zero] using hh
    rw [hh']
    simp only [add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    change lr*(x u-r u) = lr*x u-lr*r u
    ring
  have hv := linear_variation t.coe_nonneg r (fun _ ↦ 0) (fun _ ↦ lr)
    (fun s ↦ lr*x s) intervalIntegrable_const ((continuous_const.mul hx).intervalIntegrable _ _)
    hr continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hv
  have result : r t = Real.exp (-lr*t)*r 0 + lr * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (-lr*((t : ℝ)-s))*x s := by
    rw [hv, mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    · congr 2
      ring
    · apply intervalIntegral.integral_congr
      intro s _
      change Real.exp (-((t : ℝ)*lr))*(Real.exp (s*lr)*(lr*x s)) = _
      dsimp only
      rw [show -lr*((t : ℝ)-s) = -((t : ℝ)*lr)+s*lr by ring, Real.exp_add]
      ring
  simpa only [r, x, state, Real.toNNReal_coe, Real.toNNReal_zero] using result

end
end MindFormal.GivenHistoryDynamics
