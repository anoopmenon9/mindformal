import MindFormal.Tools.StagedContinuation
import MindFormal.Equations.StagedDriftBounds
import MindFormal.Equations.CoefficientRegularity
set_option linter.style.header false

/-!
02.12: staged a priori bounds for the actual I--III/D4 coefficients.
Every pool contributor and both II writers are retained. No global growth of
the assembled state drift is assumed. Continuous additive drivers are used;
stochastic application is restricted to constant amplitudes.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

/-- 02.12: the first block consists of all activities and all D4 traces. -/
def mindBaseCoordinate {C T Λ : Type*} {n : ℕ} : C ⊕ (C × Λ) → CoordinateIndex C n T Λ :=
  Sum.elim (fun i ↦ .inr (.inl i)) (fun il ↦ .inr (.inr (.inr il)))

/-- 02.12: the ordinary activity-floor mask; signed learned coordinates and
D4 traces are unreflected. Trace invariance is proved from its own equation. -/
def mindFloor {C T Λ : Type*} {n : ℕ} : CoordinateIndex C n T Λ → Bool :=
  Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true)
    (Sum.elim (fun _ ↦ false) (fun _ ↦ false)))

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

omit [Fintype T] in
/-- 02.12, constant-amplitude first-stage coefficient estimate. For finite
coordinates, any coefficient data, state and input/mode arrays, the complete
activity drift magnitude is at most nu*(1+abs(x_i)). Only the target range
and declared positive activity constants are used; no learning bound is needed. -/
theorem assembledActivity_growth (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    |assembledDrift d u q s (.inr (.inl i))| ≤ d.activity.ν * (1 + |mindActivity s i|) := by
  have ht := assembledTarget_bounds d u q s i
  change |d.activity.ν * (_ - mindActivity s i)| ≤ _
  rw [abs_mul, abs_of_nonneg d.activity.ν_pos.le]
  apply mul_le_mul_of_nonneg_left _ d.activity.ν_pos.le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg ht.1]
  linarith [d.activity.g_pos]

omit [Fintype T] in
/-- 02.12, constant-amplitude first-stage coefficient estimate. For finite
coordinates, any coefficient data and input/mode/state, the complete activity
and trace block has growth at most (nu+2*norm(rate))*(1+norm(activity/trace
block)), independently of W and v. Traces carry no innovation or regulator
in the actual application; this coefficient estimate introduces neither. -/
theorem assembledBase_growth (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) :
    ‖fun j ↦ assembledDrift d u q s (mindBaseCoordinate j)‖ ≤
      (d.activity.ν + 2 * ‖d.rate‖) * (1 + ‖fun j ↦ s (mindBaseCoordinate j)‖) := by
  have hν := d.activity.ν_pos.le
  have hn := norm_nonneg (fun j ↦ s (mindBaseCoordinate j))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rcases j with i | ⟨i,l⟩
  · apply (assembledActivity_growth d u q s i).trans
    have hx : |mindActivity s i| ≤ ‖fun j ↦ s (mindBaseCoordinate j)‖ :=
      norm_le_pi_norm (fun j ↦ s (mindBaseCoordinate j)) (.inl i)
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hx) hν
    have h2 : 0 ≤ 2 * ‖d.rate‖ * (1 + ‖fun j ↦ s (mindBaseCoordinate j)‖) := by positivity
    nlinarith
  · change |d.rate l * (mindActivity s i - mindTrace s i l)| ≤ _
    rw [abs_mul]
    have hx : |mindActivity s i| ≤ ‖fun j ↦ s (mindBaseCoordinate j)‖ :=
      norm_le_pi_norm (fun j ↦ s (mindBaseCoordinate j)) (.inl i)
    have hr : |mindTrace s i l| ≤ ‖fun j ↦ s (mindBaseCoordinate j)‖ :=
      norm_le_pi_norm (fun j ↦ s (mindBaseCoordinate j)) (.inr (i,l))
    have h := mul_le_mul (norm_le_pi_norm d.rate l)
      ((abs_sub _ _).trans (add_le_add hx hr)) (abs_nonneg _) (norm_nonneg d.rate)
    rw [Real.norm_eq_abs] at h
    have h2 : 0 ≤ d.activity.ν * (1 + ‖fun j ↦ s (mindBaseCoordinate j)‖) := by positivity
    nlinarith [norm_nonneg d.rate]

/-- 02.12, constant-amplitude local coefficient bound. A continuous map
between normed additive groups is bounded on every closed ball in a proper
argument space. The returned bound is nonnegative; no bound on a path is
assumed. Finite real trace spaces satisfy the proper-space hypothesis. -/
theorem continuous_primitive_ball_bound {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (R : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ P := by
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max P 0, le_max_right _ _, fun z hz ↦ ?_⟩
  exact (hP z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).trans
    (le_max_left _ _)

/-- 02.12, constant-amplitude coordinate bound. For any finite full state,
the complete value vector of one content, over every element and horizon, has
maximum norm no larger than the full state's norm. No value is omitted. -/
theorem mindValue_norm (s : MindState C n T Λ) (i : C) : ‖mindValue s i‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro b
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro a
  exact norm_le_pi_norm s (.inr (.inr (.inl (i,b,a))))

/-- 02.12, constant-amplitude second-stage growth derived from primitive
C1 data. For finite indices, MindCoefficientRegularity, U,A>=0, bounded input
norm<=U, mode norm<=1, and activity/trace block norm<=A, a constant L>=0
independent of W and v bounds the full drift by L*(1+norm(state)). Presence
and its derivative are bounded by compactness; the actual residual, bounded
gain, both II writers and III response are then estimated. No bound on the
learned state, assembled drift or solution is supplied as a hypothesis. -/
theorem assembled_bounded_base_growth (d : MindDriftData C n T Λ)
    (hd : MindCoefficientRegularity d) {U A : ℝ} (hU : 0 ≤ U) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u q : C → ℝ, ∀ s : MindState C n T Λ,
      ‖u‖ ≤ U → ‖q‖ ≤ 1 → ‖fun j ↦ s (mindBaseCoordinate j)‖ ≤ A →
      ‖assembledDrift d u q s‖ ≤ L * (1 + ‖s‖) := by
  obtain ⟨P,hP,hp⟩ := continuous_primitive_ball_bound hd.presence.continuous A
  obtain ⟨D,hD,hdc⟩ := continuous_primitive_ball_bound hd.derivative.continuous A
  obtain ⟨G,hG,hdrive⟩ := hd.drive_growth
  obtain ⟨V,hV,hreward⟩ := hd.reward_growth
  obtain ⟨K,hK,hresponse⟩ := hd.response_growth
  obtain ⟨M,hM,hgain⟩ := hd.gain_bound
  let Q := Fintype.card Λ * D * ‖d.rate‖ * (A + A)
  let F := G * (2 + U)
  let V₀ := V * (1 + U)
  let T₀ := ‖fun a ↦ (d.τ a)⁻¹‖
  let K₀ := d.activity.ν + 2 * ‖d.rate‖
  let KW := M * (P * (F + Fintype.card C * A) + A * (P + 1))
  let KV := P * ‖d.η‖ * K * (1 + V₀ + Fintype.card C * (Q + P * T₀))
  have hν := d.activity.ν_pos.le
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hKW : 0 ≤ KW := by dsimp [KW]; positivity
  have hKV : 0 ≤ KV := by dsimp [KV,T₀]; positivity
  refine ⟨K₀ + KW + KV, by positivity, ?_⟩
  intro u q s hu hq hs
  have hx (i : C) : |mindActivity s i| ≤ A :=
    (norm_le_pi_norm (fun j ↦ s (mindBaseCoordinate j)) (.inl i)).trans hs
  have hr (i : C) (l : Λ) : |mindTrace s i l| ≤ A :=
    (norm_le_pi_norm (fun j ↦ s (mindBaseCoordinate j)) (.inr (i,l))).trans hs
  have hrn (i : C) : ‖mindTrace s i‖ ≤ A :=
    (pi_norm_le_iff_of_nonneg hA).mpr (hr i)
  have hp' (i : C) : |d.presence (mindTrace s i)| ≤ P := hp _ (hrn i)
  have hc (i : C) : |assembledPresenceRate d s i| ≤ Q :=
    assembledPresenceRate_bound d s i hD (norm_nonneg d.rate) (hx i) (hr i)
      (fun l ↦ (norm_le_pi_norm _ l).trans (hdc _ (hrn i)))
      (fun l ↦ norm_le_pi_norm d.rate l)
  have hrew (b : Fin n) : |d.reward u b| ≤ V₀ :=
    (norm_le_pi_norm _ b).trans ((hreward u).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hu) hV))
  have hd' (i : C) : |d.drive (u i) (q i) (mindValue s i)| ≤ F * (1 + ‖s‖) := by
    have hui := (norm_le_pi_norm u i).trans hu
    have hqi := (norm_le_pi_norm q i).trans hq
    have hv := mindValue_norm s i
    have hg : 1 + |u i| + |q i| + ‖mindValue s i‖ ≤ (2 + U) * (1 + ‖s‖) := by
      simp only [Real.norm_eq_abs] at hui hqi
      nlinarith [mul_nonneg hU (norm_nonneg s), norm_nonneg s]
    apply (hdrive (u i) (q i) (mindValue s i)).trans
    exact (mul_le_mul_of_nonneg_left hg hG).trans_eq (by dsimp [F]; ring)
  have hbaseNorm : ‖fun j ↦ s (mindBaseCoordinate j)‖ ≤ ‖s‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr (fun j ↦ norm_le_pi_norm s _)
  have hbase : ‖fun j ↦ assembledDrift d u q s (mindBaseCoordinate j)‖ ≤ K₀ * (1 + ‖s‖) :=
    (assembledBase_growth d u q s).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hbaseNorm) hK₀)
  have hbase' (j : C ⊕ (C × Λ)) :
      |assembledDrift d u q s (mindBaseCoordinate j)| ≤ (K₀ + KW + KV) * (1 + ‖s‖) :=
    ((norm_le_pi_norm _ j).trans hbase).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rcases j with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · exact (assembledRelation_growth d u q s i j hA hP hF
      hd.beta_nonnegative hd.beta_le_one hx (hp' j) (hd' i) (hgain _)).trans
      (mul_le_mul_of_nonneg_right (show KW ≤ K₀ + KW + KV by linarith) (by positivity))
  · exact hbase' (.inl i)
  · exact (assembledValue_growth d u q s i a b hV₀ hP hQ (norm_nonneg _)
      (norm_nonneg _) hK hrew hp' hc (norm_le_pi_norm (fun a ↦ (d.τ a)⁻¹) a)
      (norm_le_pi_norm d.η b)
      (fun z ↦ (norm_le_pi_norm _ b).trans (hresponse z))).trans
      (mul_le_mul_of_nonneg_right (show KV ≤ K₀ + KW + KV by linarith) (by positivity))
  · exact hbase' (.inr (i,l))

end
end MindFormal
