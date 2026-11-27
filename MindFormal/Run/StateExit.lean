import MindFormal.Run.StateBridge
import MindFormal.Tools.StagedNonexplosion
set_option linter.style.header false

/-!
02.12: the bridge's state rarely reaches its truncation radius. The mind's coefficients meet the
two stages of `staged_nonexplosion` with constants that do not depend on the radius: the activity
and trace block's drift grows at most linearly in that block (`assembledBase_growth`), its
amplitude is bounded when the activity rows are (C1) and the trace rows are zero (D12), and once
the block is bounded the whole drift and amplitude grow at most linearly
(`assembled_bounded_base_growth`, C1); the reflection at the declared ranges bounds each coordinate
by four times its running maximum (`Boundary.coordBound`). So, at a fixed clamp of the world input,
the chance that the state truncated at radius `R + 1` reaches `R` by the horizon tends to zero as
`R` grows.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- The same mind with its coefficients truncated at another radius. -/
def withRadius (r : ℝ≥0) (hr : 0 < r) : StateMindData Ω N n T Λ J :=
  { M with radius := r, radius_pos := hr }

omit [Fintype T] [Fintype Λ] in
theorem abs_clampBox_le {I : Type*} (R : ℝ≥0) (x : I → ℝ) (i : I) :
    |clampBox R x i| ≤ |x i| := by
  unfold clampBox
  rw [abs_le]
  have hR := R.coe_nonneg
  constructor
  · refine le_max_of_le_right (le_min ?_ ?_)
    · linarith [abs_nonneg (x i)]
    · linarith [neg_abs_le (x i)]
  · refine max_le ?_ ((min_le_right _ _).trans (le_abs_self _))
    linarith [abs_nonneg (x i)]

omit [Fintype T] in
theorem norm_baseOf_clampBox (R : ℝ≥0) (x : MindState (Fin N) n T Λ) :
    ‖baseOf mindBaseCoordinate (clampBox R x)‖ ≤ ‖baseOf mindBaseCoordinate x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_clampBox_le R x _).trans (abs_baseOf_le _ x j)

/-- The base block's growth constant: the activity rate and twice the trace rates. -/
def baseConst : ℝ≥0 := ⟨M.data.activity.ν + 2 * ‖M.data.rate‖, by
  have := M.data.activity.ν_pos.le
  positivity⟩

/-- **Stage one for every stage's coefficients**: the base block's drift grows at most linearly in
the base block, with a constant independent of the radius. -/
theorem stage_drift_base (k : ℕ) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) :
    ‖baseOf mindBaseCoordinate ((M.stage k).coeff.drift z x)‖
      ≤ M.baseConst * (1 + ‖baseOf mindBaseCoordinate x‖) := by
  classical
  have hpiece : ∀ {θ : Ω → WithTop ℝ≥0} (h : Ω → ClockHistories N),
      ‖baseOf mindBaseCoordinate (M.driftMap (M.pieceArgs θ h z x))‖
        ≤ M.baseConst * (1 + ‖baseOf mindBaseCoordinate x‖) := by
    intro θ h
    refine (assembledBase_growth (extendMindData M.data) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right (norm_baseOf_clampBox M.radius x) 1)
      M.baseConst.coe_nonneg
  induction k with
  | zero => exact hpiece _
  | succ k ih =>
    change ‖baseOf mindBaseCoordinate (if z ∈ ItoFiltration.stopSet (M.stage k).nextTime
      then (M.stage k).coeff.drift z x
      else M.driftMap (M.pieceArgs (M.stage k).nextTime (M.stage k).nextHist z x))‖ ≤ _
    split_ifs
    · exact ih
    · exact hpiece _

/-- The base block's amplitude is bounded when the activity rows are. -/
theorem stage_amp_base {G : ℝ≥0} (hG : ∀ a i k, |M.amp a (.inr (.inl i)) k| ≤ G) (k : ℕ)
    (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) (j : Fin N ⊕ (Fin N × Λ)) (l : J) :
    |(M.stage k).coeff.amp z x (mindBaseCoordinate j) l| ≤ G := by
  classical
  have hpiece : ∀ a, |M.amp a (mindBaseCoordinate j) l| ≤ G := by
    intro a
    rcases j with i | ⟨i, m⟩
    · exact hG a i l
    · change |M.amp a (.inr (.inr (.inr (i, m)))) l| ≤ G
      rw [congrFun (M.amp_trace a i m) l]
      simp
  induction k with
  | zero => exact hpiece _
  | succ k ih =>
    change |(if z ∈ ItoFiltration.stopSet (M.stage k).nextTime
      then (M.stage k).coeff.amp z x
      else M.amp (M.pieceArgs (M.stage k).nextTime (M.stage k).nextHist z x))
        (mindBaseCoordinate j) l| ≤ G
    split_ifs
    · exact ih
    · exact hpiece _

/-- **Stage two for every stage's coefficients**: once the base block is bounded by `A`, the
whole drift and amplitude grow at most linearly, with a constant depending on `A`, the input clamp
and the amplitude's growth constant, and not on the radius. -/
theorem stage_growth {Ka : ℝ≥0} (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) (A : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ (M' : StateMindData Ω N n T Λ J), M'.data = M.data → M'.amp = M.amp →
      M'.inputBound = M.inputBound → ∀ k z x, ‖baseOf mindBaseCoordinate x‖ ≤ A →
        ‖(M'.stage k).coeff.drift z x‖ ≤ L * (1 + ‖x‖) ∧
          ‖(M'.stage k).coeff.amp z x‖ ≤ L * (1 + ‖x‖) := by
  classical
  obtain ⟨Ld, hLd, hd⟩ := assembled_bounded_base_growth (extendMindData M.data)
    (extendMindData_regular M.data M.regular) M.inputBound.coe_nonneg A.coe_nonneg
  refine ⟨max ⟨Ld, hLd⟩ (Ka * (2 + M.inputBound)), fun M' hd' ha' hU' k z x hx ↦ ?_⟩
  have hpiece : ∀ {θ : Ω → WithTop ℝ≥0} (h : Ω → ClockHistories N),
      ‖M'.driftMap (M'.pieceArgs θ h z x)‖ ≤ (max ⟨Ld, hLd⟩ (Ka * (2 + M.inputBound)) : ℝ≥0)
        * (1 + ‖x‖) ∧ ‖M'.amp (M'.pieceArgs θ h z x)‖
          ≤ (max ⟨Ld, hLd⟩ (Ka * (2 + M.inputBound)) : ℝ≥0) * (1 + ‖x‖) := by
    intro θ h
    have hu : ‖(M'.pieceArgs θ h z x).1‖ ≤ M.inputBound := by
      rw [← hU']
      exact mem_closedBall_zero_iff.mp (clampBox_mem _ _)
    have hq : ‖(M'.pieceArgs θ h z x).2.1‖ ≤ 1 := by
      have := mem_closedBall_zero_iff.mp (clampBox_mem 1
        (predVersion (piecePulse (M'.pause true) θ h) z))
      exact_mod_cast this
    have hxc : ‖(M'.pieceArgs θ h z x).2.2‖ ≤ ‖x‖ := norm_clampBox_le _ x
    have hxb : ‖baseOf mindBaseCoordinate (clampBox M'.radius x)‖ ≤ A :=
      (norm_baseOf_clampBox M'.radius x).trans hx
    constructor
    · change ‖assembledDrift (extendMindData M'.data) _ _ (clampBox M'.radius x)‖ ≤ _
      rw [hd']
      refine (hd _ _ _ hu hq hxb).trans ((mul_le_mul_of_nonneg_left (add_le_add_right hxc 1)
        hLd).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      exact_mod_cast le_max_left (⟨Ld, hLd⟩ : ℝ≥0) _
    · rw [ha']
      refine (hKa _).trans ?_
      have hn : ‖M'.pieceArgs θ h z x‖ ≤ M.inputBound + 1 + ‖x‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        have := M.inputBound.coe_nonneg
        refine max_le (by linarith [norm_nonneg x]) (max_le (by linarith [norm_nonneg x])
          (by linarith))
      have hU := M.inputBound.coe_nonneg
      have hx0 := norm_nonneg x
      have hK := Ka.coe_nonneg
      calc (Ka : ℝ) * (1 + ‖M'.pieceArgs θ h z x‖) ≤ Ka * (2 + M.inputBound + ‖x‖) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ ≤ Ka * (2 + M.inputBound) * (1 + ‖x‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith) hK
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by positivity)
  induction k with
  | zero => exact hpiece _
  | succ k ih =>
    constructor
    · change ‖(if z ∈ ItoFiltration.stopSet (M'.stage k).nextTime
        then (M'.stage k).coeff.drift z x
        else M'.driftMap (M'.pieceArgs (M'.stage k).nextTime (M'.stage k).nextHist z x))‖ ≤ _
      split_ifs
      · exact ih.1
      · exact (hpiece _).1
    · change ‖(if z ∈ ItoFiltration.stopSet (M'.stage k).nextTime
        then (M'.stage k).coeff.amp z x
        else M'.amp (M'.pieceArgs (M'.stage k).nextTime (M'.stage k).nextHist z x))‖ ≤ _
      split_ifs
      · exact ih.2
      · exact (hpiece _).2

/-- The same mind truncated at radius `R + 1`. -/
def radiusData (R : ℕ) : StateMindData Ω N n T Λ J :=
  M.withRadius ((R : ℝ≥0) + 1) (by positivity)

/-- **02.12: the truncated state rarely reaches the radius.** With the activity rows of the
amplitude bounded and the amplitude of linear growth (C1), at a fixed clamp of the world input and
at the declared ranges, the chance that the bridge's state truncated at radius `R + 1` reaches `R`
by the horizon tends to zero as `R` grows. -/
theorem exit_tendsto_zero {G Ka : ℝ≥0} (hG : ∀ a i k, |M.amp a (.inr (.inl i)) k| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) :
    Tendsto (fun R : ℕ ↦ M.μ {ω | exitTime (M.radiusData R).finalStage.state R ω ≤ M.horizon})
      atTop (𝓝 0) := by
  have h1 : ∀ (R : ℕ) z x, ‖baseOf mindBaseCoordinate
      ((M.radiusData R).finalStage.coeff.drift z x)‖
        ≤ M.baseConst * (1 + ‖baseOf mindBaseCoordinate x‖) := fun R z x ↦
    (M.radiusData R).stage_drift_base _ z x
  have h2 : ∀ (R : ℕ) z x j l, |(M.radiusData R).finalStage.coeff.amp z x
      (mindBaseCoordinate j) l| ≤ G := fun R z x j l ↦
    (M.radiusData R).stage_amp_base hG _ z x j l
  have h3 : ∀ A : ℝ≥0, ∃ L : ℝ≥0, ∀ (R : ℕ) z x, ‖baseOf mindBaseCoordinate x‖ ≤ A →
      ‖(M.radiusData R).finalStage.coeff.drift z x‖ ≤ L * (1 + ‖x‖) ∧
        ‖(M.radiusData R).finalStage.coeff.amp z x‖ ≤ L * (1 + ‖x‖) := fun A ↦ by
    obtain ⟨L, hL⟩ := M.stage_growth hKa A
    exact ⟨L, fun R z x hx ↦ hL (M.radiusData R) rfl rfl rfl _ z x hx⟩
  exact ItoFiltration.staged_nonexplosion
    (fun R ↦ (M.radiusData R).noiseOf (M.radiusData R).finalStage.coeff) (by norm_num)
    M.ranges.coordBound (x₀ := fun ω ↦ (M.start ω).val) (T := M.horizon) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) mindBaseCoordinate M.baseConst G h1 h2 h3

end StateMindData

end
end MindFormal
