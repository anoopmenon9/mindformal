import MindFormal.Equations.PhysicalCoefficientRegularity
import MindFormal.Tools.RV1Completion.Design
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false

/-! Value-only steering uses the actual full-pool III drift. Positive
definiteness of the value covariance gives a right inverse even when the
driver family is rectangular. Clamps below localize the control; they do
not change the native equation or impose a cap on its learned state. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set Matrix
open scoped Matrix BigOperators NNReal

variable {C V Λ J : Type*} {n : ℕ}
  [Fintype C] [Fintype V] [Fintype Λ] [Fintype J]
attribute [local instance] Classical.propDecidable

abbrev ValueIndex (C : Type*) (n : ℕ) (V : Type*) := C × Fin n × V

def valueDrift (d : MindDriftData C n V Λ) (u q : C → ℝ)
    (s : MindState C n V Λ) : ValueIndex C n V → ℝ :=
  fun i ↦ assembledDrift d u q s (.inr (.inr (.inl i)))

omit [Fintype V] in
/-- Every value component retains the actual III residual, including D4
presence rates and the complete signed value bank. -/
theorem valueDrift_III (d : MindDriftData C n V Λ) (u q : C → ℝ)
    (s : MindState C n V Λ) (i : C) (b : Fin n) (a : V) :
    valueDrift d u q s (i, b, a) = d.presence (mindTrace s i) * d.η b *
      d.response (assembledResidual d u s a) b := rfl

/-- Full-rank *value* covariance suffices. Activity and relation loadings
need neither a rank condition nor an inverse. -/
theorem value_loading_rank (σv : Matrix (ValueIndex C n V) J ℝ)
    (hσv : (σv * σv.transpose).PosDef) : σv.rank = Fintype.card (ValueIndex C n V) := by
  classical
  rw [← Matrix.rank_self_mul_transpose]
  exact Matrix.rank_of_isUnit _ hσv.isUnit

def valueControl (d : MindDriftData C n V Λ) (σv : Matrix (ValueIndex C n V) J ℝ)
    (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ) (s : MindState C n V Λ) : J → ℝ :=
  RV1Completion.rightInverse σv *ᵥ (velocity - valueDrift d u q s)

/-- Adding this value-driver drift changes III to the requested velocity.
No successful output event or value-independent input is assumed. -/
theorem valueControl_cancels (d : MindDriftData C n V Λ)
    (σv : Matrix (ValueIndex C n V) J ℝ) (hσv : (σv * σv.transpose).PosDef)
    (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ) (s : MindState C n V Λ) :
    valueDrift d u q s + σv *ᵥ valueControl d σv velocity u q s = velocity := by
  classical
  rw [valueControl, Matrix.mulVec_mulVec,
    RV1Completion.right_inverse σv (value_loading_rank σv hσv), Matrix.one_mulVec]
  abel

abbrev SteeringArguments (C : Type*) (n : ℕ) (V Λ : Type*) :=
  (ValueIndex C n V → ℝ) × MindArguments C n V Λ

theorem valueControl_continuous (d : MindDriftData C n V Λ)
    (hd : PhysicalCoefficientRegularity d) (σv : Matrix (ValueIndex C n V) J ℝ) :
    Continuous (fun z : SteeringArguments C n V Λ ↦
      valueControl (extendMindData d) σv z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hc : Continuous (fun z : SteeringArguments C n V Λ ↦
      assembledDrift (extendMindData d) z.2.1 z.2.2.1 z.2.2.2) :=
    (assembledDrift_localLipschitz (extendMindData d)
      (extendMindData_regular d hd)).continuous.comp continuous_snd
  apply continuous_pi
  intro j
  change Continuous fun z : SteeringArguments C n V Λ ↦
    ∑ i, RV1Completion.rightInverse σv j i *
      (z.1 i - assembledDrift (extendMindData d) z.2.1 z.2.2.1 z.2.2.2
        (.inr (.inr (.inl i))))
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  apply ((continuous_apply i).comp continuous_fst).sub
  exact (continuous_apply (Sum.inr (Sum.inr (Sum.inl i)) :
    CoordinateIndex C n V Λ)).comp hc

def boundedValueControl (d : MindDriftData C n V Λ)
    (σv : Matrix (ValueIndex C n V) J ℝ) (R : ℝ≥0)
    (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ) (s : MindState C n V Λ) : J → ℝ :=
  valueControl (extendMindData d) σv (clampBox R velocity) (clampBox R u)
    (clampBox R q) (clampBox R s)

theorem boundedValueControl_continuous (d : MindDriftData C n V Λ)
    (hd : PhysicalCoefficientRegularity d) (σv : Matrix (ValueIndex C n V) J ℝ)
    (R : ℝ≥0) :
    Continuous (fun z : SteeringArguments C n V Λ ↦
      boundedValueControl d σv R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  exact (valueControl_continuous d hd σv).comp
    (((clampBox_lipschitz R).continuous.comp continuous_fst).prodMk
      (((clampBox_lipschitz R).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (((clampBox_lipschitz R).continuous.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          ((clampBox_lipschitz R).continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))

/-- At every finite state/input/velocity level the localized control has
a deterministic bound suitable for the installed bounded Girsanov theorem. -/
theorem boundedValueControl_bound (d : MindDriftData C n V Λ)
    (hd : PhysicalCoefficientRegularity d) (σv : Matrix (ValueIndex C n V) J ℝ)
    (R : ℝ≥0) : ∃ U : ℝ≥0, ∀ velocity u q s,
      ‖boundedValueControl d σv R velocity u q s‖ ≤ U := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : SteeringArguments C n V Λ) (R : ℝ))
    |>.exists_bound_of_continuousOn (valueControl_continuous d hd σv).continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, fun velocity u q s ↦ ?_⟩
  apply (hM (clampBox R velocity, clampBox R u, clampBox R q, clampBox R s) ?_).trans
    (le_max_left M 0)
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨mem_closedBall_zero_iff.mp (clampBox_mem R velocity),
    mem_closedBall_zero_iff.mp (clampBox_mem R u),
    mem_closedBall_zero_iff.mp (clampBox_mem R q),
    mem_closedBall_zero_iff.mp (clampBox_mem R s)⟩

/-- Before localization exits, the controlled equation cancels the
ORIGINAL physical III drift. Relations and values may have either sign. -/
theorem boundedValueControl_cancels (d : MindDriftData C n V Λ)
    (σv : Matrix (ValueIndex C n V) J ℝ) (hσv : (σv * σv.transpose).PosDef)
    (R : ℝ≥0) (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ)
    (s : MindState C n V Λ)
    (hv : ‖velocity‖ ≤ R) (hu : ‖u‖ ≤ R) (hq : ‖q‖ ≤ R) (hs : ‖s‖ ≤ R)
    (hup : 0 ≤ u) (hqp : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hrp : ∀ i, 0 ≤ mindTrace s i) :
    valueDrift d u q s + σv *ᵥ boundedValueControl d σv R velocity u q s = velocity := by
  have he : valueDrift (extendMindData d) u q s = valueDrift d u q s :=
    congrArg (fun f ↦ fun i : ValueIndex C n V ↦ f (.inr (.inr (.inl i))))
      (extendMindData_drift_eq d u q s hup hqp hrp)
  rw [boundedValueControl,
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hv),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hu),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hq),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hs), ← he]
  exact valueControl_cancels (extendMindData d) σv hσv velocity u q s

end
end MindFormal.A897NativeProbability
