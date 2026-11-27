import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

/-! Joint closed exits of continuous adapted controllers on an arbitrary
original filtration. Closed hitting uses compactness and continuity, so no
right-continuity completion of that filtration is needed. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {Ω : Type*}

def closedJointExit (C : Fin 4 → ℝ≥0 → Ω → ℝ) (R : ℝ≥0) : Ω → WithTop ℝ≥0 :=
  exitTime (fun t ω i ↦ C i t ω) R

theorem closedJointExit_pos (C : Fin 4 → ℝ≥0 → Ω → ℝ) (R : ℝ≥0) (ω : Ω)
    (hc : ∀ i, Continuous (fun t ↦ C i t ω)) (h0 : ∀ i, |C i 0 ω| < R) :
    0 < closedJointExit C R ω := by
  exact exitTime_pos (continuous_pi hc)
    ((pi_norm_lt_iff (lt_of_le_of_lt (abs_nonneg _) (h0 0))).mpr h0)

theorem closedJointExit_le_controller (C : Fin 4 → ℝ≥0 → Ω → ℝ)
    (R : ℝ≥0) (ω : Ω) (hc : ∀ i, Continuous (fun t ↦ C i t ω))
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ closedJointExit C R ω)
    (i : Fin 4) : |C i t ω| ≤ R :=
  (norm_le_pi_norm (fun i ↦ C i t ω) i).trans
    (norm_le_of_le_exitTime (continuous_pi hc) ht0 ht)

/-- Every finite horizon lies strictly before sufficiently large joint
closed exits on each continuous path. No controller moment is assumed. -/
theorem closedJointExit_exhausts (C : Fin 4 → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hc : ∀ i, Continuous (fun t ↦ C i t ω)) (H : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, (H : WithTop ℝ≥0) < closedJointExit C (k + 2) ω := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := H)).exists_bound_of_continuousOn
    (continuous_pi hc).continuousOn
  obtain ⟨K, hK⟩ := exists_nat_gt M
  apply eventually_atTop.mpr
  refine ⟨K, fun k hk ↦ ?_⟩
  by_contra h
  obtain ⟨s, hs, hreach⟩ :=
    (exitTime_le_iff (continuous_pi hc) H).mp (le_of_not_gt h)
  have hbound := hM s ⟨bot_le, hs⟩
  have hKK : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hreach' : (k : ℝ) + 2 ≤ ‖fun i ↦ C i s ω‖ := by exact_mod_cast hreach
  linarith

variable [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

theorem closedJointExit_stopping {C : Fin 4 → ℝ≥0 → Ω → ℝ}
    (ha : ∀ i, StronglyAdapted ℱ (C i))
    (hc : ∀ i ω, Continuous (fun t ↦ C i t ω)) (R : ℝ≥0) :
    IsStoppingTime ℱ (closedJointExit C R) := by
  apply isStoppingTime_exitTime
  · intro t
    have hm i := (ha i t).measurable
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr hm).stronglyMeasurable
  · intro ω
    exact continuous_pi fun i ↦ hc i ω

end
end MindFormal.OwnNoiseToolkit
