import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

def row (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ) (t : ℝ) : ℝ :=
  ∑ j, b j * mindRelation (state E.observed a ω t) i j
def projectedNoise (k : ℕ) (a : A) (ω : Ω) (i : Fin (N a))
    (b : Fin (N a) → ℝ) (t : ℝ) : ℝ := ∑ j, b j * innovation E k a (.inl (i,j)) ω t
def projectedPush (a : A) (ω : Ω) (i : Fin (N a))
    (b : Fin (N a) → ℝ) (t : ℝ) : ℝ :=
  ∑ j, b j * E.observed.push a t.toNNReal ω (.inl (i,j))
def loss (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := state E.observed a ω t
  rowGain d (E.observed.input t.toNNReal ω a) s * (d.β * mindActivity s i)
def forcing (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := state E.observed a ω t
  let u := E.observed.input t.toNNReal ω a
  let q := E.observed.rawMode t.toNNReal ω a
  rowGain d u s * ((1 - d.β) *
    (d.drive (u i) (q i) (mindValue s i) - ∑ j, mindRelation s i j * mindActivity s j) +
      d.β * mindActivity s i) * (∑ j, b j * d.presence (mindTrace s j))

theorem state_continuous (a : A) (ω : Ω) : Continuous (state E.observed a ω) :=
  (E.observed.continuous a ω).comp continuous_real_toNNReal

theorem row_continuous (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ) :
    Continuous (row E a ω i b) := by
  unfold row mindRelation
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply _).comp (state_continuous E a ω))

theorem push_continuous (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ) :
    Continuous (projectedPush E a ω i b) := by
  unfold projectedPush
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    (((continuous_apply _).comp (E.observed.push_continuous a ω)).comp
      continuous_real_toNNReal)

theorem projection_drift (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ)
    (t : ℝ) : (∑ j, b j * writer E a ω t.toNNReal (.inl (i,j))) =
      forcing E a ω i b t - loss E a ω i t * row E a ω i b t := by
  rw [writer, projected_writer_drift]
  simp only [forcing, loss, row, state]
  ring

theorem loss_integrable (a : A) (ω : Ω)
    (hphysical : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (i : Fin (N a)) (H : ℝ≥0) : IntervalIntegrable (loss E a ω i) volume 0 H := by
  have hu : Measurable (fun s : ℝ ↦ E.observed.input s.toNNReal ω a) :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  exact gain_path_integrable (E.observed.member a).drift (E.admitted a).physical_regular
    H.coe_nonneg _ hu (fun s _ ↦ E.observed.input_nonnegative s.toNNReal ω a)
    _ (state_continuous E a ω) (fun s _ j ↦ (hphysical s.toNNReal).2 j)
    (fun s ↦ (E.observed.member a).β * mindActivity (state E.observed a ω s) i)
    (continuous_const.mul ((continuous_apply _).comp (state_continuous E a ω)))

/-- Fixed row projections of the complete original equations. Reflection
is retained separately from the original row-continuous innovation. -/
theorem projected_equation : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i b,
    IntervalIntegrable (loss E a ω i) volume 0 H ∧
    IntervalIntegrable (forcing E a ω i b) volume 0 H ∧
    ∀ t ∈ Icc (0 : ℝ) H, row E a ω i b t = row E a ω i b 0 +
      (∫ s in (0 : ℝ)..t, forcing E a ω i b s - loss E a ω i s * row E a ω i b s) +
      projectedNoise E k a ω i b t + projectedPush E a ω i b t := by
  filter_upwards [coordinate_dynamics E, E.observed.physical] with ω he hp k a H hH i b
  have hl := loss_integrable E a ω (hp a) i H
  have hd (j : Fin (N a)) := (he k a H hH (.inl (i,j))).1.const_mul (b j)
  have hf : IntervalIntegrable (forcing E a ω i b) volume 0 H := by
    convert (IntervalIntegrable.sum Finset.univ fun j _ ↦ hd j).add
      (hl.mul_continuousOn (row_continuous E a ω i b).continuousOn) using 1
    funext s
    simp only [Finset.sum_apply, projection_drift]
    ring
  refine ⟨hl, hf, ?_⟩
  intro t ht
  simp_rw [← projection_drift]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hd j).mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl ht.2))]
  simp only [row, projectedNoise, projectedPush, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hh := (he k a H hH (.inl (i,j))).2 t.toNNReal htH
  rw [Real.coe_toNNReal _ ht.1] at hh
  simp only [state, mindRelation, Real.toNNReal_zero]
  change b j * E.observed.path a t.toNNReal ω (.inl (i,j)) = _
  rw [hh]
  ring

def forcingDose (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (N a) → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, doseKernel (loss E a ω i) t s * forcing E a ω i b s
def byParts (a : A) (ω : Ω) (i : Fin (N a)) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t - ∫ s in (0 : ℝ)..t, doseKernel (loss E a ω i) t s * loss E a ω i s * ξ s

theorem projection_history : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i b,
    row E a ω i b H = doseRetention (loss E a ω i) H * row E a ω i b 0 +
      forcingDose E a ω i b H + byParts E a ω i (projectedNoise E k a ω i b) H +
      byParts E a ω i (projectedPush E a ω i b) H := by
  filter_upwards [projected_equation E, innovation_continuous E] with ω he hn k a H hH i b
  have hnc : Continuous (projectedNoise E k a ω i b) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hn k a (.inl (i,j)))
  have hpc := push_continuous E a ω i b
  obtain ⟨hl, hf, heq⟩ := he k a H hH i b
  have hh := linear_variation_kernel H.coe_nonneg (row E a ω i b)
    (fun t ↦ projectedNoise E k a ω i b t + projectedPush E a ω i b t)
    (loss E a ω i) (forcing E a ω i b) hl hf (row_continuous E a ω i b) (hnc.add hpc)
    (fun t ht ↦ by rw [heq t ht]; ring)
  have hni := (doseKernel_loss_integrable hl).mul_continuousOn hnc.continuousOn
  have hpi := (doseKernel_loss_integrable hl).mul_continuousOn hpc.continuousOn
  simp only [mul_add] at hh
  rw [intervalIntegral.integral_add hni hpi] at hh
  unfold forcingDose byParts
  linarith only [hh]

end
end MindFormal.GivenCompleteHistory
