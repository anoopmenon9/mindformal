import MindFormal.Run.A699Shared.CalibratedTransfer
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

/-- The complete rectified pool charges every raw-input row, including
competitors, the sought row and all subthreshold contents. The target
range supplies the printed minimum with 1-g. -/
theorem rectified_target_error {C : Type*} [Fintype C] {σ g : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) (I Istar Δ : C → ℝ)
    (hI : ∀ j, |I j - Istar j| ≤ Δ j) (i : C) :
    |normalizedTarget σ g (fun j ↦ max (I j) 0) i -
      normalizedTarget σ g (fun j ↦ max (Istar j) 0) i| ≤
        min (1 - g) ((1 / σ) * ∑ j, Δ j) := by
  have hactual := normalizedTarget_bounds σ g (fun j ↦ max (I j) 0) i
    hσ hg hg1 (fun _ ↦ le_max_right _ _)
  have href := normalizedTarget_bounds σ g (fun j ↦ max (Istar j) 0) i
    hσ hg hg1 (fun _ ↦ le_max_right _ _)
  apply le_min
  · apply abs_le.2
    constructor <;> linarith [hactual.1, hactual.2, href.1, href.2]
  · apply (normalizedTarget_lipschitz hσ (fun j ↦ max (I j) 0)
      (fun j ↦ max (Istar j) 0) (fun _ ↦ le_max_right _ _)
      (fun _ ↦ le_max_right _ _) i).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun j _ ↦ (abs_max_sub_max_le_abs _ _ 0).trans (hI j)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def completeRawInput (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  let d := (E.observed.member a).drift
  let x := E.observed.path a t ω
  rawInput (fun j ↦ d.drive (E.observed.input t ω a j) (E.observed.rawMode t ω a j)
    (mindValue x j)) (fun j ↦ d.residue (mindTrace x j)) (mindRelation x) (mindActivity x) i

/-- RC7/8 transfer from the finite native raw-input enclosure. The complete
target discrepancy and its clipping bound are derived internally from all
rows. No frozen-pool, independent-noise or supplied awareness-probability
hypothesis is introduced. Sol supplies the printed writer/trace/input
enclosure and its single common failure bill; this adapter consumes it. -/
theorem native_calibrated_input_bracket (a : A) (i : Fin (N a)) {χ α : ℝ} (j₀ : J)
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) {H : ℝ≥0} (hH : 0 < H)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (Istar Δ : Fin (N a) → ℝ) (hΔ : ∀ j, 0 ≤ Δ j)
    {x₀ δ₀ b εenv : ℝ} (hx₀ : 0 ≤ x₀) (hδ₀ : 0 ≤ δ₀) (hb : 0 ≤ b)
    (hbpos : 0 < min (1 - (E.observed.member a).activity.g)
      ((1 / (E.observed.member a).activity.σ) * ∑ j, Δ j) → 0 < b)
    (G : Set Ω) (hEnv : μ.real Gᶜ ≤ εenv)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → |activity E.observed a 0 ω i - x₀| ≤ δ₀ ∧
      ∀ t ≤ H, ∀ j, |completeRawInput E a t ω j - Istar j| ≤ Δ j) :
    let d := (E.observed.member a).activity
    let T := normalizedTarget d.σ d.g (fun j ↦ max (Istar j) 0) i
    let δ := min (1 - d.g) ((1 / d.σ) * ∑ j, Δ j)
    let l := calibratedLength d.ν χ T α
    let z := calibratedTransform d.ν χ T (min x₀ α)
    let εY := calibratedDistanceAllowance d.ν χ α δ₀ δ H b
    let εtot := min 1 (εenv + calibratedFailureAllowance d.ν χ α δ H b)
    max 0 (reflectedPassage H (l + εY) z - εtot) ≤
      μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ∧
    μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ≤
      min 1 (reflectedPassage H (max (l - εY) 0) z + εtot) := by
  dsimp only
  have hδ : 0 ≤ min (1 - (E.observed.member a).activity.g)
      ((1 / (E.observed.member a).activity.σ) * ∑ j, Δ j) := by
    apply le_min (sub_nonneg.2 (E.observed.member a).activity.g_lt_one.le)
    exact mul_nonneg (by have := (E.observed.member a).activity.σ_pos; positivity)
      (Finset.sum_nonneg fun j _ ↦ hΔ j)
  apply native_calibrated_bracket E a i j₀ hα hχ hc hH hlo hup
    (le_max_right _ 0) hx₀ G hEnv hδ₀ hδ hb hbpos
  filter_upwards [hG] with ω hg hω
  refine ⟨(hg hω).1, ?_⟩
  intro t ht
  have he : support E.observed a t ω = fun j ↦ max (completeRawInput E a t ω j) 0 := by
    funext j
    exact hψ _
  unfold target
  rw [he]
  exact rectified_target_error (E.observed.member a).activity.σ_pos
    (E.observed.member a).activity.g_pos (E.observed.member a).activity.g_lt_one
    _ Istar Δ ((hg hω).2 t ht) i

end
end MindFormal.A699Shared
