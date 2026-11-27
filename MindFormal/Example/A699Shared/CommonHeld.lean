import MindFormal.Example.A699Shared.CommonValueDrift
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- The common held target is evaluated from the actual full entering pool. -/
def heldTarget (P : Parameters) : ℝ :=
  normalizedTarget P.activity.σ P.activity.g
    (assembledInputs (canonicalPresenceData (mind P).drift)
      (fun _ ↦ P.input 0) 0 (startValue P)) 0

theorem held_target_formula (P : Parameters) (hr : P.r₀ = 0) (i : Fin 2) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift)
        (fun _ ↦ P.input 0) 0 (startValue P)) i =
      max (P.input 0 / (P.activity.σ + 2 * P.input 0) - P.activity.g) 0 := by
  have hu : assembledInputs (canonicalPresenceData (mind P).drift)
      (fun _ ↦ P.input 0) 0 (startValue P) = fun _ ↦ P.input 0 := by
    funext j
    change max (P.input 0 + P.γD * 0 + P.γR * P.r₀ + ∑ _ : Fin 2, P.W₀ * 0) 0 = _
    simp only [hr, mul_zero, add_zero, Finset.sum_const_zero,
      max_eq_left (P.input_nonnegative 0 le_rfl)]
  rw [hu]
  unfold normalizedTarget pool
  simp only [Fin.sum_univ_two]
  congr 3
  ring

theorem shifted_held_target (P : Parameters) (γ : ℝ≥0) (δ : ℝ) (i : Fin 2) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (valueMind P γ).drift)
        (fun _ ↦ P.input 0) 0 (valueStart P δ).val) i =
      normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (mind P).drift)
          (fun _ ↦ P.input 0) 0 (startValue P)) i := by
  change normalizedTarget _ _
    (assembledInputs (canonicalPresenceData (mind P).drift) _ _
      (startValue P + valueOffset δ)) i = _
  rw [shifted_inputs]

/-- In the symmetric reference both labels have the same positive finite
first hit and zero arrival gap. This target is its evaluated entering target. -/
theorem held_positive_hit (P : Parameters) (hT : P.level < heldTarget P) :
    0 < passageTime P.activity.ν (heldTarget P) 0 P.level ∧
      ∀ t : ℝ, P.level ≤ referenceActivity P.activity.ν (heldTarget P) 0 t ↔
        passageTime P.activity.ν (heldTarget P) 0 P.level ≤ t :=
  ⟨passageTime_pos P.activity.ν_pos P.level_pos hT,
    fun _ ↦ qualification_iff P.activity.ν_pos P.level_pos hT⟩

def heldNeed (P : Parameters) (γ : ℝ≥0) (δ : ℝ) (i : Fin 2) : ℝ :=
  P.level - γ * Real.tanh (P.v₀ + if i = 0 then δ else -δ)

def heldTime (P : Parameters) (γ : ℝ≥0) (δ : ℝ) (i : Fin 2) : ℝ :=
  passageTime P.activity.ν (heldTarget P) 0 (heldNeed P γ δ i)

theorem held_need_bounds (P : Parameters) (γ : ℝ≥0) (δ : ℝ) (i : Fin 2)
    (hbar : (γ : ℝ) < P.level) (hT : P.level + γ < heldTarget P) :
    0 < heldNeed P γ δ i ∧ heldNeed P γ δ i < heldTarget P := by
  have h := abs_lt.mp (Real.abs_tanh_lt_one (P.v₀ + if i = 0 then δ else -δ))
  dsimp only [heldNeed]
  constructor <;> nlinarith [γ.coe_nonneg]

/-- The reference qualification uses the actual entering value and the
evaluated full-pool target. The closed first-hit inequality therefore
identifies `heldTime`, including its endpoint, with the held output test. -/
theorem held_score_qualification (P : Parameters) (γ : ℝ≥0) (δ : ℝ) (i : Fin 2)
    (hbar : (γ : ℝ) < P.level) (hT : P.level + γ < heldTarget P) (t : ℝ) :
    (P.level ≤ referenceActivity P.activity.ν (heldTarget P) 0 t +
      γ * Real.tanh (mindValue (valueStart P δ).val i 0 ())) ↔
      heldTime P γ δ i ≤ t := by
  have hn := held_need_bounds P γ δ i hbar hT
  rw [heldTime, ← qualification_iff P.activity.ν_pos hn.1 hn.2]
  change (P.level ≤ referenceActivity P.activity.ν (heldTarget P) 0 t +
    γ * Real.tanh (P.v₀ + if i = 0 then δ else -δ)) ↔
    P.level - γ * Real.tanh (P.v₀ + if i = 0 then δ else -δ) ≤ _
  constructor <;> intro h <;> linarith

/-- Strict held first-arrival order for every positive value offset, while
all noise loadings and all other primitive coefficients are fixed. -/
theorem held_strict_gap (P : Parameters) {γ : ℝ≥0} (hγ : 0 < γ)
    (hbar : (γ : ℝ) < P.level) (hT : P.level + γ < heldTarget P)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < heldTime P γ δ 0 ∧ 0 < heldTime P γ δ 1 - heldTime P γ δ 0 := by
  have h0 := held_need_bounds P γ δ 0 hbar hT
  have h1 := held_need_bounds P γ δ 1 hbar hT
  have hn : heldNeed P γ δ 0 < heldNeed P γ δ 1 := by
    have ht := Saturation.tanh_strictMono (show P.v₀ + -δ < P.v₀ + δ by linarith)
    have hm := mul_lt_mul_of_pos_left ht (show (0 : ℝ) < γ from hγ)
    simpa [heldNeed] using sub_lt_sub_left hm P.level
  refine ⟨passageTime_pos P.activity.ν_pos h0.1 h0.2, sub_pos.mpr ?_⟩
  apply (referenceActivity_strictMono P.activity.ν_pos (h0.1.trans h0.2)).lt_iff_lt.mp
  exact (referenceActivity_at_passage P.activity.ν_pos h0.1 h0.2).trans_lt
    (hn.trans_eq (referenceActivity_at_passage P.activity.ν_pos h1.1 h1.2).symm)

/-- The strictly positive reference arrival gap tends to zero as the value
offset tends to zero. In particular this is a fixed-positive-noise family,
not a simultaneous small-noise limit. -/
theorem held_gap_tendsto_zero (P : Parameters) (γ : ℝ≥0)
    (hbar : (γ : ℝ) < P.level) (hT : P.level + γ < heldTarget P) :
    Tendsto (fun δ : ℝ ↦ heldTime P γ δ 1 - heldTime P γ δ 0) (𝓝 0) (𝓝 0) := by
  have hn (i : Fin 2) : Continuous (fun δ : ℝ ↦ heldNeed P γ δ i) := by
    unfold heldNeed
    split_ifs
    · exact continuous_const.sub (continuous_const.mul
        (Saturation.tanh_lipschitz.continuous.comp (continuous_const.add continuous_id)))
    · exact continuous_const.sub (continuous_const.mul
        (Saturation.tanh_lipschitz.continuous.comp (continuous_const.add continuous_id.neg)))
  have ht (i : Fin 2) : Continuous (fun δ : ℝ ↦ heldTime P γ δ i) := by
    unfold heldTime passageTime
    have hden (δ : ℝ) : heldTarget P - heldNeed P γ δ i ≠ 0 :=
      ne_of_gt (sub_pos.mpr (held_need_bounds P γ δ i hbar hT).2)
    have harg (δ : ℝ) : (heldTarget P - 0) / (heldTarget P - heldNeed P γ δ i) ≠ 0 :=
      div_ne_zero (ne_of_gt (by linarith [P.level_pos, γ.coe_nonneg])) (hden δ)
    exact ((continuous_const.div (continuous_const.sub (hn i)) hden).log harg).div_const _
  have hlim := ((ht 1).sub (ht 0)).continuousAt (x := 0)
  convert hlim.tendsto using 1
  congr 1
  simp [heldTime, heldNeed]

end
end MindFormal.A699Shared.CommonNoise
