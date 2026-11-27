import MindFormal.Tools.A617Choice.TrainingTuningBounds
import MindFormal.Tools.A617Judgment.EpisodeTrainingScale

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Tuning
noncomputable section
open Matrix Set Filter A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

def dx (ε L σ D X K : ℝ) (t : ℝ) : ℝ :=
  ((σ + (d + 3 : ℝ) ^ 2 * K * X + 2 * t * D * (ε + L) + (d + 3 : ℝ) * ((ε + L) * t ^ 2 + t)) * t) /
    (ε - (d + 3 : ℝ) * K * X * t) + 2 * t

def fw (ε L D X K t : ℝ) : ℝ :=
  X * ((1 + t ^ 2 * D + t ^ 3) * (ε + L) + t ^ 2 + (1 - t) * X) +
    ((d + 3 : ℝ) * t * X ^ 2 + (1 - t) * X) * K

def lip (η X t : ℝ) : ℝ :=
  max ((d + 3 : ℝ) * t * X ^ 2 + (1 - t) * X + X) (2 * η * (d + 3 : ℝ) * 3 * X ^ 2)

def gap (ε L σ η D X K V t : ℝ) : ℝ :=
  max (((ε + L) + (1 - t) * (X + 1 / 2) + ((d + 3 : ℝ) * t * (X + 1 / 2) + (1 - t)) * K) *
      dx (d := d) ε L σ D X K t +
      t * X * (2 * t * D * (ε + L) + (ε + L) * t ^ 2 + t) + t * fw (d := d) ε L D X K t)
    (max (η * ((D + (d + 3 : ℝ) * 3 * (X + 1 / 2) * V) * dx (d := d) ε L σ D X K t + X * t))
      (2 * η * ((D + (d + 3 : ℝ) * 3 * (X + 1 / 2) * V) * dx (d := d) ε L σ D X K t + X * t)))

def allowance (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) (h : Block.Atom d) : ℝ :=
  2 * t ^ 4 * correctorBound ε η reward Q π (1 / 2) t h + t

def error (ε L σ η D X K V : ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) : ℝ :=
  let rates := fun b : Fin 2 ↦ if b = 0 then η else 2 * η
  let J := allowance ε rates reward Q π t
  (gap (d := d) ε L σ η D X K V t + Block.forcePrefix J +
    rowBound (Block.coefficientPrefix J) * weightedCeiling
      (averagedCoefficient rates Q π (1 / 2) t)
      (averagedForce ε rates reward Q π (1 / 2) t) 1 + t) * Real.exp (lip (d := d) η X t)

theorem dx_tendsto {ε : ℝ} (hε : ε ≠ 0) (L σ D X K : ℝ) :
    Tendsto (dx (d := d) ε L σ D X K) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (dx (d := d) ε L σ D X K) 0 := by
    unfold dx
    fun_prop (disch := simpa using hε)
  simpa only [dx, mul_zero, zero_add, zero_div, add_zero] using hc.tendsto

theorem error_tendsto {ε : ℝ} (hε : ε ≠ 0) (L σ η D X K V : ℝ)
    (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    Tendsto (error ε L σ η D X K V reward Q π) (𝓝 0) (𝓝 0) := by
  have hd : ContinuousAt (dx (d := d) ε L σ D X K) 0 := by
    unfold dx
    fun_prop (disch := simpa using hε)
  have ha : Continuous (allowance ε (fun b ↦ if b = 0 then η else 2 * η) reward Q π) := by
    apply continuous_pi
    intro h
    exact (((continuous_const.mul (continuous_id.pow 4)).mul
      (correctorBound_continuous _ _ _ _ _ _ h)).add continuous_id)
  have hA := averagedCoefficient_continuous (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) Q π (1 / 2)
  have hf := averagedForce_continuous ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) reward Q π
    (1 / 2)
  have hc : ContinuousAt (error ε L σ η D X K V reward Q π) 0 := by
    unfold error gap lip fw Block.forcePrefix Block.coefficientPrefix weightedCeiling
      variationCeiling referenceCeiling rowBound
    fun_prop
  have hz : error ε L σ η D X K V reward Q π 0 = 0 := by
    simp [error, gap, dx, allowance, Block.forcePrefix, Block.coefficientPrefix, rowBound]
  simpa only [hz] using hc.tendsto

def occupationPrice (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q t : ℝ) : ℝ :=
  ∑ h, 16 * q * (correctorBound ε η reward Q π (1 / 2) t h) ^ 2 * t ^ 2

theorem occupationPrice_tendsto (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ) :
    Tendsto (occupationPrice ε η reward Q π q) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (occupationPrice ε η reward Q π q) := by
    unfold occupationPrice
    exact continuous_finsetSum _ fun h _ ↦
      (((continuous_const.mul ((correctorBound_continuous _ _ _ _ _ _ h).pow 2))).mul
        (continuous_id.pow 2))
  simpa only [occupationPrice, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    using hc.continuousAt.tendsto (x := 0)

/-- Strictly positive independent constant loadings can pay any finite
collection of the printed Brownian excursion prices. -/
theorem finite_noise_price {I : Type*} [Fintype I] (b h : I → ℝ)
    (hb : ∀ i, 0 < b i) (hh : ∀ i, 0 < h i) {q : ℝ} (hq : 0 < q) :
    ∃ s : ℝ, 0 < s ∧ ∑ i, 2 * Real.exp (-(b i ^ 2 / (2 * s ^ 2 * h i))) < q := by
  have he : Tendsto (fun R : ℝ ↦ ∑ i, 2 * Real.exp (-(b i ^ 2 / (2 * h i)) * R ^ 2))
      atTop (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendsto_exp_power (div_pos (sq_pos_of_pos (hb i))
        (mul_pos (by norm_num : (0 : ℝ) < 2) (hh i))) 2 (by decide)).const_mul 2)
    simpa only [mul_zero, Finset.sum_const_zero] using ht
  obtain ⟨R, hR, hp⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (he.eventually (gt_mem_nhds hq))).exists
  have hR0 : 0 < R := by linarith
  refine ⟨1 / R, by positivity, ?_⟩
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  field_simp

end
end MindFormal.A617Choice.Training.Tuning
