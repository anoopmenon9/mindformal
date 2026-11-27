import MindFormal.Tools.A617Choice.TrainingFiniteTuning
import MindFormal.Tools.A617Choice.TrainingComputedBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.GeneralTuning
noncomputable section
open Set Filter Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

def gap (A ε L σ η D X K V t : ℝ) : ℝ :=
  max (((ε + L) + (1 - t) * (X + A) +
      ((d + 3 : ℝ) * t * (X + A) + (1 - t)) * K) *
      Tuning.dx (d := d) ε L σ D X K t +
      t * X * (2 * t * D * (ε + L) + (ε + L) * t ^ 2 + t) +
      t * Tuning.fw (d := d) ε L D X K t)
    (max (η * ((D + (d + 3 : ℝ) * 3 * (X + A) * V) *
        Tuning.dx (d := d) ε L σ D X K t + X * t))
      (2 * η * ((D + (d + 3 : ℝ) * 3 * (X + A) * V) *
        Tuning.dx (d := d) ε L σ D X K t + X * t)))

def allowance (A ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) (h : Block.Atom d) : ℝ :=
  2 * t ^ 4 * Tuning.correctorBound ε η reward Q π A t h + t

def error (A ε L σ η D X K V : ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) : ℝ :=
  let rates := fun b : Fin 2 ↦ if b = 0 then η else 2 * η
  let J := allowance A ε rates reward Q π t
  (gap (d := d) A ε L σ η D X K V t + Block.forcePrefix J +
    rowBound (Block.coefficientPrefix J) * weightedCeiling
      (Tuning.averagedCoefficient rates Q π A t)
      (Tuning.averagedForce ε rates reward Q π A t) 1 + t) *
        Real.exp (Tuning.lip (d := d) η X t)

theorem error_tendsto {ε : ℝ} (hε : ε ≠ 0) (A L σ η D X K V : ℝ)
    (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    Tendsto (error A ε L σ η D X K V reward Q π) (𝓝 0) (𝓝 0) := by
  have hd : ContinuousAt (Tuning.dx (d := d) ε L σ D X K) 0 := by
    unfold Tuning.dx
    fun_prop (disch := simpa using hε)
  have ha : Continuous (allowance A ε (fun b ↦ if b = 0 then η else 2 * η)
      reward Q π) := by
    apply continuous_pi
    intro h
    exact (((continuous_const.mul (continuous_id.pow 4)).mul
      (Tuning.correctorBound_continuous _ _ _ _ _ _ h)).add continuous_id)
  have hA := Tuning.averagedCoefficient_continuous
    (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) Q π A
  have hf := Tuning.averagedForce_continuous ε
    (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) reward Q π A
  have hc : ContinuousAt (error A ε L σ η D X K V reward Q π) 0 := by
    unfold error gap Tuning.lip Tuning.fw Block.forcePrefix Block.coefficientPrefix
      weightedCeiling variationCeiling referenceCeiling rowBound
    fun_prop
  have hz : error A ε L σ η D X K V reward Q π 0 = 0 := by
    simp [error, gap, Tuning.dx, allowance, Block.forcePrefix, Block.coefficientPrefix,
      rowBound]
  simpa only [hz] using hc.tendsto

def occupationPrice (A ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q t : ℝ) : ℝ :=
  ∑ h, 16 * q * (Tuning.correctorBound ε η reward Q π A t h) ^ 2 * t ^ 2

theorem occupationPrice_tendsto (A ε : ℝ) (η : Fin 2 → ℝ)
    (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ) :
    Tendsto (occupationPrice A ε η reward Q π q) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (occupationPrice A ε η reward Q π q) := by
    unfold occupationPrice
    exact continuous_finsetSum _ fun h _ ↦
      ((continuous_const.mul ((Tuning.correctorBound_continuous _ _ _ _ _ _ h).pow 2)).mul
        (continuous_id.pow 2))
  simpa only [occupationPrice, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero] using hc.continuousAt.tendsto (x := 0)

def ceiling (A ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) : ℝ :=
  referenceCeiling (Tuning.averagedCoefficient η Q π A t)
    (Tuning.averagedForce ε η reward Q π A t) 1

theorem ceiling_continuous (A ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    Continuous (ceiling A ε η reward Q π) := by
  have hA := Tuning.averagedCoefficient_continuous η Q π A
  have hf := Tuning.averagedForce_continuous ε η reward Q π A
  unfold ceiling referenceCeiling rowBound
  fun_prop

/-- A reference margin can be fixed before choosing pool and continuation
parameters. It depends on the delivered profiles and not on actual histories. -/
theorem finite_reference_margin {J : Type*} [Finite J]
    (A ε : ℝ) (η : Fin 2 → ℝ) (reward : J → Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, ceiling A ε η (reward j) Q π t < M := by
  let := Fintype.ofFinite J
  let M := 1 + ∑ j, |ceiling A ε η (reward j) Q π 0|
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, eventually_all.mpr fun j ↦ ?_⟩
  have hh := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (ceiling A ε η (reward i) Q π 0))
    (Finset.mem_univ j)
  have ha := le_abs_self (ceiling A ε η (reward j) Q π 0)
  have h0 : ceiling A ε η (reward j) Q π 0 < M := by dsimp [M]; linarith
  exact (ceiling_continuous A ε η (reward j) Q π).continuousAt.tendsto.eventually
    (gt_mem_nhds h0)

/-- Finite training tests may be intersected with any additional open
numerical continuation tests at zero. This is a tuning lemma, not a native
success-event premise. -/
theorem finite_training_tests_with {J : Type*} [Finite J]
    {A ε X δ p : ℝ} (hε : 0 < ε) (hX : A < X) (hδ : 0 < δ) (hp : 0 < p)
    (L σ η D K V M : ℝ) (reward : J → Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      ceiling A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) (reward j) Q π t < M)
    (post : ℝ → Prop) (hpost : ∀ᶠ t in 𝓝 (0 : ℝ), post t) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ A + 2 * t < X ∧
      (d + 3 : ℝ) * K * X * t < ε ∧ post t ∧
      ∀ j, ceiling A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
          (reward j) Q π t < M ∧
        error A ε L σ η D X K V (reward j) Q π t < δ ∧
        occupationPrice A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
          (reward j) Q π q t < p := by
  let := Fintype.ofFinite J
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      error A ε L σ η D X K V (reward j) Q π t < δ :=
    eventually_all.mpr fun j ↦
      (error_tendsto hε.ne' A L σ η D X K V (reward j) Q π).eventually (gt_mem_nhds hδ)
  have ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      occupationPrice A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
        (reward j) Q π q t < p := eventually_all.mpr fun j ↦
    (occupationPrice_tendsto A ε _ (reward j) Q π q).eventually (gt_mem_nhds hp)
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), A + 2 * t < X := by
    have hh : Continuous (fun t : ℝ ↦ A + 2 * t) := by fun_prop
    exact hh.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using hX))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), (d + 3 : ℝ) * K * X * t < ε := by
    have hh : Continuous (fun t : ℝ ↦ (d + 3 : ℝ) * K * X * t) := by fun_prop
    exact hh.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using hε))
  have hu : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds (by norm_num)
  obtain ⟨t, ht, ht1, hx, hs, hpst, hc, he, ho⟩ := Tuning.exists_positive_of_eventually
    (hu.and (hx.and (hs.and (hpost.and (hc.and (he.and ho))))))
  exact ⟨t, ht, ht1, hx, hs, hpst, fun j ↦ ⟨hc j, he j, ho j⟩⟩

end
end MindFormal.A617Choice.Training.GeneralTuning
