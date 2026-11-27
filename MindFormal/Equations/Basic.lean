import Mathlib
set_option linter.style.header false

/-! Minimal objects from Equation I for reference calculations. This is not a
definition of an admitted stochastic mind: the innovations required by C2 are
not silently removed from such a mind. -/
namespace MindFormal
noncomputable section
open scoped BigOperators

/-- I's transform, with its pointwise order conditions. Regularity is unnecessary
for these finite-pool lemmas; a process theorem must additionally require it. -/
structure InputTransform where
  ψ : ℝ → ℝ
  nonneg : ∀ z, 0 ≤ ψ z
  zero_of_nonpos : ∀ z, z ≤ 0 → ψ z = 0
  increasing : StrictMonoOn ψ (Set.Ioi 0)

/-- I's constants, with exactly their declared signs. -/
structure ActivityParameters where
  ν : ℝ
  σ : ℝ
  g : ℝ
  ν_pos : 0 < ν
  σ_pos : 0 < σ
  g_pos : 0 < g
  g_lt_one : g < 1

variable {C : Type*} [Fintype C]

/-- I's complete input: drive, residue, and all incoming relations. -/
def rawInput (e residue : C → ℝ) (W : C → C → ℝ) (x : C → ℝ) (i : C) : ℝ :=
  e i + residue i + ∑ j, W i j * x j

/-- I's common pool, including every content, even below awareness. -/
def pool (σ : ℝ) (J : C → ℝ) : ℝ := σ + ∑ j, J j

/-- I's normalized, clipped target for transformed inputs J. -/
def normalizedTarget (σ g : ℝ) (J : C → ℝ) (i : C) : ℝ :=
  max (J i / pool σ J - g) 0

/-- 02.1: a positive floor and nonnegative transformed inputs give a positive
pool. This is instantaneous algebra, not process existence. -/
theorem pool_pos (σ : ℝ) (J : C → ℝ) (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i) :
    0 < pool σ J := by
  exact add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun i _ ↦ hJ i)

/-- 02.1: targets lie in [0,1-g) when the floor is positive, all transformed
inputs are nonnegative and 0 < g < 1. This does not bound noisy activity. -/
theorem normalizedTarget_bounds (σ g : ℝ) (J : C → ℝ) (i : C)
    (hσ : 0 < σ) (_hg : 0 < g) (hg1 : g < 1) (hJ : ∀ j, 0 ≤ J j) :
    0 ≤ normalizedTarget σ g J i ∧ normalizedTarget σ g J i < 1 - g := by
  classical
  have hsum : J i ≤ ∑ j, J j :=
    Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ i)
  have hpool := pool_pos σ J hσ hJ
  have hshare : J i / pool σ J < 1 := by
    apply (div_lt_one hpool).2
    dsimp [pool]
    linarith
  exact ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩

/-- I's held-target reference curve. Sign assumptions belong to its theorems. -/
noncomputable def referenceActivity (ν target start t : ℝ) : ℝ :=
  target + (start - target) * Real.exp (-ν * t)

/-- I's deterministic reference differential equation. -/
def ReferenceEquation (ν target : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (ν * (target - x t)) t

/-- 02.15–02.20, 04.17a (C4): the held-target curve T+(z−T)e^{−νt} is monotone in its
start z at every real time, because the exponential factor is positive. No sign of ν, T or t
is needed. -/
theorem referenceActivity_start_mono {ν c z z' t : ℝ} (h : z ≤ z') :
    referenceActivity ν c z t ≤ referenceActivity ν c z' t := by
  unfold referenceActivity
  nlinarith [Real.exp_pos (-ν * t)]

/-- 03.19, 05.26: the displayed reference starts at the declared activity. -/
theorem referenceActivity_zero (ν target start : ℝ) :
    referenceActivity ν target start 0 = start := by
  simp [referenceActivity]

/-- 03.19, 05.26: the exponential solves I's held-target reference equation
at every real time. It is not asserted to be the noisy mind's mean. -/
theorem referenceActivity_solves (ν target start : ℝ) :
    ReferenceEquation ν target (referenceActivity ν target start) := by
  intro t
  convert (((hasDerivAt_id t).const_mul (-ν)).exp.const_mul
    (start - target)).const_add target using 1
  · rfl
  · dsimp [referenceActivity]
    ring

end
end MindFormal
