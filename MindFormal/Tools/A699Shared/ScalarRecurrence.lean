import MindFormal.Tools.ScalarComparison
import MindFormal.Tools.BrownianOccupation.BlockRecurrence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- Takes a scalar reflected integral equation on a unit interval with
nonnegative target and nonnegative rate. An innovation increment greater
than `level * (1 + rate)` forces a visit above the level during the closed
interval, regardless of the entering activity. The proof uses the actual
integral equation and monotonicity of its floor regulator. A consumer may
use arbitrary adapted target paths; no fixed target or independence of
the entering state is required. -/
theorem upcross_of_increment (ν : ℝ≥0) (α : ℝ)
    (x w : C(HorizonTime 1, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics (by norm_num : (0 : ℝ) ≤ 1) x w
      (fun s ↦ ν * (target s - x.IccExtend (by norm_num) s)))
    (htarget : ∀ s : HorizonTime 1, 0 ≤ target s)
    (hw : α * (1 + ν) < w ⟨1, by norm_num, le_rfl⟩ - w ⟨0, le_rfl, by norm_num⟩) :
    ∃ t : HorizonTime 1, α < x t := by
  by_contra h
  have hbelow : ∀ t : HorizonTime 1, x t ≤ α := by simpa using h
  obtain ⟨k, hk0, hkm, _, hke⟩ := hx.regulator
  let t0 : HorizonTime 1 := ⟨0, le_rfl, by norm_num⟩
  let t1 : HorizonTime 1 := ⟨1, by norm_num, le_rfl⟩
  have hk : 0 ≤ k t1 := by
    rw [← hk0]
    exact hkm (show (0 : ℝ) ≤ 1 by norm_num)
  have hi : -(ν : ℝ) * α ≤
      ∫ s in (0 : ℝ)..1, ν * (target s - x.IccExtend (by norm_num) s) := by
    have hi' := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const (c := -(ν : ℝ) * α)) hx.integrable
      (fun s hs ↦ ?_)
    · simpa using hi'
    · let t : HorizonTime 1 := ⟨s, hs⟩
      change -(ν : ℝ) * α ≤ ν * (target s - Set.IccExtend (by norm_num) x t)
      rw [Set.IccExtend_val]
      have hb := hbelow t
      have ht := htarget t
      nlinarith [ν.coe_nonneg]
  have he := hke t1
  have h0 := hx.nonnegative t0
  have h1 := hbelow t1
  change x t1 = x t0 + _ + (w t1 - w t0) + k t1 at he
  change α * (1 + ν) < w t1 - w t0 at hw
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A genuine scalar Brownian source has arbitrarily late unit increments
above every fixed real threshold. This is obtained from independent
whole-block tube recurrence, not an assumed recurrence of the state. -/
theorem ae_frequently_unit_increment {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (c : ℝ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, c < B (n + 1) ω - B n ω := by
  have hf := BrownianOccupation.ae_frequently_scaledBlock_tube hB hm hc
    (s := fun n : ℕ ↦ (n : ℝ≥0)) (by intro a b hab; exact Nat.cast_lt.mpr hab)
    (fun t ↦ (c + 2) * t) (by fun_prop) (by simp) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hf] with ω hω
  apply hω.mono
  intro n hn
  have he := hn 1 le_rfl
  simp only [BrownianOccupation.scaledBlock, Nat.cast_add, Nat.cast_one,
    add_tsub_cancel_left, NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, mul_one] at he
  have hl := (abs_lt.mp he).1
  linarith

/-- Unit-block innovations from the same original continuous source. -/
def unitDriver {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (G : ℝ) (n : ℕ) (ω : Ω) :
    C(HorizonTime 1, ℝ) :=
  ⟨fun t ↦ G * (B ((n : ℝ≥0) + Real.toNNReal (t : ℝ)) ω - B n ω), by
    apply Continuous.const_mul
    apply Continuous.sub _ continuous_const
    exact (hc ω).comp (continuous_const.add
      (continuous_real_toNNReal.comp continuous_subtype_val))⟩

/-- Takes the primitive reflected scalar equations on every consecutive
unit block, driven by the increments of one Brownian source at a fixed
positive loading. The targets may depend on the entire native past and all
current coordinates, and entering activities are unrestricted nonnegative
random values. Provides almost surely infinitely many blocks with a visit
above any prescribed level. Instantiate each block by restricting the
actual scalar equation. This is constant scalar loading; identifying a
predictable constant-norm row with such a Brownian driver is separate. -/
theorem ae_frequently_scalar_upcross {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (ν : ℝ≥0)
    {G : ℝ} (hG : 0 < G) (α : ℝ)
    (x : ℕ → Ω → C(HorizonTime 1, ℝ)) (target : ℕ → Ω → ℝ → ℝ)
    (hx : ∀ n, ∀ᵐ ω ∂μ, ScalarDynamics (by norm_num : (0 : ℝ) ≤ 1)
      (x n ω) (unitDriver hc G n ω)
      (fun s ↦ ν * (target n ω s - (x n ω).IccExtend (by norm_num) s)))
    (htarget : ∀ n, ∀ᵐ ω ∂μ, ∀ s : HorizonTime 1, 0 ≤ target n ω s) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, ∃ t : HorizonTime 1, α < x n ω t := by
  have hf := ae_frequently_unit_increment hB hm hc (α * (1 + ν) / G)
  filter_upwards [hf, ae_all_iff.mpr hx, ae_all_iff.mpr htarget] with ω hω hxω htω
  apply hω.mono
  intro n hn
  apply upcross_of_increment ν α (x n ω) (unitDriver hc G n ω)
    (target n ω) (hxω n) (htω n)
  have hi := (div_lt_iff₀ hG).mp hn
  simpa [unitDriver, mul_comm] using hi

end
end MindFormal.A699Shared
