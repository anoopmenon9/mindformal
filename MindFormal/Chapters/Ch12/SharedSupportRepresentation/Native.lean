import MindFormal.Chapters.Ch12.SharedSupportRepresentation.Read
import MindFormal.Equations.AdmittedMind
import MindFormal.Run.PhysicalCoupledFlow
set_option linter.style.header false

/-! Conditional comparison of a given mind's own physical histories. No solver,
new experiment, stationary law or response bridge is asserted or assumed. -/
namespace MindFormal.SharedSupportRepresentation
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators

variable {A Ω : Type*} {N n : ℕ} {T Λ J : Type*}

/-- Comparison supports include every content. The history is the existing
mind's physical path on its original sample space; the theorem below is
pointwise and therefore imposes no finite-driver or constant-noise restriction.
The support field is the independently specified settled comparison, not a
response chosen to make the desired binary ratio hold. -/
structure Battery (A Ω : Type*) (N n : ℕ) (T Λ J : Type*) where
  mind : A → EquationInstance N n T Λ J
  path : A → Ω → ℝ → PhysicalState N n T Λ
  time : A → ℝ
  first : Fin N
  second : Fin N
  distinct : first ≠ second
  support : A → Fin N → ℝ
  support_nonneg : ∀ a i, 0 ≤ support a i
  displayed_pos : ∀ a, 0 < support a first + support a second

namespace Battery
variable (B : Battery A Ω N n T Λ J)

def load (a : A) : ℝ := (B.mind a).activity.σ +
  ∑ i ∈ (Finset.univ.erase B.first).erase B.second, B.support a i

def actual (a : A) (ω : Ω) : ℝ := mindActivity (B.path a ω (B.time a)).val B.first

def target (a : A) : ℝ := normalizedTarget (B.mind a).activity.σ
  (B.mind a).activity.g (B.support a) B.first

/-- Actual own-run activity error against the declared complete comparison.
It includes settling, drift and noise. It is neither an error of a mean path
nor an assumed equality to the binary support ratio. -/
def error (a : A) (ω : Ω) : ℝ := |B.actual a ω - B.target a|

def ratio (a : A) : ℝ := binaryRatio (B.support a B.first) (B.support a B.second)

def slack (a : A) : ℝ := relativeLoad (B.load a)
  (B.support a B.first) (B.support a B.second)

/-- The calibrated-share instrument explicitly restores the threshold and
the fixed read unit. It is not silently identified with judged likelihood. -/
def calibrated (χ : ℝ) (a : A) (ω : Ω) : ℝ :=
  (B.mind a).activity.g + χ * (B.actual a ω / χ)

theorem load_pos (a : A) : 0 < B.load a :=
  add_pos_of_pos_of_nonneg (B.mind a).activity.σ_pos
    (Finset.sum_nonneg fun i _ ↦ B.support_nonneg a i)

theorem complete_pool (a : A) :
    pool (B.mind a).activity.σ (B.support a) =
      B.load a + B.support a B.first + B.support a B.second := by
  have h₁ := Finset.sum_erase_add (s := Finset.univ) (B.support a) (Finset.mem_univ B.first)
  have hj : B.second ∈ Finset.univ.erase B.first := by simp [Ne.symm B.distinct]
  have h₂ := Finset.sum_erase_add (s := Finset.univ.erase B.first) (B.support a) hj
  unfold pool load
  linarith

theorem target_eq (a : A) :
    B.target a = max (binaryShare (B.load a)
      (B.support a B.first) (B.support a B.second) - (B.mind a).activity.g) 0 := by
  unfold target normalizedTarget binaryShare
  rw [B.complete_pool a]

theorem error_bound {χ : ℝ} (hχ : 0 < χ) (a : A) (ω : Ω) :
    |B.actual a ω / χ - B.ratio a / χ| ≤
      ((B.mind a).activity.g + B.slack a + B.error a ω) / χ := by
  simpa only [ratio, slack, error, B.target_eq a] using
    scaled_combined_error (B.load_pos a).le (B.support_nonneg a B.first)
      (B.support_nonneg a B.second) (B.displayed_pos a) (B.mind a).activity.g_pos.le
      hχ (x := B.actual a ω)

theorem calibrated_bound {χ : ℝ} (hχ : 0 < χ) (a : A) (ω : Ω) :
    |B.calibrated χ a ω - B.ratio a| ≤
      (B.mind a).activity.g + B.slack a + B.error a ω := by
  rw [calibrated, mul_div_cancel₀ _ hχ.ne']
  simpa only [ratio, slack, error, B.target_eq a] using
    calibrated_combined_error (B.load_pos a).le (B.support_nonneg a B.first)
      (B.support_nonneg a B.second) (B.displayed_pos a) (B.mind a).activity.g_pos.le
      (x := B.actual a ω)

theorem calibrated_active {χ : ℝ} (hχ : 0 < χ) (a : A) (ω : Ω)
    (ha : (B.mind a).activity.g ≤
      B.support a B.first / pool (B.mind a).activity.σ (B.support a)) :
    |B.calibrated χ a ω - B.support a B.first /
      pool (B.mind a).activity.σ (B.support a)| = B.error a ω := by
  unfold calibrated error target normalizedTarget
  rw [mul_div_cancel₀ _ hχ.ne', max_eq_left (sub_nonneg.mpr ha)]
  congr 1
  ring

/-- The same fixed χ is used before every comparison in the battery. Every
sample retains its actual own-noise error; clipping is covered by the max. -/
theorem limit {χ p : ℝ} {f : Filter A} (ω : Ω)
    (ht : Tendsto (fun a ↦ (B.mind a).activity.g) f (𝓝 0))
    (hr : Tendsto B.slack f (𝓝 0)) (he : Tendsto (fun a ↦ B.error a ω) f (𝓝 0))
    (hp : Tendsto B.ratio f (𝓝 p)) :
    Tendsto (fun a ↦ B.actual a ω / χ) f (𝓝 (p / χ)) := by
  apply combined_limit (fun a ↦ (B.load_pos a).le)
    (fun a ↦ B.support_nonneg a B.first) (fun a ↦ B.support_nonneg a B.second)
    B.displayed_pos (fun a ↦ (B.mind a).activity.g_pos.le) ht hr ?_ hp
  simpa only [error, B.target_eq] using he

theorem calibrated_limit {χ p : ℝ} {f : Filter A} (hχ : 0 < χ) (ω : Ω)
    (ht : Tendsto (fun a ↦ (B.mind a).activity.g) f (𝓝 0))
    (hr : Tendsto B.slack f (𝓝 0)) (he : Tendsto (fun a ↦ B.error a ω) f (𝓝 0))
    (hp : Tendsto B.ratio f (𝓝 p)) :
    Tendsto (fun a ↦ B.calibrated χ a ω) f (𝓝 p) := by
  have hx := B.limit (χ := χ) ω ht hr he hp
  have h := ht.add ((tendsto_const_nhds (x := χ)).mul hx)
  have heq : (0 : ℝ) + χ * (p / χ) = p := by rw [mul_div_cancel₀ _ hχ.ne', zero_add]
  rw [heq] at h
  exact h

/-- Any priced enclosure on the original noise event transfers with exactly
the same probability and a separate threshold/load/read bill. This consumes
an error certificate, and asserts no new positive-probability event. -/
theorem priced_event [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω)
    {χ ε d : ℝ} (hχ : 0 < χ) (a : A) (hm : MeasurableSet good)
    (hmass : 1 - ε ≤ μ.real good) (he : ∀ ω ∈ good, B.error a ω ≤ d) :
    ∃ event : Set Ω, MeasurableSet event ∧ 1 - ε ≤ μ.real event ∧
      ∀ ω ∈ event, |B.actual a ω / χ - B.ratio a / χ| ≤
        ((B.mind a).activity.g + B.slack a + d) / χ := by
  refine ⟨good, hm, hmass, fun ω hω ↦ (B.error_bound hχ a ω).trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith [he ω hω]) hχ.le

end Battery
end
end MindFormal.SharedSupportRepresentation
