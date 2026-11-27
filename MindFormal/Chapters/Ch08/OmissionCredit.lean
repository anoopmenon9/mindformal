import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Run.SupportHistory
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! VI6.1: exact projected omission credit, retaining intrinsic delivery,
the complete forecast, all rates and the original writer innovations. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
namespace OmissionCredit

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A fixed projection of drawing's complete horizon/element bank. A
single-horizon liking read is the projection supported on that horizon. -/
def value (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * mindValue (G.state t) i b a

/-- The complete projected III integrand; intrinsic reward remains in delta. -/
def credit (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  G.data.presence (mindTrace (G.state t) i) *
    ∑ a, ∑ b, ell a b * (G.data.η b *
      G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b)

def innovation (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))

theorem credit_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (credit G i ell) volume s t := by
  have hi (a : T) (b : Fin n) :=
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i,b,a)))) hs hst).const_mul
      (ell a b)
  have heq : credit G i ell = fun w ↦ ∑ a, ∑ b,
      ell a b * assembledDrift G.data (G.input w) (G.pulse w) (G.state w)
        (.inr (.inr (.inl (i,b,a)))) := by
    funext w
    simp only [credit, valueDrift_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq]
  have h := IntervalIntegrable.sum Finset.univ (fun a _ ↦
    IntervalIntegrable.sum Finset.univ (fun b _ ↦ hi a b))
  exact h.congr (fun w _ ↦ by simp only [Finset.sum_apply])

theorem accounting (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    value G i ell t - value G i ell s = (∫ w in s..t, credit G i ell w) +
      (innovation G i ell t - innovation G i ell s) := by
  have ht := actual_read_accounting G t (hs.trans hst) i ell
  have hs' := actual_read_accounting G s hs i ell
  change value G i ell t - value G i ell 0 =
    (∫ w in (0:ℝ)..t, credit G i ell w) + innovation G i ell t at ht
  change value G i ell s - value G i ell 0 =
    (∫ w in (0:ℝ)..s, credit G i ell w) + innovation G i ell s at hs'
  have hi := intervalIntegral.integral_interval_sub_left
    (credit_integrable G i ell (s := 0) le_rfl (hs.trans hst))
    (credit_integrable G i ell (s := 0) le_rfl hs)
  linarith

/-- The full negative projected credit yields its duration loss. The
innovation remains an explicit quantity, and a strict loss follows whenever
it is smaller than the credit. No reward is set to zero. -/
theorem loss (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ell : T → Fin n → ℝ) {s t d : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (complete_credit : ∀ w ∈ Icc s t, credit G i ell w ≤ -d) :
    value G i ell t - value G i ell s ≤ -d * (t-s) +
      (innovation G i ell t - innovation G i ell s) ∧
    (innovation G i ell t - innovation G i ell s < d * (t-s) →
      value G i ell t < value G i ell s) := by
  have hi := intervalIntegral.integral_mono_on hst
    (credit_integrable G i ell hs hst) intervalIntegrable_const complete_credit
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have he := accounting G i ell hs hst
  constructor
  · linarith
  · intro hn
    linarith

end OmissionCredit
end
end MindFormal
