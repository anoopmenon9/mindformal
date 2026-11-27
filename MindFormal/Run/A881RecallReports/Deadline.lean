import MindFormal.Tools.A881RecallReports.Deadline
import MindFormal.Run.A881RecallReports.Clock

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Censor the actual literal slot, with a missing answer assigned the deadline. -/
def nativeDeadline (a : A) (H : ℝ≥0) (k : ℕ) (s : ℝ) (ω : Ω) : ℝ :=
  slotDeadline s H ((E.observed.records H ω a false).val.val k)

theorem nativeDeadline_measurable (a : A) (H : ℝ≥0) (k : ℕ) (s : ℝ) :
    Measurable (nativeDeadline E a H k s) := by
  apply (slotDeadline_measurable s (H : ℝ)).comp
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))

theorem nativeDeadline_bounds (a : A) (H : ℝ≥0) (k : ℕ) (s : ℝ) (hs : s ≤ H) (ω : Ω) :
    nativeDeadline E a H k s ω ∈ Icc 0 ((H : ℝ) - s) :=
  slotDeadline_bounds hs _

theorem nativeDeadline_integrable (a : A) (H : ℝ≥0) (k : ℕ) (s : ℝ) (hs : s ≤ H) :
    Integrable (nativeDeadline E a H k s) μ := by
  apply (integrable_const ((H : ℝ) - s)).mono'
    (nativeDeadline_measurable E a H k s).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (nativeDeadline_bounds E a H k s hs ω).1]
    exact (nativeDeadline_bounds E a H k s hs ω).2

theorem nativeDeadline_event (a : A) (H : ℝ≥0) (k : ℕ) (s t : ℝ) (ω : Ω)
    (i : Fin (N a)) (hs : s ≤ t) (ht : t ≤ H)
    (he : ((nativeClock E a H ω false).search k).event = some (t, i)) :
    nativeDeadline E a H k s ω = t - s := by
  unfold nativeDeadline
  rw [native_clock_record, he]
  exact slotDeadline_event i hs ht

theorem nativeDeadline_none (a : A) (H : ℝ≥0) (k : ℕ) (s : ℝ) (ω : Ω)
    (he : ((nativeClock E a H ω false).search k).event = none) :
    nativeDeadline E a H k s ω = (H : ℝ) - s := by
  simp only [nativeDeadline, native_clock_record, he, emptyActionSlot, slotDeadline,
    ↓reduceIte]

/-- A bounded deadline statistic pays the exceptional event linearly;
no unbounded response-time moment or independence premise is imposed. -/
theorem native_deadline_mean (aH aL : A) (H : ℝ≥0) (kH kL : ℕ) (s d ε : ℝ)
    (hs : s ≤ H) (hd : 0 ≤ d) (G : Set Ω) (hm : MeasurableSet G)
    (hp : 1 - ε ≤ μ.real G)
    (hg : ∀ᵐ ω ∂μ, ω ∈ G →
      d ≤ nativeDeadline E aL H kL s ω - nativeDeadline E aH H kH s ω) :
    d * (1 - ε) - ((H : ℝ) - s) * ε ≤
      ∫ ω, nativeDeadline E aL H kL s ω - nativeDeadline E aH H kH s ω ∂μ := by
  apply bounded_failure_mean hm
    ((nativeDeadline_integrable E aL H kL s hs).sub
      (nativeDeadline_integrable E aH H kH s hs)) (by linarith)
    (.of_forall fun ω ↦ by
      have hL := nativeDeadline_bounds E aL H kL s hs ω
      have hH := nativeDeadline_bounds E aH H kH s hs ω
      change -((H : ℝ) - s) ≤ nativeDeadline E aL H kL s ω - nativeDeadline E aH H kH s ω
      linarith [hL.1, hH.2]) hg hp

end
end MindFormal.A881RecallReports
