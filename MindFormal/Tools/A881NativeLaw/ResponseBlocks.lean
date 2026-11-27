import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-! Successive conditional one-step margins on one continuing history.
No block-success event, independence of trials or fresh task preparation
is an input. The event of having already completed the criterion is
retained, so a partial correct streak is never discarded. -/

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

def responsePrefix (C : ℕ → Set Ω) (start len : ℕ) : Set Ω :=
  {ω | ∀ j < len, ω ∈ C (start + j)}

omit mΩ in
theorem responsePrefix_succ (C : ℕ → Set Ω) (start len : ℕ) :
    responsePrefix C start (len + 1) = responsePrefix C start len ∩ C (start + len) := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h len (Nat.lt_succ_self len)⟩
  · rintro ⟨h, he⟩ j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact h j hj
    · exact he

/-- The actual prefix criterion, indexed by the number of choices
already made. Every earlier streak remains eligible. -/
def criterionFinished (C : ℕ → Set Ω) (width k : ℕ) : Set Ω :=
  {ω | ∃ r ≤ k, width ≤ r ∧ ∀ j : Fin width, ω ∈ C (r - width + j.val)}

omit mΩ in
theorem criterionFinished_mono (C : ℕ → Set Ω) (width : ℕ) :
    Monotone (criterionFinished C width) := by
  rintro k l hkl ω ⟨r, hr, hw, hc⟩
  exact ⟨r, hr.trans hkl, hw, hc⟩

theorem responsePrefix_measurable (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (start len : ℕ) :
    MeasurableSet[𝒢 (start + len)] (responsePrefix C start len) := by
  induction len with
  | zero => simp [responsePrefix]
  | succ len ih =>
    rw [responsePrefix_succ]
    exact ((𝒢.mono (by omega)) _ ih).inter (by simpa [Nat.add_assoc] using hC (start + len))

/-- A set-integral form of a uniform conditional one-step margin.
It is imposed on every measurable past event, not just unconditional
success probabilities. Iteration derives the block probability. -/
theorem responsePrefix_probability (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (p : ℝ≥0∞)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S → p * μ S ≤ μ (S ∩ C k))
    (start len : ℕ) (S : Set Ω) (hS : MeasurableSet[𝒢 start] S) :
    p ^ len * μ S ≤ μ (S ∩ responsePrefix C start len) := by
  induction len with
  | zero => simp [responsePrefix]
  | succ len ih =>
    calc
      p ^ (len + 1) * μ S = p * (p ^ len * μ S) := by rw [pow_succ]; ac_rfl
      _ ≤ p * μ (S ∩ responsePrefix C start len) := by gcongr
      _ ≤ μ ((S ∩ responsePrefix C start len) ∩ C (start + len)) :=
        hstep (start + len) _
          (((𝒢.mono (by omega)) _ hS).inter (responsePrefix_measurable 𝒢 C hC _ _))
      _ = μ (S ∩ responsePrefix C start (len + 1)) := by
        rw [responsePrefix_succ, inter_assoc]

/-- Extending success after criterion completion is only an event
identity. The one-step margin is needed solely while unresolved. -/
theorem completed_or_response_probability (F C S : Set Ω) (hF : MeasurableSet F)
    (hS : MeasurableSet S)
    (p : ℝ≥0∞) (hp : p ≤ 1)
    (hstep : p * μ (S \ F) ≤ μ ((S \ F) ∩ C)) :
    p * μ S ≤ μ (S ∩ (F ∪ C)) := by
  have he : S ∩ (F ∪ C) = (S ∩ F) ∪ ((S \ F) ∩ C) := by
    ext ω
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto
  have hd : Disjoint (S ∩ F) ((S \ F) ∩ C) := by
    rw [disjoint_left]
    intro ω h₁ h₂
    exact h₂.1.2 h₁.2
  calc
    p * μ S = p * (μ (S ∩ F) + μ (S \ F)) := by rw [measure_inter_add_sdiff S hF]
    _ = p * μ (S ∩ F) + p * μ (S \ F) := mul_add _ _ _
    _ ≤ μ (S ∩ F) + μ ((S \ F) ∩ C) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_left hp (μ (S ∩ F))) hstep
    _ = μ (S ∩ (F ∪ C)) := by rw [he, measure_union' hd (hS.inter hF)]

end
end MindFormal.A881NativeLaw
