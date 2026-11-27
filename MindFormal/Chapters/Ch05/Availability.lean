import MindFormal.Chapters.Ch04.Deliberation
import MindFormal.Equations.NativeReads
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.10, 05.26: actual awareness holding throughout the specified
interval, for all items in the tested finite set. Endpoint equality counts. -/
def LearningRun.holds (C : LearningRun Ω N n T Λ J 𝒩) (items : Finset (Fin N))
    (a b : ℝ) (z : Ω) : Prop := ∀ i ∈ items, ∀ t ∈ Icc a b,
      C.data.reads.awarenessBar ≤ C.coordinate z (.inr (.inl i)) t

/-- 05.10, 05.26: prepared-reference holding classification with error
clearance. A failure has an explicit item and time below alpha-E; success
has all tested items above alpha+E throughout the interval. -/
def HoldingMargins (C : LearningRun Ω N n T Λ J 𝒩) (items : Finset (Fin N))
    (a b : ℝ) (prepared : Set Ω) : Prop :=
  ∀ z ∈ C.good,
    (z ∈ prepared → ∀ i ∈ items, ∀ t ∈ Icc a b,
      C.data.reads.awarenessBar+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) t) ∧
    (z ∉ prepared → ∃ i ∈ items, ∃ t ∈ Icc a b,
      C.refCoordinate z (.inr (.inl i)) t < C.data.reads.awarenessBar-C.control.error)

/-- 05.10, 05.26: the computed full-state error transfers prepared
holding to the actual constructed path, in both directions. This requires
the entire interval within the horizon and the explicit strict failure witness. -/
theorem learningRun_holding_agreement (C : LearningRun Ω N n T Λ J 𝒩) (items : Finset (Fin N))
    {a b : ℝ} (window : Icc a b ⊆ Icc 0 (C.horizon : ℝ)) (prepared : Set Ω)
    (hm : HoldingMargins C items a b prepared) :
    ∀ z ∈ C.good, C.holds items a b z ↔ z ∈ prepared := by
  intro z hz
  constructor
  · intro hh
    by_contra hn
    obtain ⟨i,hi,t,ht,hr⟩ := (hm z hz).2 hn
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t (window ht))).2
    have hh' := hh i hi t ht
    linarith
  · intro hp i hi t ht
    have hr := (hm z hz).1 hp i hi t ht
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t (window ht))).1
    linarith

/-- 05.10: prepared holding probability transfers to actual interval
holding within the derived failure allowance; preparation and corridor may
be dependent. No invariant-region construction is included in this lemma. -/
theorem learningRun_holding_probability (C : LearningRun Ω N n T Λ J 𝒩) (items : Finset (Fin N))
    {a b : ℝ} (window : Icc a b ⊆ Icc 0 (C.horizon : ℝ)) (prepared : Set Ω)
    (hm : HoldingMargins C items a b prepared) :
    |C.data.μ.real {z | C.holds items a b z}-C.data.μ.real prepared| ≤ C.control.failure := by
  have hh := learningRun_holding_agreement C items window prepared hm
  have hp := criterion_probability_sandwich C.data.μ C.good prepared prepared
    {z | C.holds items a b z} (learningRun_good_spec C).2.2
    (fun z hz ↦ (hh z hz.1).mpr hz.2) (fun z hz ↦ (hh z hz.1).mp hz.2)
  exact abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩

/-- 05.14, 05.16: finite correct-label score, with each designated trial
counted once. The truth labels are prepared task answers, never observed labels. -/
def correctCount {m : ℕ} (truth : Fin m → Fin N) (v : Fin m → Fin N ⊕ Unit) : ℝ :=
  ∑ q, if v q = .inl (truth q) then 1 else 0

/-- 05.14, 05.16: the declared correct-trial count lies in [0,m] for
every label vector, including absent reports. This is a global scoring bound,
independent of any stochastic corridor or distributional assumption. -/
theorem correctCount_bounds {m : ℕ} (truth : Fin m → Fin N) (v : Fin m → Fin N ⊕ Unit) :
    correctCount truth v ∈ Icc 0 (m : ℝ) := by
  constructor
  · apply Finset.sum_nonneg
    intro q _; split_ifs <;> norm_num
  · calc
      correctCount truth v ≤ ∑ _q : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q _; split_ifs <;> norm_num
      _ = m := by simp

/-- 05.16: distinct correctly placed pieces, each counted at most once
even if its report label repeats. Piece-to-motor coding must be injective. -/
def placedCount {m p : ℕ} (piece : Fin p → Fin N) (v : Fin m → Fin N ⊕ Unit) : ℝ :=
  ∑ q, if reported v (piece q) then 1 else 0

/-- 05.16: distinct-placement scoring is globally bounded by the finite
piece set, including every unsuccessful or incomplete actual trial. This
proves the adverse-count bound used by the separate integrable mean theorem. -/
theorem placedCount_bounds {m p : ℕ} (piece : Fin p → Fin N) (v : Fin m → Fin N ⊕ Unit) :
    placedCount piece v ∈ Icc 0 (p : ℝ) := by
  constructor
  · apply Finset.sum_nonneg
    intro q _; split_ifs <;> norm_num
  · calc
      placedCount piece v ≤ ∑ _q : Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q _; split_ifs <;> norm_num
      _ = p := by simp

end
end MindFormal
