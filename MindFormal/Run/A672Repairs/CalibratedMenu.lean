import MindFormal.Run.A672Repairs.HeldChoice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open Set MeasureTheory GroupsWorld GivenHistoryRecords
open scoped NNReal BigOperators

variable {Ω A J Menu : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The supplied held corner, checked on the actual entire III bank.
The two calibration equalities distinguish the physical read from the
declared scalar criterion. Every kind and horizon participates in the sum.
No chosen native event is a field. -/
structure CalibratedMenu (E : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) (utility : Menu → ℝ) where
  code : Menu → Fin (N a)
  outputs : ∀ m,(E.member a).reads.outputs (code m)=true
  cover : ∀ j,(E.member a).reads.outputs j=true → ∃ m,code m=j
  support : ℝ → ℝ
  scale : ℝ
  positive : 0 < scale
  weights : Fin (n a) → V a → ℝ
  releaseBefore : (E.release a ω false : ℝ) ≤ H
  continuous : ContinuousOn support (Icc (E.release a ω false : ℝ) H)
  increasing : StrictMonoOn support (Icc (E.release a ω false : ℝ) H)
  fullRead : ∀ t ∈ Icc (E.release a ω false : ℝ) H,∀ m,
    score E H a ω t (code m)=support t+
      ∑ b,∑ τ,weights b τ*mindValue (E.path a t.toNNReal ω) (code m) b τ
  valueUtility : ∀ t ∈ Icc (E.release a ω false : ℝ) H,∀ m,
    (∑ b,∑ τ,weights b τ*mindValue (E.path a t.toNNReal ω) (code m) b τ)=scale*utility m
  interior : ∀ m,support (E.release a ω false) < (E.member a).reads.actionBar-scale*utility m ∧
    (E.member a).reads.actionBar-scale*utility m < support H

theorem CalibratedMenu.winner {E : ObservedContinuation μ ℱ A N n V Λ J}
    {H : ℝ≥0} {a : A} {ω : Ω} {utility : Menu → ℝ}
    (h : CalibratedMenu E H a ω utility) (w : Menu)
    (maximal : ∀ m,utility m ≤ utility w)
    (priority : ∀ m,utility m=utility w → h.code w ≤ h.code m) :
    ∃ t ∈ Ioo (E.release a ω false : ℝ) H,
      (search E H a ω 0).event=some (t,h.code w) ∧
      (E.records H ω a false).val.val 0=(t,Sum.inl (h.code w)) ∧
      ∀ m,utility m ≤ utility w :=
  held_calibrated_choice E H a ω h.code utility h.support h.positive h.outputs h.cover
    h.releaseBefore h.continuous h.increasing
    (fun t ht m ↦ (h.fullRead t ht m).trans (congrArg (h.support t+·) (h.valueUtility t ht m)))
    w maximal priority (h.interior w)

end
end MindFormal.A672Repairs
