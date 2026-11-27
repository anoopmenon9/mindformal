import MindFormal.Chapters.Ch17.A640Standards.SharedSemantics

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite Q]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (experiments : Q → CompleteExperiment
    (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))

/-- The exact interval also covers a zero counterexample gap. No
positivity of untested valuations or tested counterexamples is assumed.
When a nonconclusion has probability one the interval is empty. -/
@[clause "19.61" 2 3]
theorem result_zero_gap_19_61_L641 {W : Type*} [Fintype W]
    (weight : Q → W → ℝ) (nonnegative : ∀ q w, 0 ≤ weight q w)
    (evidence conclusion : Q → W → Prop)
    [∀ q, DecidablePred (evidence q)] [∀ q, DecidablePred (conclusion q)]
    (mass : ∀ q, 0 < ∑ w, if evidence q w then weight q w else 0)
    (qYes : Q) (yes : ∀ w, evidence qYes w → conclusion qYes w)
    (nonempty : ∃ q, ¬ ∀ w, evidence q w → conclusion q w)
    {χ : ℝ} (hχ : 0 < χ) (α : ℝ)
    (calibrated : ∀ q, ∀ᵐ ω ∂μ,
      likelihood (experiments q).observed (player q) χ (time q) ω (port q) =
        (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0) /
        (∑ w, if evidence q w then weight q w else 0)) :
    let p := fun q ↦ (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0)/
      (∑ w, if evidence q w then weight q w else 0)
    ∃ qNo, (¬ ∀ w, evidence qNo w → conclusion qNo w) ∧
      0 ≤ 1-p qNo ∧
      (∀ q, (¬ ∀ w, evidence q w → conclusion q w) → 1-p qNo ≤ 1-p q) ∧
      ((∀ q, ((1/2 < μ.real {ω | α ≤ activity (experiments q).observed (player q)
          (time q) ω (port q)}) ↔ ∀ w, evidence q w → conclusion q w)) ↔
        p qNo < α/χ ∧ α/χ ≤ 1) := by
  classical
  let p := fun q ↦ (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0)/
    (∑ w, if evidence q w then weight q w else 0)
  let entails := fun q ↦ ∀ w, evidence q w → conclusion q w
  have certain (q : Q) (hq : entails q) : p q=1 := by
    apply (div_eq_one_iff_eq (mass q).ne').mpr
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : evidence q w
    · simp [he,hq w he]
    · simp [he]
  let : Fintype Q := Fintype.ofFinite Q
  let non := Finset.univ.filter (fun q ↦ ¬ entails q)
  have hn : non.Nonempty := by
    obtain ⟨q,hq⟩ := nonempty
    exact ⟨q,by simpa [non,entails] using hq⟩
  obtain ⟨qNo,hq,hmax⟩ := Finset.exists_max_image non p hn
  have hno : ¬ entails qNo := (Finset.mem_filter.mp hq).2
  have hl : ∀ q, ¬ entails q → p q ≤ p qNo := by
    intro q hq
    exact hmax q (by simpa [non] using hq)
  refine ⟨qNo,hno,sub_nonneg.mpr (finite_conditional_bounds (weight qNo)
    (nonnegative qNo) (evidence qNo) (conclusion qNo) (mass qNo)).2,
    fun q hq ↦ by linarith [hl q hq],?_⟩
  exact (forall_congr' fun q ↦ iff_congr
    (calibrated_native_awareness experiments player time port hχ p calibrated α q) Iff.rfl).trans
      (threshold_interval p entails certain qYes qNo yes hno hl (α/χ))

end
end MindFormal.A640Standards
