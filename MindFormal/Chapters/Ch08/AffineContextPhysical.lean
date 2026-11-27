import MindFormal.Chapters.Ch08.AffineContextCycle

set_option linter.style.header false
set_option linter.style.whitespace false

/-! H7 with the actual positive phase doses. Zero templates have identity
phases, and orthogonal coordinates are retained at every transient step. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

/-- The physical duration is converted into a phase coefficient. -/
def physicalContextDose (F : ι → E) (eta tau : ℝ) (duration : ι → ℝ) (i : ι) : ℝ :=
  1-Real.exp (-eta*‖F i‖^2*duration i/tau)

omit [InnerProductSpace ℝ E] in
theorem physicalContextDose_positive (F : ι → E) {eta tau : ℝ}
    (he : 0 < eta) (ht : 0 < tau) (duration : ι → ℝ) (hd : ∀ i,0 < duration i)
    (i : ι) (hF : F i ≠ 0) :
    0 < physicalContextDose F eta tau duration i ∧
      physicalContextDose F eta tau duration i < 1 :=
  context_dose_fraction he ht (hd i) (sq_pos_of_pos (norm_pos_iff.mpr hF))

omit [InnerProductSpace ℝ E] in
theorem physicalContextDose_zero (F : ι → E) (eta tau : ℝ) (duration : ι → ℝ)
    (i : ι) (hF : F i = 0) : physicalContextDose F eta tau duration i = 0 := by
  simp [physicalContextDose,hF]

theorem contextPhase_retained (F p x : E) (alpha tau K : ℝ)
    (hp : inner ℝ p F = 0) :
    inner ℝ p (contextPhase F alpha tau K x) = inner ℝ p x := by
  simp [contextPhase,inner_add_right,inner_smul_right,hp]

theorem affineContextCycle_retained (F : ι → E) (alpha K : ι → ℝ) (tau : ℝ)
    (order : List ι) (p x : E) (hp : ∀ i ∈ order,inner ℝ p (F i) = 0) :
    inner ℝ p (affineContextCycle F alpha K tau order x) = inner ℝ p x := by
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change inner ℝ p (affineContextCycle F alpha K tau rest
      (contextPhase (F i) (alpha i) tau (K i) x)) = _
    rw [ih _ (fun j hj ↦ hp j (by simp [hj])),
      contextPhase_retained _ _ _ _ _ _ (hp i (by simp))]

theorem affineContextCycle_iterate_retained (F : ι → E) (alpha K : ι → ℝ) (tau : ℝ)
    (order : List ι) (p x : E) (hp : ∀ i ∈ order,inner ℝ p (F i) = 0) (n : ℕ) :
    inner ℝ p ((affineContextCycle F alpha K tau order)^[n] x) = inner ℝ p x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',affineContextCycle_retained _ _ _ _ _ _ _ hp,ih]

variable [FiniteDimensional ℝ E]

/-- Actual positive doses yield the arbitrary-start affine attractor,
not an attractor chosen by assuming simultaneous calibration. -/
theorem physical_affine_context_complete {m : ℕ} (F : Fin m → E) (eta tau : ℝ)
    (he : 0 < eta) (ht : 0 < tau) (duration K : Fin m → ℝ)
    (hd : ∀ i,0 < duration i) :
    let alpha := physicalContextDose F eta tau duration
    let order := List.finRange m
    let S := activeContextSpan F
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧ ((∀ i,F i = 0) → q = 0) ∧
      ∃ s : S,∀ x : E,
        let star := x-S.starProjection x+s.val
        affineContextCycle F alpha K tau order star = star ∧
        (∀ n : ℕ,(affineContextCycle F alpha K tau order)^[n] x =
          (contextCycle F alpha order)^[n] x+
            ∑ j ∈ Finset.range n,(contextCycle F alpha order)^[j]
              (affineContextCycle F alpha K tau order 0)) ∧
        (∀ n : ℕ,‖(affineContextCycle F alpha K tau order)^[n] x-star‖ ≤
          q^n*‖x-star‖) ∧
        (∀ segment : List (Fin m),Tendsto
          (fun n : ℕ ↦ affineContextCycle F alpha K tau segment
            ((affineContextCycle F alpha K tau order)^[n] x)) atTop
              (𝓝 (affineContextCycle F alpha K tau segment star))) ∧
        ((∀ z ∈ contextPhasePath F alpha K tau order star,z = star) ↔
          ∃ c : E,∀ i,contextPhase (F i) (alpha i) tau (K i) c = c) := by
  exact affine_context_complete F (physicalContextDose F eta tau duration) K tau
    (fun i hi ↦ let h := physicalContextDose_positive F he ht duration hd i hi
                ⟨h.1,h.2.trans (by norm_num)⟩)

omit [FiniteDimensional ℝ E] in
/-- When simultaneous phase calibration fails, the limiting boundary
path has a different bank at some phase. This concerns the limit cycle. -/
theorem affine_nonconstant_of_no_common (F : ι → E) (alpha K : ι → ℝ) (tau : ℝ)
    (order : List ι) (star : E)
    (heq : (∀ z ∈ contextPhasePath F alpha K tau order star,z = star) ↔
      ∃ c : E,∀ i,contextPhase (F i) (alpha i) tau (K i) c = c)
    (hn : ¬ ∃ c : E,∀ i,contextPhase (F i) (alpha i) tau (K i) c = c) :
    ∃ z ∈ contextPhasePath F alpha K tau order star,z ≠ star := by
  simpa only [not_forall,not_imp,exists_prop] using mt heq.mp hn

end
end MindFormal
