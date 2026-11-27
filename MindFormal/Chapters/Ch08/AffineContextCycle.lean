import MindFormal.Chapters.Ch08.AffineContextLimit

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The limiting phase path, as distinct from its cycle endpoint.
The attractor is constructed without assuming common calibration. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem affineContextCycle_of_phase_fixed (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E)
    (hx : ∀ i ∈ order,contextPhase (F i) (α i) tau (K i) x = x) :
    affineContextCycle F α K tau order x = x := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    change affineContextCycle F α K tau rest (contextPhase (F i) (α i) tau (K i) x) = x
    rw [hx i (by simp)]
    exact ih (fun j hj ↦ hx j (by simp [hj]))

theorem contextPhase_submodule (S : Submodule ℝ E) (F x : S) (α tau K : ℝ) :
    (contextPhase F α tau K x).val = contextPhase F.val α tau K x.val := rfl

variable [FiniteDimensional ℝ E]

/-- A common phase fixed point projects to a common phase fixed point
on the active span. Its arbitrary orthogonal component is irrelevant. -/
theorem activeContext_common_projection (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (c : E) (hc : ∀ i,contextPhase (F i) (α i) tau (K i) c = c) :
    ∀ i,contextPhase (activeContextTemplate F i) (α i) tau (K i)
      ((activeContextSpan F).orthogonalProjectionOnto c) =
        (activeContextSpan F).orthogonalProjectionOnto c := by
  let S := activeContextSpan F
  let z := S.orthogonalProjectionOnto c
  let p := c-S.starProjection c
  have hpx : p+z.val = c := by dsimp [p,z]; abel
  intro i
  have hid : contextPhase (F i) (α i) tau (K i) c =
      p+(contextPhase (activeContextTemplate F i) (α i) tau (K i) z).val := by
    rw [← hpx,contextPhase_perp _ _ _ _ _ _ (activeContext_perp F c i)]
    rfl
  rw [hc i,← hpx] at hid
  exact Subtype.ext (add_left_cancel hid).symm

/-- A phase path at the attracting bank is constant iff the phase maps
have a common fixed point anywhere in the full bank. -/
theorem affine_context_constant_iff {m : ℕ} (F : Fin m → E) (α K : Fin m → ℝ)
    (tau : ℝ) (s : activeContextSpan F)
    (unique : ∀ y : activeContextSpan F,
      affineContextCycle (activeContextTemplate F) α K tau (List.finRange m) y = y → y = s)
    (x : E) :
    let p := x-(activeContextSpan F).starProjection x
    (∀ z ∈ contextPhasePath F α K tau (List.finRange m) (p+s.val),z = p+s.val) ↔
      ∃ c : E,∀ i,contextPhase (F i) (α i) tau (K i) c = c := by
  dsimp only
  rw [contextPhasePath_constant_iff]
  constructor
  · intro hc
    exact ⟨_,fun i ↦ hc i (by simp)⟩
  · rintro ⟨c,hc⟩
    have hz := activeContext_common_projection F α K tau c hc
    have hzc := affineContextCycle_of_phase_fixed (activeContextTemplate F) α K tau
      (List.finRange m) ((activeContextSpan F).orthogonalProjectionOnto c)
      (fun i _ ↦ hz i)
    have hzs := unique _ hzc
    intro i _
    rw [contextPhase_perp _ _ _ _ _ _ (activeContext_perp F x i)]
    have hi : contextPhase (F i) (α i) tau (K i) s.val = s.val := by
      have h := congrArg Subtype.val (hz i)
      rw [hzs] at h
      exact h
    rw [hi]

omit [FiniteDimensional ℝ E] in
/-- Every fixed phase boundary has the corresponding limit from every
entering bank. This retains arbitrary transients before the cycle. -/
theorem affine_context_phase_limit (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order segment : List ι) (x star : E)
    (hlim : Tendsto (fun n : ℕ ↦ (affineContextCycle F α K tau order)^[n] x)
      atTop (𝓝 star)) :
    Tendsto (fun n : ℕ ↦ affineContextCycle F α K tau segment
      ((affineContextCycle F α K tau order)^[n] x))
      atTop (𝓝 (affineContextCycle F α K tau segment star)) :=
  (affineContextCycle_continuous F α K tau segment).continuousAt.tendsto.comp hlim

omit [FiniteDimensional ℝ E] in
/-- A nonzero phase coefficient fixes a bank for every within-phase
coefficient exactly when it fixes that bank at the phase endpoint. -/
theorem contextPhase_fixed_all_fractions (F x : E) {α : ℝ} (hα : α ≠ 0)
    (tau K : ℝ) (hfix : contextPhase F α tau K x = x) :
    ∀ b : ℝ,contextPhase F b tau K x = x := by
  rcases (contextPhase_fixed_iff F x hα tau K).mp hfix with hF | hcal
  · intro b
    rw [hF,contextPhase_zero]
  · intro b
    simp [contextPhase,hcal]

/-- H7's complete finite-calendar result. The bank on the active span
and q are outputs. The full affine power, phase limits and constant-cycle
criterion require no supplied calibration or selected terminal bank. -/
theorem affine_context_complete {m : ℕ} (F : Fin m → E) (α K : Fin m → ℝ)
    (tau : ℝ) (hα : ∀ i,F i ≠ 0 → 0 < α i ∧ α i < 2) :
    let order := List.finRange m
    let S := activeContextSpan F
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧ ((∀ i,F i = 0) → q = 0) ∧
      ∃ s : S,∀ x : E,
        let star := x-S.starProjection x+s.val
        affineContextCycle F α K tau order star = star ∧
        (∀ n : ℕ,(affineContextCycle F α K tau order)^[n] x =
          (contextCycle F α order)^[n] x+
            ∑ j ∈ Finset.range n,(contextCycle F α order)^[j]
              (affineContextCycle F α K tau order 0)) ∧
        (∀ n : ℕ,‖(affineContextCycle F α K tau order)^[n] x-star‖ ≤ q^n*‖x-star‖) ∧
        (∀ segment : List (Fin m),Tendsto
          (fun n : ℕ ↦ affineContextCycle F α K tau segment
            ((affineContextCycle F α K tau order)^[n] x)) atTop
              (𝓝 (affineContextCycle F α K tau segment star))) ∧
        ((∀ z ∈ contextPhasePath F α K tau order star,z = star) ↔
          ∃ c : E,∀ i,contextPhase (F i) (α i) tau (K i) c = c) := by
  dsimp only
  obtain ⟨q,hq0,hq1,hqz,s,_,hu,hall⟩ := affine_context_span_limit F α K tau hα
  refine ⟨q,hq0,hq1,hqz,s,fun x ↦ ?_⟩
  obtain ⟨hs,hb,hl⟩ := hall x
  exact ⟨hs,affineContextCycle_power F α K tau _ x,hb,
    fun segment ↦ affine_context_phase_limit F α K tau _ segment x _ hl,
    affine_context_constant_iff F α K tau s hu x⟩

end
end MindFormal
