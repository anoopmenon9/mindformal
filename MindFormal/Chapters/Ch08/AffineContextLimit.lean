import MindFormal.Chapters.Ch08.AffineContextAlgebra

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Construction of the affine calendar's attracting bank. No common
calibration is assumed; the perpendicular entering bank is retained. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {ι : Type*}

/-- Strict loss is applied only to the nonzero templates. The zero-span
case yields q=0 without imposing any delivery calibration. -/
theorem affine_context_rate (F : ι → E) (α : ι → ℝ) (order : List ι)
    (hα : ∀ i ∈ order,F i ≠ 0 → 0 < α i ∧ α i < 2)
    (spans : ∀ x : E,(∀ i ∈ order,inner ℝ (F i) x = 0) → x = 0) :
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧
      ((∀ i ∈ order,F i = 0) → q = 0) ∧
      ∀ x : E,‖contextCycle F α order x‖ ≤ q*‖x‖ := by
  by_cases hz : ∀ i ∈ order,F i = 0
  · have hx (x : E) : x = 0 := spans x (fun i hi ↦ by simp [hz i hi])
    refine ⟨0,le_rfl,by norm_num,fun _ ↦ rfl,fun x ↦ ?_⟩
    simp only [hx (contextCycle F α order x),norm_zero,zero_mul,le_refl]
  · let active := order.filter (fun i ↦ F i ≠ 0)
    have hf : ∀ i ∈ active,F i ≠ 0 := by
      intro i hi
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2
    have ha : ∀ i ∈ active,0 < α i ∧ α i < 2 := by
      intro i hi
      exact hα i (List.mem_filter.mp hi).1 (hf i hi)
    have hs : ∀ x : E,(∀ i ∈ active,inner ℝ (F i) x = 0) → x = 0 := by
      intro x hx
      apply spans x
      intro i hi
      by_cases hfi : F i = 0
      · simp [hfi]
      · exact hx i (List.mem_filter.mpr ⟨hi,by simpa only [decide_eq_true_eq] using hfi⟩)
    obtain ⟨q,hq0,hq1,hq⟩ := contextCycle_rate F α active hf ha hs
    refine ⟨q,hq0,hq1,fun h ↦ False.elim (hz h),fun x ↦ ?_⟩
    simpa only [active,contextCycle_filter_zero] using hq x

/-- Banach's theorem constructs the unique affine fixed point on a
spanning bank; arbitrary entering banks keep their exact q^n transient. -/
theorem affine_context_attractor (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (hα : ∀ i ∈ order,F i ≠ 0 → 0 < α i ∧ α i < 2)
    (spans : ∀ x : E,(∀ i ∈ order,inner ℝ (F i) x = 0) → x = 0) :
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧ ((∀ i ∈ order,F i = 0) → q = 0) ∧
      ∃ star : E,affineContextCycle F α K tau order star = star ∧
        (∀ y,affineContextCycle F α K tau order y = y → y = star) ∧
        (∀ x n,‖(affineContextCycle F α K tau order)^[n] x-star‖ ≤
          q^n*‖x-star‖) ∧
        (∀ x,Tendsto (fun n : ℕ ↦ (affineContextCycle F α K tau order)^[n] x)
          atTop (𝓝 star)) := by
  obtain ⟨q,hq0,hq1,hzero,hq⟩ := affine_context_rate F α order hα spans
  let A := affineContextCycle F α K tau order
  have hc : ContractingWith ⟨q,hq0⟩ A := by
    refine ⟨hq1,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    dsimp only [A,NNReal.coe_mk]
    rw [dist_eq_norm,dist_eq_norm,affineContextCycle_sub]
    exact hq (x-y)
  let star := hc.fixedPoint A
  have hs : A star = star := hc.fixedPoint_isFixedPt
  refine ⟨q,hq0,hq1,hzero,star,hs,?_,?_,?_⟩
  · intro y hy
    exact hc.fixedPoint_unique hy
  · intro x n
    rw [affineContextCycle_center F α K tau order star x hs n]
    exact (contextCycle_geometric F α order hq0 hq1 hq (x-star)).1 n
  · intro x
    exact hc.tendsto_iterate_fixedPoint x

def activeContextSpan (F : ι → E) : Submodule ℝ E := Submodule.span ℝ (Set.range F)

def activeContextTemplate (F : ι → E) (i : ι) : activeContextSpan F :=
  ⟨F i,Submodule.subset_span (Set.mem_range_self i)⟩

omit [FiniteDimensional ℝ E] in
theorem activeContext_span_orthogonal (F : ι → E) (order : List ι)
    (covers : ∀ i,i ∈ order) (x : activeContextSpan F)
    (hx : ∀ i ∈ order,inner ℝ (activeContextTemplate F i) x = 0) : x = 0 := by
  have hall : ∀ y ∈ activeContextSpan F,inner ℝ y x.val = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact hx i (covers i)
    | zero => simp
    | add y z _ _ hy hz => simp only [inner_add_left,hy,hz,add_zero]
    | smul r y _ hy => simp only [inner_smul_left,hy,mul_zero]
  apply Subtype.ext
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simpa only [real_inner_self_eq_norm_sq] using hall x.val x.property

theorem activeContext_perp (F : ι → E) (x : E) (i : ι) :
    inner ℝ (F i) (x-(activeContextSpan F).starProjection x) = 0 := by
  rw [real_inner_comm]
  exact (activeContextSpan F).starProjection_inner_eq_zero x
    (F i) (Submodule.subset_span (Set.mem_range_self i))

/-- The arbitrary finite calendar is represented by a finite phase
index; repetitions and zero templates are allowed as distinct indices. -/
theorem affine_context_span_limit {m : ℕ} (F : Fin m → E) (α K : Fin m → ℝ)
    (tau : ℝ) (hα : ∀ i,F i ≠ 0 → 0 < α i ∧ α i < 2) :
    let order := List.finRange m
    let S := activeContextSpan F
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧ ((∀ i,F i = 0) → q = 0) ∧
      ∃ s : S,
        affineContextCycle (activeContextTemplate F) α K tau order s = s ∧
        (∀ y : S,affineContextCycle (activeContextTemplate F) α K tau order y = y → y = s) ∧
        (∀ x : E,
          let p := x-S.starProjection x
          let star := p+s.val
          affineContextCycle F α K tau order star = star ∧
          (∀ n : ℕ,‖(affineContextCycle F α K tau order)^[n] x-star‖ ≤
            q^n*‖x-star‖) ∧
          Tendsto (fun n : ℕ ↦ (affineContextCycle F α K tau order)^[n] x)
            atTop (𝓝 star)) := by
  dsimp only
  let S := activeContextSpan F
  let FS := activeContextTemplate F
  let order := List.finRange m
  have ha : ∀ i ∈ order,FS i ≠ 0 → 0 < α i ∧ α i < 2 := by
    intro i _ hi
    apply hα i
    intro hz
    apply hi
    exact Subtype.ext hz
  have hsp := activeContext_span_orthogonal F order (by simp [order])
  obtain ⟨q,hq0,hq1,hqzero,s,hs,hu,hb,hl⟩ :=
    affine_context_attractor FS α K tau order ha hsp
  refine ⟨q,hq0,hq1,?_,s,hs,hu,fun x ↦ ?_⟩
  · intro hz
    apply hqzero
    intro i _
    exact Subtype.ext (hz i)
  · let p := x-S.starProjection x
    let z : S := S.orthogonalProjectionOnto x
    have hpx : p+z.val = x := by dsimp [p,z]; abel
    have hp : ∀ i ∈ order,inner ℝ (F i) p = 0 :=
      fun i _ ↦ activeContext_perp F x i
    have hsub (y : S) : (affineContextCycle FS α K tau order y).val =
        affineContextCycle F α K tau order y.val :=
      affineContextCycle_submodule S FS α K tau order y
    have hfixed : affineContextCycle F α K tau order (p+s.val) = p+s.val := by
      rw [affineContextCycle_perp F α K tau order p s.val hp,
        ← hsub s,hs]
    have hiter (n : ℕ) :
        (affineContextCycle F α K tau order)^[n] x =
          p+((affineContextCycle FS α K tau order)^[n] z).val := by
      induction n with
      | zero => exact hpx.symm
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih,
          affineContextCycle_perp F α K tau order p _ hp,
          ← hsub,
          Function.iterate_succ_apply']
    refine ⟨hfixed,fun n ↦ ?_,?_⟩
    · rw [hiter]
      have he : p+((affineContextCycle FS α K tau order)^[n] z).val-(p+s.val) =
          (((affineContextCycle FS α K tau order)^[n] z)-s).val := by
        simp only [Submodule.coe_sub]
        abel
      have hxerr : x-(p+s.val) = (z-s).val := by
        rw [← hpx]
        simp only [Submodule.coe_sub]
        abel
      rw [he,hxerr]
      exact hb z n
    · have hz := continuous_subtype_val.continuousAt.tendsto.comp (hl z)
      have hpz := hz.const_add p
      simpa only [Function.comp_apply,← hiter] using hpz

end
end MindFormal
