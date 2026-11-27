import MindFormal.Chapters.Ch08.RepeatedContexts

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Affine held-context calendars without an assumed common calibration.
All templates, including zero templates, retain their original positions. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

def affineContextCycle (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E) : E :=
  order.foldl (fun y i ↦ contextPhase (F i) (α i) tau (K i) y) x

theorem contextDamp_zero (α : ℝ) (x : E) : contextDamp 0 α x = x := by
  simp [contextDamp]

theorem contextPhase_zero (α tau K : ℝ) (x : E) : contextPhase 0 α tau K x = x := by
  simp [contextPhase]

theorem contextDamp_add (F : E) (α : ℝ) (x y : E) :
    contextDamp F α (x+y) = contextDamp F α x+contextDamp F α y := by
  simp only [contextDamp,inner_add_right]
  have he : α*(inner ℝ F x+inner ℝ F y)/‖F‖^2 =
      α*inner ℝ F x/‖F‖^2+α*inner ℝ F y/‖F‖^2 := by ring
  rw [he,add_smul]
  abel

theorem contextCycle_add (F : ι → E) (α : ι → ℝ) (order : List ι) (x y : E) :
    contextCycle F α order (x+y) = contextCycle F α order x+contextCycle F α order y := by
  induction order generalizing x y with
  | nil => rfl
  | cons i rest ih =>
    simpa only [contextCycle,List.foldl_cons,contextDamp_add] using
      ih (contextDamp (F i) (α i) x) (contextDamp (F i) (α i) y)

theorem contextCycle_zero (F : ι → E) (α : ι → ℝ) (order : List ι) :
    contextCycle F α order 0 = 0 := by
  have hh := contextCycle_smul F α order 0 (0:E)
  simpa only [zero_smul] using hh

theorem contextPhase_sub (F : E) (α tau K : ℝ) (x y : E) :
    contextPhase F α tau K x-contextPhase F α tau K y = contextDamp F α (x-y) := by
  simp only [contextPhase,contextDamp,inner_sub_right]
  have he : (tau*K-inner ℝ F x)/‖F‖^2*α-
      (tau*K-inner ℝ F y)/‖F‖^2*α = -(α*(inner ℝ F x-inner ℝ F y)/‖F‖^2) := by ring
  have hs := congrArg (fun r : ℝ ↦ r • F) he
  rw [sub_smul,neg_smul] at hs
  rw [sub_eq_add_neg] at hs
  linear_combination (norm := module) hs

theorem affineContextCycle_sub (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x y : E) :
    affineContextCycle F α K tau order x-affineContextCycle F α K tau order y =
      contextCycle F α order (x-y) := by
  induction order generalizing x y with
  | nil => rfl
  | cons i rest ih =>
    change affineContextCycle F α K tau rest (contextPhase (F i) (α i) tau (K i) x)-
      affineContextCycle F α K tau rest (contextPhase (F i) (α i) tau (K i) y) = _
    rw [ih,contextPhase_sub]
    rfl

theorem affineContextCycle_affine (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E) :
    affineContextCycle F α K tau order x = contextCycle F α order x+
      affineContextCycle F α K tau order 0 := by
  have h := affineContextCycle_sub F α K tau order x 0
  rw [sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem contextCycle_iterate_add (F : ι → E) (α : ι → ℝ) (order : List ι)
    (n : ℕ) (x y : E) :
    (contextCycle F α order)^[n] (x+y) =
      (contextCycle F α order)^[n] x+(contextCycle F α order)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,contextCycle_add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

/-- The affine power formula includes every transient, with the
inhomogeneous displacement computed by applying the cycle to zero. -/
theorem affineContextCycle_power (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E) (n : ℕ) :
    (affineContextCycle F α K tau order)^[n] x =
      (contextCycle F α order)^[n] x+
        ∑ j ∈ Finset.range n,(contextCycle F α order)^[j]
          (affineContextCycle F α K tau order 0) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,affineContextCycle_affine,
      contextCycle_iterate_add,Finset.sum_range_succ,Function.iterate_succ_apply]
    abel

theorem affineContextCycle_center (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (star x : E)
    (hs : affineContextCycle F α K tau order star = star) (n : ℕ) :
    (affineContextCycle F α K tau order)^[n] x-star =
      (contextCycle F α order)^[n] (x-star) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← hs,affineContextCycle_sub,hs,ih,
      Function.iterate_succ_apply']

theorem affineContextCycle_continuous (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) : Continuous (affineContextCycle F α K tau order) := by
  induction order with
  | nil => exact continuous_id
  | cons i rest ih =>
    change Continuous ((affineContextCycle F α K tau rest) ∘
      contextPhase (F i) (α i) tau (K i))
    apply ih.comp
    unfold contextPhase
    fun_prop

/-- Deleting a zero template changes no homogeneous map. -/
theorem contextCycle_filter_zero (F : ι → E) (α : ι → ℝ) (order : List ι) (x : E) :
    contextCycle F α (order.filter (fun i ↦ F i ≠ 0)) x = contextCycle F α order x := by
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    by_cases hi : F i = 0
    · simpa [List.filter_cons,hi,contextCycle,contextDamp_zero] using ih x
    · simpa [List.filter_cons,hi,contextCycle] using ih (contextDamp (F i) (α i) x)

theorem affineContextCycle_submodule (S : Submodule ℝ E) (F : ι → S)
    (α K : ι → ℝ) (tau : ℝ) (order : List ι) (x : S) :
    (affineContextCycle F α K tau order x).val =
      affineContextCycle (fun i ↦ (F i).val) α K tau order x.val := by
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change (affineContextCycle F α K tau rest
      (contextPhase (F i) (α i) tau (K i) x)).val = _
    rw [ih]
    rfl

/-- Orthogonal components are carried through every phase unchanged. -/
theorem contextPhase_perp (F p x : E) (α tau K : ℝ) (hp : inner ℝ F p = 0) :
    contextPhase F α tau K (p+x) = p+contextPhase F α tau K x := by
  simp only [contextPhase,inner_add_right,hp,zero_add]
  abel

theorem affineContextCycle_perp (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (p x : E) (hp : ∀ i ∈ order,inner ℝ (F i) p = 0) :
    affineContextCycle F α K tau order (p+x) = p+affineContextCycle F α K tau order x := by
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change affineContextCycle F α K tau rest (contextPhase (F i) (α i) tau (K i) (p+x)) = _
    rw [contextPhase_perp _ _ _ _ _ _ (hp i (by simp)),
      ih _ (fun j hj ↦ hp j (by simp [hj]))]
    rfl

/-- Zero phases impose no calibration condition, even when delivery
is nonzero. A nonzero positive phase fixes precisely its calibrated banks. -/
theorem contextPhase_fixed_iff (F x : E) {α : ℝ} (hα : α ≠ 0) (tau K : ℝ) :
    contextPhase F α tau K x = x ↔ F = 0 ∨ inner ℝ F x = tau*K := by
  by_cases hF : F = 0
  · simp [hF,contextPhase_zero]
  · simp only [contextPhase,add_eq_left,smul_eq_zero,mul_eq_zero,
      div_eq_zero_iff,hα,pow_ne_zero 2 (norm_ne_zero_iff.mpr hF),
      hF,or_false,false_or,sub_eq_zero]
    exact eq_comm

/-- The list contains the limiting bank at each phase boundary. -/
def contextPhasePath (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E) : List E :=
  order.scanl (fun y i ↦ contextPhase (F i) (α i) tau (K i) y) x

/-- The entire phase path is constant exactly when each phase fixes
its starting bank. The cycle endpoint alone would not imply this. -/
theorem contextPhasePath_constant_iff (F : ι → E) (α K : ι → ℝ) (tau : ℝ)
    (order : List ι) (x : E) :
    (∀ z ∈ contextPhasePath F α K tau order x,z = x) ↔
      ∀ i ∈ order,contextPhase (F i) (α i) tau (K i) x = x := by
  induction order with
  | nil => simp [contextPhasePath]
  | cons i rest ih =>
    simp only [contextPhasePath,List.scanl_cons]
    change (∀ z ∈ x :: contextPhasePath F α K tau rest
      (contextPhase (F i) (α i) tau (K i) x),z = x) ↔ _
    constructor
    · intro hall
      have hstep : contextPhase (F i) (α i) tau (K i) x = x :=
        hall _ (by
          apply List.mem_cons_of_mem
          cases rest <;> simp [contextPhasePath,List.scanl_cons])
      have hrest : ∀ z ∈ contextPhasePath F α K tau rest x,z = x := by
        intro z hz
        apply hall z
        simpa only [List.mem_cons,hstep] using Or.inr hz
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hstep
      · exact ih.mp hrest j hj
    · intro hall
      have hstep := hall i (by simp)
      rw [hstep]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact ih.mpr (fun j hj ↦ hall j (by simp [hj])) z hz

end
end MindFormal
