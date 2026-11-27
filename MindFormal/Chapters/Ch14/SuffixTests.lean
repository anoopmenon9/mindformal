import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic

set_option linter.style.header false

/-! Continuation-closed, unnormalized discrete tests. There is no division
by a prefix probability and no assumed independence of suffix functions. -/
namespace MindFormal.SuffixTests
noncomputable section
open Set Module
open scoped BigOperators
universe u
variable {A C V : Type u}

def suffix (p : C → List A → ℝ) (c : C) (w : List A) : List A → ℝ :=
  fun z ↦ p c (w ++ z)

def space (p : C → List A → ℝ) : Submodule ℝ (List A → ℝ) :=
  Submodule.span ℝ (range (fun cw : C × List A ↦ suffix p cw.1 cw.2))

def shift (b : A) : (List A → ℝ) →ₗ[ℝ] (List A → ℝ) where
  toFun f := fun z ↦ f (b :: z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_suffix (p : C → List A → ℝ) (c : C) (w : List A) (b : A) :
    shift b (suffix p c w) = suffix p c (w ++ [b]) := by
  ext z
  simp [shift, suffix, List.append_assoc]

theorem relation_shift (p : C → List A → ℝ) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (c : ι → C) (w : ι → List A)
    (zero : ∀ z, ∑ i ∈ s, a i * suffix p (c i) (w i) z = 0) (b : A) :
    ∀ z, ∑ i ∈ s, a i * suffix p (c i) (w i ++ [b]) z = 0 := by
  intro z
  simpa only [suffix, List.append_assoc, List.singleton_append] using zero (b :: z)

theorem shift_mem (p : C → List A → ℝ) (b : A) {f : List A → ℝ}
    (hf : f ∈ space p) : shift b f ∈ space p := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨c,w⟩, rfl⟩ := hf
    rw [shift_suffix]
    exact Submodule.subset_span (mem_range_self (c,w ++ [b]))
  | zero => simp
  | add f g _ _ hf hg => simpa using (space p).add_mem hf hg
  | smul r f _ hf => simpa using (space p).smul_mem r hf

def step (p : C → List A → ℝ) (b : A) : space p →ₗ[ℝ] space p where
  toFun f := ⟨shift b f.val, shift_mem p b f.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable [AddCommGroup V] [Module ℝ V]

def run (op : A → V →ₗ[ℝ] V) (w : List A) (x : V) : V :=
  w.foldl (fun y b ↦ op b y) x

theorem run_append (op : A → V →ₗ[ℝ] V) (w z : List A) (x : V) :
    run op (w ++ z) x = run op z (run op w x) :=
  List.foldl_append

def response (op : A → V →ₗ[ℝ] V) (out : V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] (List A → ℝ) where
  toFun x z := out (run op z x)
  map_add' x y := by
    ext z
    have hr : ∀ z : List A, ∀ x y : V,
        run op z (x+y) = run op z x + run op z y := by
      intro z
      induction z with
      | nil => intros; rfl
      | cons b z ih =>
        intro x y
        simpa only [run, List.foldl_cons, map_add] using ih (op b x) (op b y)
    simp only [hr, map_add, Pi.add_apply]
  map_smul' r x := by
    ext z
    have hr : ∀ z : List A, ∀ x : V,
        run op z (r • x) = r • run op z x := by
      intro z
      induction z with
      | nil => intros; rfl
      | cons b z ih =>
        intro x
        simpa only [run, List.foldl_cons, map_smul] using ih (op b x)
    simp only [hr, map_smul, RingHom.id_apply, Pi.smul_apply]

def reachable (start : C → V) (op : A → V →ₗ[ℝ] V) : Submodule ℝ V :=
  Submodule.span ℝ (range (fun cw : C × List A ↦ run op cw.2 (start cw.1)))

theorem response_prefix (p : C → List A → ℝ) (start : C → V)
    (op : A → V →ₗ[ℝ] V) (out : V →ₗ[ℝ] ℝ)
    (represents : ∀ c w, out (run op w (start c)) = p c w) (c : C) (w : List A) :
    response op out (run op w (start c)) = suffix p c w := by
  ext z
  exact (congrArg out (run_append op w z (start c))).symm.trans (represents c (w++z))

theorem image_reachable (p : C → List A → ℝ) (start : C → V)
    (op : A → V →ₗ[ℝ] V) (out : V →ₗ[ℝ] ℝ)
    (represents : ∀ c w, out (run op w (start c)) = p c w) :
    (reachable start op).map (response op out) = space p := by
  rw [reachable, Submodule.map_span, space]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨⟨c,w⟩, rfl⟩, rfl⟩
    exact ⟨(c,w), (response_prefix p start op out represents c w).symm⟩
  · rintro ⟨⟨c,w⟩, rfl⟩
    exact ⟨run op w (start c), ⟨(c,w), rfl⟩,
      response_prefix p start op out represents c w⟩

theorem minimal_rank (p : C → List A → ℝ) (start : C → V)
    (op : A → V →ₗ[ℝ] V) (out : V →ₗ[ℝ] ℝ)
    (represents : ∀ c w, out (run op w (start c)) = p c w) :
    Module.rank ℝ (space p) ≤ Module.rank ℝ V := by
  have included : space p ≤ LinearMap.range (response op out) := by
    rw [← image_reachable p start op out represents]
    rintro f ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  exact (Submodule.rank_mono included).trans (rank_range_le _)

def initial (p : C → List A → ℝ) (c : C) : space p :=
  ⟨suffix p c [], Submodule.subset_span (mem_range_self (c,[]))⟩

def read (p : C → List A → ℝ) : space p →ₗ[ℝ] ℝ where
  toFun f := f.val []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem canonical_prefix (p : C → List A → ℝ) (c : C) (w : List A) :
    (run (step p) w (initial p c)).val = suffix p c w := by
  have hgen : ∀ w z : List A,
      (run (step p) z ⟨suffix p c w,
        Submodule.subset_span (mem_range_self (c,w))⟩).val = suffix p c (w++z) := by
    intro w z
    induction z generalizing w with
    | nil => simp [run]
    | cons b z ih =>
      change (run (step p) z (step p b _)).val = _
      have he : step p b ⟨suffix p c w,
          Submodule.subset_span (mem_range_self (c,w))⟩ =
          ⟨suffix p c (w++[b]),
            Submodule.subset_span (mem_range_self (c,w++[b]))⟩ :=
        Subtype.ext (shift_suffix p c w b)
      rw [he, ih]
      simp only [List.append_assoc, List.singleton_append]
  simpa only [initial, List.nil_append] using hgen [] w

theorem canonical (p : C → List A → ℝ) :
    (∀ c w, read p (run (step p) w (initial p c)) = p c w) ∧
    Nonempty (Basis (Basis.ofVectorSpaceIndex ℝ (space p)) ℝ (space p)) := by
  refine ⟨fun c w ↦ ?_, ⟨Basis.ofVectorSpace ℝ (space p)⟩⟩
  change (run (step p) w (initial p c)).val [] = _
  rw [canonical_prefix]
  simp [suffix]

end
end MindFormal.SuffixTests
