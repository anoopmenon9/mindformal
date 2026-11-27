import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set
open scoped BigOperators

/-- A scalar range and a change bound on one specified full-state box.
The box is only a domain of an estimate, never a boundary of the dynamics. -/
structure BoxControl {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (f : E → ℝ) (B L : ℝ) : Prop where
  bound : ∀ x ∈ S, |f x| ≤ B
  change : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ L*‖x-y‖

namespace BoxControl
variable {E : Type*} [NormedAddCommGroup E] {S : Set E} {f g : E → ℝ}
  {B C L K : ℝ}

theorem const (S : Set E) (a : ℝ) : BoxControl S (fun _ ↦ a) |a| 0 := by
  constructor <;> intros <;> simp

theorem relax (h : BoxControl S f B L) (hB : B ≤ C) (hL : L ≤ K) :
    BoxControl S f C K :=
  ⟨fun x hx ↦ (h.bound x hx).trans hB,
    fun x hx y hy ↦ (h.change x hx y hy).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

theorem add (h : BoxControl S f B L) (h' : BoxControl S g C K) :
    BoxControl S (fun x ↦ f x+g x) (B+C) (L+K) := by
  constructor
  · intro x hx
    exact (abs_add_le _ _).trans (add_le_add (h.bound x hx) (h'.bound x hx))
  · intro x hx y hy
    calc |f x+g x-(f y+g y)| = |(f x-f y)+(g x-g y)| := by ring_nf
      _ ≤ |f x-f y|+|g x-g y| := abs_add_le _ _
      _ ≤ L*‖x-y‖+K*‖x-y‖ := add_le_add (h.change x hx y hy) (h'.change x hx y hy)
      _ = (L+K)*‖x-y‖ := by ring

theorem neg (h : BoxControl S f B L) : BoxControl S (fun x ↦ -f x) B L := by
  constructor
  · intro x hx; simpa using h.bound x hx
  · intro x hx y hy; simpa only [neg_sub_neg,abs_sub_comm] using h.change x hx y hy

theorem sub (h : BoxControl S f B L) (h' : BoxControl S g C K) :
    BoxControl S (fun x ↦ f x-g x) (B+C) (L+K) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : BoxControl S f B L) (h' : BoxControl S g C K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    BoxControl S (fun x ↦ f x*g x) (B*C) (B*K+C*L) := by
  constructor
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (h.bound x hx) (h'.bound x hx) (abs_nonneg _) hB
  · intro x hx y hy
    calc |f x*g x-f y*g y| = |f x*(g x-g y)+g y*(f x-f y)| := by ring_nf
      _ ≤ |f x| *|g x-g y|+|g y| *|f x-f y| := by
        simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) (g y*(f x-f y))
      _ ≤ B*(K*‖x-y‖)+C*(L*‖x-y‖) := add_le_add
        (mul_le_mul (h.bound x hx) (h'.change x hx y hy) (abs_nonneg _) hB)
        (mul_le_mul (h'.bound y hy) (h.change x hx y hy) (abs_nonneg _) hC)
      _ = (B*K+C*L)*‖x-y‖ := by ring

theorem smul (a : ℝ) (h : BoxControl S f B L) :
    BoxControl S (fun x ↦ a*f x) (|a| *B) (|a| *L) := by
  constructor
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x hx) (abs_nonneg a)
  · intro x hx y hy
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.change x hx y hy) (abs_nonneg a)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (B L : ι → ℝ)
    (h : ∀ i ∈ s, BoxControl S (f i) (B i) (L i)) :
    BoxControl S (fun x ↦ ∑ i ∈ s,f i x) (∑ i ∈ s,B i) (∑ i ∈ s,L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

end BoxControl
end
end MindFormal.A595Carried
