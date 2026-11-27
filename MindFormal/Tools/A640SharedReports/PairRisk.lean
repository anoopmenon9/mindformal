import MindFormal.Tools.A641Practice.RecordRisk
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators

def sign (p : Bool) : ℝ := if p then 1 else -1
def bit (p : Bool) : ℝ := if p then 1 else 0
def task (z a b c : ℝ) (p q : Bool) : ℝ :=
  z+a*sign p+b*sign q+c*sign p*sign q
def loss4 (Z f : Bool → Bool → ℝ) : ℝ :=
  (∑ p, ∑ q, (Z p q-f p q)^2)/4
def pairDA (z a : ℝ) (f : Bool → ℝ) : ℝ :=
  (∑ p, (z+a*sign p-f p)^2)/2
def pairDB (z b : ℝ) (f : Bool → ℝ) : ℝ :=
  (∑ q, (z+b*sign q-f q)^2)/2

theorem pair_A (z a b c : ℝ) (f : Bool → ℝ) :
    loss4 (task z a b c) (fun p _ ↦ f p)=b^2+c^2+pairDA z a f := by
  simp [loss4,task,pairDA,sign]
  ring

theorem pair_B (z a b c : ℝ) (f : Bool → ℝ) :
    loss4 (task z a b c) (fun _ q ↦ f q)=a^2+c^2+pairDB z b f := by
  simp [loss4,task,pairDB,sign]
  ring

theorem pair_mixed (z a b c : ℝ) (f : Bool → Bool → ℝ) :
    loss4 (task z a b c) f=loss4 (task z a b c) f ∧
      0≤loss4 (task z a b c) f := by
  exact ⟨rfl,div_nonneg (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg
    (fun _ _ ↦ sq_nonneg _))) (by norm_num)⟩

theorem pair_discrepancy_nonnegative (z a b : ℝ) (f g : Bool → ℝ) :
    0≤pairDA z a f ∧ 0≤pairDB z b g := by
  constructor <;> exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by norm_num)

theorem mixed_better_iff (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (loss4 (task z a b c) h<loss4 (task z a b c) (fun p _ ↦ f p) ∧
      loss4 (task z a b c) h<loss4 (task z a b c) (fun _ q ↦ g q)) ↔
    (loss4 (task z a b c) h-pairDA z a f<b^2+c^2 ∧
      loss4 (task z a b c) h-pairDB z b g<a^2+c^2) := by
  rw [pair_A,pair_B]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem reversed_pair (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (b^2+c^2<loss4 (task z a b c) h-pairDA z a f ↔
      loss4 (task z a b c) (fun p _ ↦ f p)<loss4 (task z a b c) h) ∧
    (a^2+c^2<loss4 (task z a b c) h-pairDB z b g ↔
      loss4 (task z a b c) (fun _ q ↦ g q)<loss4 (task z a b c) h) := by
  rw [pair_A,pair_B]
  constructor <;> constructor <;> intro h <;> linarith

theorem tied_pair (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (loss4 (task z a b c) h-pairDA z a f=b^2+c^2 ↔
      loss4 (task z a b c) h=loss4 (task z a b c) (fun p _ ↦ f p)) ∧
    (loss4 (task z a b c) h-pairDB z b g=a^2+c^2 ↔
      loss4 (task z a b c) h=loss4 (task z a b c) (fun _ q ↦ g q)) := by
  rw [pair_A,pair_B]
  constructor <;> constructor <;> intro h <;> linarith

def conjunction (p q : Bool) : ℝ := bit p*bit q
def implementedA (p _ : Bool) : ℝ := bit p
def implementedB (_ _ : Bool) : ℝ := 0

theorem reference_task_differences (Z : Bool → Bool → ℝ) :
    loss4 Z conjunction-loss4 Z implementedA=(2*Z true false-1)/4 ∧
    loss4 Z conjunction-loss4 Z implementedB=(1-2*Z true true)/4 ∧
    loss4 Z implementedA-loss4 Z implementedB=(1-Z true false-Z true true)/2 := by
  simp [loss4,conjunction,implementedA,implementedB,bit]
  constructor
  · ring
  · constructor <;> ring

theorem conjunction_risks : loss4 conjunction implementedA=1/4 ∧
    loss4 conjunction conjunction=0 ∧ loss4 conjunction implementedB=1/4 := by
  norm_num [loss4,conjunction,implementedA,implementedB,bit]

theorem private_conjunction_risk (f : Bool → ℝ) :
    loss4 conjunction (fun p _ ↦ f p)=1/8+((f false)^2+(f true-1/2)^2)/2 ∧
    loss4 conjunction (fun _ q ↦ f q)=1/8+((f false)^2+(f true-1/2)^2)/2 := by
  simp [loss4,conjunction,bit]
  constructor <;> ring

end
end MindFormal.A640SharedReports
