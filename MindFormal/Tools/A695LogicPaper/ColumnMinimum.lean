import MindFormal.Tools.A695LogicPaper.DotProduct
import MindFormal.Tools.A695LogicPaper.ArithmeticBlocks

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open scoped BigOperators

theorem safe_next_le {α : Type*} (p : Builder α) (hp : Safe p) (n : ℕ) :
    n≤(p n).next := by rw [(hp n).1]; omega

def minDots {m : ℕ} (x : Fin m → ℕ) (zeroReg : ℕ) :
    List (Fin m → ℕ) → ℕ → Builder ℕ
  | [],current => ret current
  | y::ys,current => bind (dot m x y zeroReg) (fun d ↦
      bind (minimum current d) (fun z ↦ minDots x zeroReg ys z))

theorem minDots_safe {m : ℕ} (x : Fin m → ℕ) (zeroReg : ℕ)
    (ys : List (Fin m → ℕ)) (current : ℕ) : Safe (minDots x zeroReg ys current) := by
  induction ys generalizing current with
  | nil => exact safe_ret _
  | cons y ys ih =>
    exact safe_bind _ _ (dot_safe _ _ _ _)
      (fun _ ↦ safe_bind _ _ (minimum_safe _ _) (fun _ ↦ ih _))

def minValue {m : ℕ} (x : Fin m → ℕ) (ys : List (Fin m → ℕ)) (v : Values)
    (a : ℕ) : ℕ := (ys.map (fun y ↦ ∑ i,v (x i)*v (y i))).foldl min a

theorem minDots_spec {m : ℕ} (x : Fin m → ℕ) (zeroReg : ℕ)
    (ys : List (Fin m → ℕ)) (current n : ℕ) (v : Values)
    (hx : ∀ i,x i<n) (hy : ∀ y∈ys,∀ i,y i<n) (hz : zeroReg<n)
    (hc : current<n) (hzero : v zeroReg=0) :
    (minDots x zeroReg ys current n).commands.length=ys.length*(2*m+2) ∧
      (minDots x zeroReg ys current n).result<(minDots x zeroReg ys current n).next ∧
      evaluate (minDots x zeroReg ys current n).commands v
        (minDots x zeroReg ys current n).result=minValue x ys v (v current) := by
  induction ys generalizing current n v with
  | nil => simp [minDots,ret,evaluate,minValue,hc]
  | cons y ys ih =>
    let a := dot m x y zeroReg n
    let w := evaluate a.commands v
    have ha := dot_spec m x y zeroReg n hx (hy y (by simp)) hz v hzero
    have hna := safe_next_le _ (dot_safe m x y zeroReg) n
    let b := minimum current a.result a.next
    let u := evaluate b.commands w
    have hb := minimum_spec current a.result a.next (hc.trans_le hna) ha.2.1 w
    have hnb := safe_next_le _ (minimum_safe current a.result) a.next
    have hpres : ∀ r,r<n → u r=v r := by
      intro r hr
      exact (safe_preserves _ (minimum_safe _ _) a.next w r
        ((hr.trans_le hna))).trans (safe_preserves _ (dot_safe _ _ _ _) n v r hr)
    have hr := ih b.result b.next u
      (fun i ↦ (hx i).trans_le (hna.trans hnb))
      (fun z h i ↦ (hy z (by simp [h]) i).trans_le (hna.trans hnb))
      (hz.trans_le (hna.trans hnb)) hb.2.1 ((hpres zeroReg hz).trans hzero)
    change (a.commands++(b.commands++(minDots x zeroReg ys b.result b.next).commands)).length=
      (y::ys).length*(2*m+2) ∧ _ ∧ _
    have hla : a.commands.length=2*m := ha.1
    have hlb : b.commands.length=2 := hb.1
    refine ⟨?_,hr.2.1,?_⟩
    · simp only [List.length_append,List.length_cons,hla,hlb,hr.1,Nat.add_mul,Nat.one_mul]
      omega
    · change evaluate (a.commands++(b.commands++
        (minDots x zeroReg ys b.result b.next).commands)) v
        (minDots x zeroReg ys b.result b.next).result=_
      rw [evaluate_append,evaluate_append]
      change evaluate (minDots x zeroReg ys b.result b.next).commands u
        (minDots x zeroReg ys b.result b.next).result=_
      rw [hr.2.2]
      have hcold : w current=v current := safe_preserves _ (dot_safe _ _ _ _) n v current hc
      have hav : w a.result=∑ i,v (x i)*v (y i) := ha.2.2
      have hbu : u b.result=min (v current) (∑ i,v (x i)*v (y i)) := by
        exact hb.2.2.trans (by rw [hcold,hav])
      rw [hbu]
      unfold minValue
      simp only [List.map_cons,List.foldl_cons]
      congr 1
      apply List.map_congr_left
      intro z h
      apply Finset.sum_congr rfl
      intro i _
      rw [hpres _ (hx i),hpres _ (hy z (by simp [h]) i)]

end MindFormal.A695LogicPaper.IntegerProgram
